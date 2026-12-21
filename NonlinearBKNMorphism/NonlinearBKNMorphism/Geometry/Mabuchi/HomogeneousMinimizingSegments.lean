import NonlinearBKNMorphism.Analysis.HarmonicMaps.InvariantRiemannianDistance
import Mathlib.Geometry.Manifold.Riemannian.Basic

import NonlinearBKNMorphism.Geometry.Mabuchi.StableMinimizingSegments
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith

noncomputable section
open Set Filter Metric
open scoped Topology
open NzLean.NonlinearHarmonicMetrics.StableMinimizingSegments

namespace ComplexFiberBundle.Geometry.Mabuchi.Homogeneous

set_option maxHeartbeats 2400000
variable {M : Type*} [MetricSpace M]

/-- A uniform radius of compactness can be enlarged geometrically.
    Cover the possible midpoints by a finite net and use the original
    radius once more for the second half of the trip. -/
private theorem enlarge_compact_radius
    (hmid : ∀ x y : M, ∀ ε : ℝ, 0 < ε → ∃ z,
      dist x z ≤ dist x y / 2 + ε ∧ dist z y ≤ dist x y / 2 + ε)
    {R : ℝ} (hR : 0 < R) (hc : ∀ x : M, IsCompact (closedBall x R)) (x : M) :
    IsCompact (closedBall x (R + R/2)) := by
  have he : 0 < R/8 := by linarith
  obtain ⟨s,_,hs,hcov⟩ := (hc x).finite_cover_balls he
  apply (hs.isCompact_biUnion (fun y _ => hc y)).of_isClosed_subset isClosed_closedBall
  intro y hy
  have hy' : dist x y ≤ R + R/2 := by rw [dist_comm]; exact mem_closedBall.mp hy
  obtain ⟨z,hz,hz'⟩ := hmid x y _ he
  have hm : z ∈ closedBall x R := by rw [mem_closedBall,dist_comm]; linarith
  obtain ⟨a,ha,hza⟩ := Set.mem_iUnion₂.mp (hcov hm)
  refine Set.mem_iUnion₂.mpr ⟨a,ha,mem_closedBall.mpr ?_⟩
  have h := dist_triangle y z a
  rw [dist_comm y z] at h
  linarith [mem_ball.mp hza]

theorem properSpace_of_midpoints
    (hball : ∃ r : ℝ, 0 < r ∧ ∀ x : M, IsCompact (closedBall x r))
    (hmid : ∀ x y : M, ∀ ε : ℝ, 0 < ε → ∃ z,
      dist x z ≤ dist x y / 2 + ε ∧ dist z y ≤ dist x y / 2 + ε) :
    ProperSpace M := by
  obtain ⟨r,hr,hc⟩ := hball
  have hall : ∀ n : ℕ, ∀ x : M, IsCompact (closedBall x (r + n * (r/2))) := by
    intro n
    induction n with
    | zero => simpa using hc
    | succ n ih =>
      intro x
      have hn : 0 ≤ (n : ℝ) * (r/2) := by positivity
      have h := enlarge_compact_radius hmid (by linarith) ih x
      apply h.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall _)
      push_cast
      linarith
  constructor
  intro x R
  obtain ⟨n,hn⟩ := exists_nat_gt (R / (r/2))
  have h := (div_lt_iff₀ (show 0 < r/2 by linarith)).mp hn
  exact (hall n x).of_isClosed_subset isClosed_closedBall
    (closedBall_subset_closedBall (by linarith))

variable [ProperSpace M]

private theorem exact_midpoint
    (hmid : ∀ x y : M, ∀ ε : ℝ, 0 < ε → ∃ z,
      dist x z ≤ dist x y / 2 + ε ∧ dist z y ≤ dist x y / 2 + ε)
    (x y : M) : ∃ z, dist x z = dist x y / 2 ∧ dist z y = dist x y / 2 := by
  let f := fun z => max (dist x z) (dist z y)
  have hf : Continuous f :=
    (continuous_const.dist continuous_id).max (continuous_id.dist continuous_const)
  have hd : 0 ≤ dist x y := dist_nonneg
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall x (dist x y + 1)).exists_isMinOn
    ⟨x,mem_closedBall_self (by linarith)⟩ hf.continuousOn
  have h : f z ≤ dist x y / 2 := by
    by_contra! h
    let ε := min 1 ((f z - dist x y / 2) / 2)
    have he : 0 < ε := lt_min zero_lt_one (by linarith)
    have he₁ : ε ≤ 1 := min_le_left _ _
    have he₂ : ε ≤ (f z - dist x y / 2) / 2 := min_le_right _ _
    obtain ⟨w,hx,hy⟩ := hmid x y ε he
    have hw : w ∈ closedBall x (dist x y + 1) := by
      rw [mem_closedBall,dist_comm]
      linarith
    have hzw : f z ≤ dist x y / 2 + ε := (hz hw).trans (max_le hx hy)
    linarith
  obtain ⟨hl,hr⟩ := max_le_iff.mp h
  exact ⟨z,by linarith [dist_triangle x z y],by linarith [dist_triangle x z y]⟩

/-- On an aligned set the distance to the first endpoint is an isometric
    coordinate. All the possible coordinates lie in the closed interval
    between the two endpoints. -/
private def Aligned (a b : M) (C : Set M) : Prop :=
  C ⊆ closedBall a (dist a b) ∧
    ∀ x ∈ C, ∀ y ∈ C, dist x y = |dist a x - dist a y|

omit [ProperSpace M] in
private theorem maximal_aligned (a b : M) :
    ∃ C : Set M, a ∈ C ∧ b ∈ C ∧ Maximal (Aligned a b) C := by
  let S : Set (Set M) := {C | Aligned a b C}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc h _
    refine ⟨⋃₀ c, ⟨?_,?_⟩, fun _ hs => Set.subset_sUnion_of_mem hs⟩
    · rintro x ⟨s,hs,hx⟩
      exact (hc hs).1 hx
    · rintro x ⟨s,hs,hx⟩ y ⟨t,ht,hy⟩
      obtain ⟨u,hu,hsu,htu⟩ := h.directedOn s hs t ht
      exact (hc hu).2 x (hsu hx) y (htu hy)
  have h0 : {a,b} ∈ S := by
    constructor
    · intro x hx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact mem_closedBall_self dist_nonneg
      · exact mem_closedBall.mpr (dist_comm _ _).le
    · intro x hx y hy
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp [abs_of_nonneg dist_nonneg,dist_comm]
  obtain ⟨C,hsub,hC⟩ := zorn_subset_nonempty S hchain {a,b} h0
  exact ⟨C,hsub (by simp),hsub (by simp),hC⟩

private theorem compact_aligned {a b : M} {C : Set M} (h : Maximal (Aligned a b) C) :
    IsCompact C := by
  have h' : Aligned a b (closure C) := by
    refine ⟨closure_minimal h.1.1 isClosed_closedBall,?_⟩
    intro x hx y hy
    refine closure_minimal (t := {z | dist z y = |dist a z - dist a y|}) ?_
      (isClosed_eq (by fun_prop) (by fun_prop)) hx
    intro z hz
    exact closure_minimal (t := {w | dist z w = |dist a z - dist a w|})
      (fun w hw => h.1.2 z hz w hw) (isClosed_eq (by fun_prop) (by fun_prop)) hy
  exact (isCompact_closedBall _ _).of_isClosed_subset
    (by rw [h.eq_of_subset h' subset_closure]; exact isClosed_closure) h.1.1

/- Between adjacent points of a maximal aligned set, any metric midpoint
    could be adjoined without changing any of the distances. -/
omit [ProperSpace M] in
private theorem insert_midpoint {a b x y z : M} {C : Set M}
    (h : Maximal (Aligned a b) C) (hx : x ∈ C) (hy : y ∈ C)
    (hxy : dist a x < dist a y)
    (gap : ∀ w ∈ C, dist a w ≤ dist a x ∨ dist a y ≤ dist a w)
    (hz : dist x z = dist x y / 2) (hz' : dist z y = dist x y / 2) :
    False := by
  have hd := h.1.2 y hy x hx
  rw [dist_comm y x,abs_of_nonneg (sub_nonneg.mpr hxy.le)] at hd
  have hr : dist a z = (dist a x + dist a y)/2 := by
    linarith [dist_triangle a z y,dist_triangle a x z]
  have hw : ∀ w ∈ C, dist z w = |dist a z - dist a w| := by
    intro w hw
    rcases gap w hw with hw'|hw'
    · have h₁ := h.1.2 x hx w hw
      rw [abs_of_nonneg (by linarith)] at h₁ ⊢
      have h₂ := dist_triangle z x w
      rw [dist_comm z x] at h₂
      have h₃ := dist_triangle a w z
      rw [dist_comm w z] at h₃
      linarith
    · have h₁ := h.1.2 y hy w hw
      rw [abs_of_nonpos (by linarith)] at h₁ ⊢
      linarith [dist_triangle a z w,dist_triangle z y w]
  have ha : Aligned a b (insert z C) := by
    constructor
    · have hy' := mem_closedBall.mp (h.1.1 hy)
      rw [dist_comm y a] at hy'
      refine Set.insert_subset ?_ h.1.1
      rw [mem_closedBall,dist_comm z a]
      linarith
    · intro u hu v hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · simp
      · exact hw _ hv
      · rw [dist_comm, abs_sub_comm]
        exact hw _ hu
      · exact h.1.2 _ hu _ hv
  have hmem : z ∈ C := h.le_of_ge ha (Set.subset_insert _ _) (Set.mem_insert _ _)
  rcases gap z hmem with h'|h' <;> linarith

/-- The isometric coordinate has no gaps. Compactness realizes the last
    point before a proposed gap and the first one after it. -/
private theorem full_range
    (hmid : ∀ x y : M, ∀ ε : ℝ, 0 < ε → ∃ z,
      dist x z ≤ dist x y / 2 + ε ∧ dist z y ≤ dist x y / 2 + ε)
    {a b : M} {C : Set M} (ha : a ∈ C) (hb : b ∈ C)
    (h : Maximal (Aligned a b) C) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ dist a b) :
    ∃ z ∈ C, dist a z = r := by
  have hc := compact_aligned h
  have hf : Continuous (dist a) := continuous_const.dist continuous_id
  obtain ⟨x,⟨hx,hx'⟩,hl⟩ := (hc.inter_right (isClosed_le hf (continuous_const (y := r))))
    |>.exists_isMaxOn ⟨a,ha,by simpa using hr⟩ hf.continuousOn
  obtain ⟨y,⟨hy,hy'⟩,hu⟩ := (hc.inter_right (isClosed_le (continuous_const (y := r)) hf))
    |>.exists_isMinOn ⟨b,hb,hr'⟩ hf.continuousOn
  change dist a x ≤ r at hx'
  change r ≤ dist a y at hy'
  rcases hx'.eq_or_lt with e | hlt
  · exact ⟨x,hx,e⟩
  have gap : ∀ w ∈ C, dist a w ≤ dist a x ∨ dist a y ≤ dist a w := by
    intro w hw
    rcases le_total (dist a w) r with h₁|h₂
    · exact Or.inl (hl ⟨hw,h₁⟩)
    · exact Or.inr (hu ⟨hw,h₂⟩)
  obtain ⟨z,hz,hz'⟩ := exact_midpoint hmid x y
  exact (insert_midpoint h hx hy (hlt.trans_le hy') gap hz hz').elim

/-- The isometric parameter on a maximal aligned set gives a minimizing
    segment, including when the endpoints coincide. -/
theorem exists_minimizingSegment
    (hmid : ∀ x y : M, ∀ ε : ℝ, 0 < ε → ∃ z,
      dist x z ≤ dist x y / 2 + ε ∧ dist z y ≤ dist x y / 2 + ε)
    (x y : M) : ∃ c, IsMinimizingSegment dist x y c := by
  obtain ⟨C,hx,hy,hC⟩ := maximal_aligned x y
  have h : ∀ t : unitInterval, ∃ z ∈ C, dist x z = t.val * dist x y := by
    intro t
    exact full_range hmid hx hy hC (mul_nonneg t.2.1 dist_nonneg)
      (mul_le_of_le_one_left dist_nonneg t.2.2)
  choose c hc hd using h
  refine ⟨c,?_,?_,?_⟩
  · apply dist_eq_zero.mp
    rw [dist_comm,hd]
    simp
  · apply dist_eq_zero.mp
    rw [hC.1.2 _ (hc 1) _ hy,hd]
    simp
  · intro s t
    rw [hC.1.2 _ (hc s) _ (hc t),hd,hd,← sub_mul,abs_mul,abs_of_nonneg dist_nonneg,
      Subtype.dist_eq,Real.dist_eq]

end ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
end

noncomputable section
open Set Manifold
open scoped Manifold ContDiff ENNReal
open ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard.GeodesicallyComplete
namespace ComplexFiberBundle.Geometry.Mabuchi.Homogeneous

set_option maxHeartbeats 2400000

/-- Split a nearly minimizing path at the first endpoint's half-distance
    level. Additivity of path length bounds the remaining distance. -/
theorem approximateMidpoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M]
    (g : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hd : letI := metricENorm g
          ∀ x y : M, edist x y = Manifold.riemannianEDist 𝓘(ℝ,E) x y)
    (x y : M) (ε : ℝ) (hε : 0 < ε) :
    ∃ z, dist x z ≤ dist x y / 2 + ε ∧ dist z y ≤ dist x y / 2 + ε := by
  let := metricENorm g
  have : ∀ x : M, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ,E) x) := metricSMul g
  have hp : 0 < dist x y + ε := add_pos_of_nonneg_of_pos dist_nonneg hε
  have h : riemannianEDist 𝓘(ℝ,E) x y < ENNReal.ofReal (dist x y + ε) := by
    rw [← hd, edist_dist, ENNReal.ofReal_lt_ofReal_iff hp]
    exact lt_add_of_pos_right _ hε
  obtain ⟨γ,hx,hy,hγ,hl⟩ := exists_lt_of_riemannianEDist_lt h
  have hc : ContinuousOn (fun t => dist x (γ t)) (Icc (0:ℝ) 1) :=
    (continuous_const.dist continuous_id).comp_continuousOn hγ.continuousOn
  have hr : dist x y / 2 ∈ Icc (dist x (γ 0)) (dist x (γ 1)) := by
    rw [hx,hy,dist_self,mem_Icc]
    constructor <;> linarith [dist_nonneg (x := x) (y := y)]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hc hr
  change dist x (γ t) = dist x y / 2 at he
  have h₁ := riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2))
    hx rfl ht.1
  have h₂ := riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc ht.1 le_rfl))
    rfl hy ht.2
  have hs := add_le_add h₁ h₂
  rw [pathELength_add ht.1 ht.2, ← hd, ← hd, edist_dist, edist_dist,
    ← ENNReal.ofReal_add dist_nonneg dist_nonneg] at hs
  have hl' := (ENNReal.ofReal_lt_ofReal_iff hp).mp (hs.trans_lt hl)
  exact ⟨γ t,by linarith,by linarith⟩

end ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
end
