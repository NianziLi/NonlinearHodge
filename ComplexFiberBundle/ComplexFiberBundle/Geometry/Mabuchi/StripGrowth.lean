import ComplexFiberBundle.Geometry.Mabuchi.StripSite
import ComplexFiberBundle.Geometry.Mabuchi.StripEdgeInterior
import ComplexFiberBundle.Geometry.Mabuchi.StripFiniteBounds
import ComplexFiberBundle.Geometry.Mabuchi.StripUniformMetric
import ComplexFiberBundle.Geometry.Mabuchi.StripTimeUpper
import ComplexFiberBundle.Geometry.Mabuchi.StripGrowthScale
import ComplexFiberBundle.Geometry.Mabuchi.StripLipschitz

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}


open Metric Real

variable [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]


/-- Uniform first- and second-difference estimates on a finite covering.
The first estimate uses only smooth boundary data. The second also uses
the first estimate after transporting it between the charts. -/
theorem strip_growth {m : ℕ} (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (c : Fin m → Patch n Y) (z : Fin m → Coord n) (r : Fin m → ℝ)
    (hr : ∀ i, 0 < r i) (hd : ∀ i, closedBall (z i) (8*r i) ⊆ (c i).dom)
    (hcov : ∀ y, ∃ i, y ∈ (c i).param '' ball (z i) (r i))
    {N : ℝ} {p : ℝ} (hp : p=1 ∨ p=2)
    (hl : p=2 → ∃ M : ℝ, 0 < M ∧ ∀ i,
      (∀ t∈Icc (0:ℝ) 1, ∀ y∈closedBall (z i) (8*r i), ∀ w∈closedBall (z i) (8*r i),
        |envelope Ω u v t ((c i).param y) - envelope Ω u v t ((c i).param w)| ≤ M*‖y-w‖) ∧
      (∀ x ∈ Ioo (0:ℝ) 1 ×ˢ closedBall (z i) (2*r i), ∀ᶠ q in 𝓝 x,
        localPath (c i) (envelope Ω u v) q - localPath (c i) (envelope Ω u v) x ≤ M*‖q-x‖)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f g : ℝ → Y → ℝ), Controlled Ω u v N f → Controlled Ω u v N g →
      ∀ i, ∀ x d : SpaceTime n, (x,d) ∈ stripDomain (z i) (r i) p →
        pairedValue (1/p) (1-1/p) (localPath (c i) f) (localPath (c i) g) x d -
          localPath (c i) (envelope Ω u v) x ≤ C*‖d‖^p := by
  let U := envelope Ω u v
  obtain ⟨S,hS,hU⟩ := strip_uniform_bound hu hv
  obtain ⟨H,hH,hLip⟩ : ∃ H : ℝ, 0 < H ∧ (p=2 → ∀ i,
      (∀ t∈Icc (0:ℝ) 1, ∀ y∈closedBall (z i) (8*r i), ∀ w∈closedBall (z i) (8*r i),
        |U t ((c i).param y) - U t ((c i).param w)| ≤ H*‖y-w‖) ∧
      (∀ x ∈ Ioo (0:ℝ) 1 ×ˢ closedBall (z i) (2*r i), ∀ᶠ q in 𝓝 x,
        localPath (c i) U q - localPath (c i) U x ≤ H*‖q-x‖)) := by
    by_cases e : p=2
    · obtain ⟨H,h,h'⟩ := hl e
      exact ⟨H,h,fun _ => h'⟩
    exact ⟨1,zero_lt_one,fun h => (e h).elim⟩
  have hp₀ : 0 < p := by rcases hp with rfl|rfl <;> norm_num
  choose B _hB htime using fun i =>
    strip_time_upper hu hv (c i) (z i) (hr i) (hd i) hp (fun e => ⟨H,(hLip e i).1⟩)
  obtain ⟨B₀,hB₀⟩ := (finite_range B).bddAbove
  obtain ⟨η,hη,hη'⟩ := (finite_range r).isCompact.exists_forall_le' continuousOn_id
    (a := 0) (by rintro _ ⟨i,rfl⟩; exact hr i)
  obtain ⟨Q,ε,hQ,hε,ht⟩ := chart_transport_one c z r hr hd hcov
  obtain ⟨A,δ,hA,hδ,hΩ⟩ := strip_uniform_metric hu.base c z r hr hd
  obtain ⟨C,hC,hfac⟩ := strip_finite_bounds hu.base c z r hr hd
  let Z : ℝ := C ^ 2 * Q^2 * Real.exp (1:ℝ)
  let D := 2*Z+1
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hD : 0 < D := by unfold D; positivity
  have hgap : Z < (Real.exp D) / 2 := by
    unfold D
    linarith only [Real.add_one_le_exp (2*Z+1)]
  obtain ⟨β,hβ,hb,J,hJ,hj⟩ := hfac D hD
  let M := max A (max H (max N (max (2*S) J)))
  have hAM : A ≤ M := le_max_left _ _
  have hHM : H ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hNM : N ≤ M := by unfold M; simp [le_max_iff]
  have hSM : 2*S ≤ M := by unfold M; simp [le_max_iff]
  have hJM : J ≤ M := by unfold M; simp [le_max_iff]
  have hM : 1 ≤ M := hA.trans hAM
  have hM₀ := zero_lt_one.trans_le hM
  let K := 10*M^2
  have hK : 0 < K := by unfold K; positivity
  let W := max B₀ (growthThreshold M K)
  have hW : 0 < W := (growthThreshold_pos hM₀ hK).trans_le (le_max_right _ _)
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  obtain ⟨L,hL,hLT,hs⟩ := growth_scale hC.le hS hK
    (by positivity : 0 < 1+H*Q) hW (lt_min hε (lt_min hη hδ))
  have hc (i) : closedBall (z i) (3*r i) ⊆ (c i).dom :=
    (closedBall_subset_closedBall (by linarith [hr i])).trans (hd i)
  have hb' (i) := hb i p hp L hL
  have hC₀ : 0 < C := zero_lt_one.trans hC
  let G := C*L*exp D*exp (K*S)
  refine ⟨G,by unfold G; positivity,?_⟩
  intro f g hf hg
  let F := fun i => pairedValue (1/p) (1-1/p) (localPath (c i) f) (localPath (c i) g)
  have hbound : ¬∃ i, ∃ q ∈ stripDomain (z i) (r i) p,
      localPath (c i) U q.1 + stripFactor Ω (c i) (β i) p L q.1 q.2 *
        exp (K * localPath (c i) U q.1) < F i q.1 q.2 := by
    intro h
    obtain ⟨i,⟨x,d⟩,hx,hf₀,hw⟩ := exists_strip_maximum hu hv c z r β hr hc
      (fun i _ _ => (hβ i).1.continuous.continuousAt) hf hg (1/p) (1-1/p) hp₀ hL hK h
    have hi : x ∈ Icc (0:ℝ) 1 ×ˢ closedBall (z i) (2*r i) := ⟨stripDomain_time hx,hx.1⟩
    have hβ' : 1 ≤ exp (β i x.2) := Real.one_le_exp ((hβ i).2.1 _).1
    have hcoeff : L*‖d‖^p/C ≤ stripFactor Ω (c i) (β i) p L x d :=
      le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hL.le hβ') (by positivity)) hC₀.le) (hb' i x hi d).1
    have he := (hB₀ (mem_range_self i)).trans (le_max_left B₀ (growthThreshold M K))
    obtain ⟨hne,hsmall,hd₁,hKT,htp,htm,htx,hP⟩ := growth_window hp hK hC.le hL
      hf.subgeodesic hg.subgeodesic hU hSM (le_max_right B₀ (growthThreshold M K)) hx
      hcoeff hf₀ (fun h' => (htime i hf.subgeodesic hg.subgeodesic x d hx h').trans
        (mul_le_mul_of_nonneg_right he (by positivity))) (hs p hp)
    obtain ⟨hs₁,hs₂,hs₃⟩ := (lt_min_iff.mp hsmall).imp_right lt_min_iff.mp
    have hd' := norm_snd_le d
    have hε' : ‖d.2‖ < r i := (hd'.trans_lt hs₂).trans_le (hη' _ (mem_range_self i))
    have hsp : dist x.2 (z i) < 2*r i := by
      apply strip_edge_interior c z r β hr hp hQ hC.le hS.le hH.le hK hL hD.le hgap hLT
        (ht p) (fun i => (hβ i).2.2.1) (fun i => (hβ i).2.2.2)
        hb' hU _ hx hs₁.le hne hd₁ hKT hf₀ hw
      intro h i t ht y hy w hw
      have hs : closedBall (z i) (2*r i) ⊆ closedBall (z i) (8*r i) :=
        closedBall_subset_closedBall (by linarith [hr i])
      exact (hLip (hp.resolve_left h) i).1 t ht w (hs hw) y (hs hy)
    have hm : SlideMax Ω (c i) (β i) (1/p) (1-1/p) K p L (localPath (c i) f)
        (localPath (c i) g) (localPath (c i) U) x d := by
      filter_upwards [stripDomain_eventually hsp hε' htp htm p] with q hq
      exact fun e => hw i q (hq e)
    obtain ⟨hx₀,hx₁,hx₂⟩ := stripDomain_images (hr i) (hc i) hx
    obtain ⟨h₁,h₂,h₃⟩ := hj i p hp L x hi d (norm_pos_iff.mp hne)
    obtain ⟨h₄,h₅,h₆,h₇,h₈,h₉⟩ := hΩ M hAM i x.2 hx.1 d.2 (hd'.trans hs₃.le)
    refine hm.excludes hL hu hv hf hg ⟨htx,hx₀.2⟩ ⟨htp,hx₁.2⟩ ⟨htm,hx₂.2⟩
      (norm_pos_iff.mp hne) hd₁ hp hx.2.2.2.2.2 hM hNM le_rfl
      ⟨h₁,h₂.trans hJM,?_⟩ h₄ h₅ h₆ h₇ h₈ h₉ ?_ hP
    · intro r s w
      exact (h₃ r s w).trans (sub_le_sub_iff_right _ |>.mpr (mul_le_mul_of_nonneg_right hJM (sq_nonneg _)))
    · intro e
      filter_upwards [(hLip e i).2 x ⟨htx,hx.1⟩] with q hq
      exact hq.trans (mul_le_mul_of_nonneg_right hHM (norm_nonneg _))
  intro i x d hx
  have hi : x ∈ Icc (0:ℝ) 1 ×ˢ closedBall (z i) (2*r i) := ⟨stripDomain_time hx,hx.1⟩
  have hle : F i x d ≤ localPath (c i) U x + stripFactor Ω (c i) (β i) p L x d *
      exp (K * localPath (c i) U x) := le_of_not_gt (fun e => hbound ⟨i,(x,d),hx,e⟩)
  have h₁ : exp (β i x.2) ≤ exp D := exp_le_exp.mpr ((hβ i).2.1 _).2
  have h₂ : exp (K*localPath (c i) U x) ≤ exp (K*S) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp (hU _ hi.1 _)).2 hK.le)
  refine (sub_le_iff_le_add'.mpr hle).trans ?_
  calc
    _ ≤ (C*L*exp D*‖d‖^p)*exp (K*S) :=
      mul_le_mul ((hb' i x hi d).2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₁ (by positivity)) (by positivity))) h₂
        (exp_pos _).le (by positivity)
    _ = G * ‖d‖^p := by unfold G; ring

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
