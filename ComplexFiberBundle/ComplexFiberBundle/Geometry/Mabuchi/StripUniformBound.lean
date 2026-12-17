import ComplexFiberBundle.Geometry.Mabuchi.BBTestRegular
import ComplexFiberBundle.Geometry.Mabuchi.StripSumUniform
import ComplexFiberBundle.Geometry.Mabuchi.DeltaGradientSquare
import ComplexFiberBundle.Geometry.Mabuchi.VolumeCofactor
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open Equivariant HolomorphicVariation Orbit
open Delta WeakGeodesic
namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y]
    {Ω : Forms n Y} {ρ : ℕ → ℝ → Forms n Y} {U : ℝ → Y → ℝ}
    {V : ℕ → ℝ → Y → ℝ}

open private gradPair from ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeLieDerivative

/-- Evaluating the strip Hessian on the negative half-gradient gives
the covariant acceleration, including at the two ends. -/
theorem strip_acceleration (hp : ∀ j, PotentialPath Ω (ρ j) (V j))
    (hS : StripApproximation Ω U V) (j : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (y : Y) : 0 ≤ acceleration (ρ j) (V j) t y := by
  obtain ⟨c,x,hx,rfl⟩ := Orbit.covered (n := n) y
  let z := realAxes n x
  have hz : z ∈ c.dom := hx
  let X := field (ρ j t) (timePotential (V j) t) c z
  have ha := ((hp j).positive t).1 c
  have he : ρ j t c z X (Complex.I • X) =
      fderiv ℝ (timePotential (V j) t ∘ c.param) z X :=
    DFunLike.congr_fun (gradPair (ρ j t c) _ (ha.2.2 z hz).2.2.1) X
  have h := hS.strict j c (t,z) ⟨ht,hz⟩ 1 0 ((-(1/2) : ℝ) • X) (Or.inl one_ne_zero)
  dsimp only at h
  rw [Aubin.stripPair (hp j).smooth (hp j).equation c hz] at h
  rw [smul_comm Complex.I (-(1/2) : ℝ)] at h
  simp only [map_smul,smul_apply,smul_eq_mul,he] at h
  change 0 ≤ timePotential (timePotential (V j)) t (c.param z) -
    (1/2 : ℝ) * gradientAction (ρ j t) (timePotential (V j) t) (timePotential (V j) t) (c.param z)
  rw [Aubin.actionInPatch ((hp j).positive t) (smoothTime (hp j).smooth univ_mem) c hz]
  unfold X at h
  linarith only [h]

private theorem hess_le {F : StripPoint n → ℝ} {p : StripPoint n} {C : ℝ}
    (h : ‖fderiv ℝ (fderiv ℝ F) p‖ ≤ C) (v : StripPoint n) :
    fderiv ℝ (fderiv ℝ F) p v v ≤ C * ‖v‖ ^ 2 := by
  let H := fderiv ℝ (fderiv ℝ F) p
  calc
    _ ≤ ‖H v v‖ := le_abs_self _
    _ ≤ ‖H v‖ * ‖v‖ := (H v).le_opNorm v
    _ ≤ ‖H‖ * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right (H.le_opNorm v) (norm_nonneg _)
    _ ≤ C * ‖v‖ ^ 2 := by
      rw [pow_two,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (norm_nonneg _)

omit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y] in
theorem strip_point (hp : ∀ j, PotentialPath Ω (ρ j) (V j))
    (j : ℕ) (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) (t : ℝ)
    {C : ℝ} (hh : ‖fderiv ℝ (fderiv ℝ (localPath c (V j))) (t,z)‖ ≤ C) :
    timePotential (timePotential (V j)) t (c.param z) ≤ C ∧
    ∀ w, ρ j t c z w (Complex.I • w) ≤ Ω c z w (Complex.I • w) + C * ‖w‖^2 := by
  constructor
  · have h := hess_le hh (1,0)
    rw [Aubin.stripDirection (hp j).smooth c hz] at h
    simpa [Prod.norm_def] using h
  · intro w
    have h₁ := hess_le hh (0,w)
    have h₂ := hess_le hh (0,Complex.I • w)
    have h := Aubin.stripPair (hp j).smooth (hp j).equation c hz t 0 0 w
    simp only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),norm_smul,
      Complex.norm_I,one_mul] at h₁ h₂
    linarith only [h,h₁,h₂]

private def StripBoundAt (ρ : ℕ → ℝ → Forms n Y) (Ω : Forms n Y)
    (V : ℕ → ℝ → Y → ℝ) (K : ℝ) (y : Y) : Prop :=
  ∀ j t, t ∈ Icc (0 : ℝ) 1 →
    timePotential (timePotential (V j)) t y ≤ K ∧ Delta.trace Ω (ρ j t) y ≤ K ∧ |V j t y| ≤ K

omit [CompactSpace Y] [T2Space Y] in
private theorem strip_local_bound (hp : ∀ j, PotentialPath Ω (ρ j) (V j))
    (hS : StripApproximation Ω U V) (c : Patch n Y) (D : Set (Coord n)) (hd : IsCompact D)
    (hi : D ⊆ c.dom) :
    ∃ K : ℝ, ∀ z ∈ D, StripBoundAt ρ Ω V K (c.param z) := by
  have h := hS.compact c D hd hi
  obtain ⟨C,hC⟩ := h.bound
  obtain ⟨L,hL⟩ := StripSum.uniform_bound h.value (isCompact_Icc.prod hd)
    (fun j p ht => (h.smooth j p ht).continuousAt.continuousWithinAt)
  have hΩ := (hp 0).base
  obtain ⟨e,hes,he⟩ := smoothAdaptedChartFrame hΩ c
  let F := fun z => ∑ i, (1 + C * ‖e z i‖ ^ 2)
  have hF : ContinuousOn F D := by
    apply continuousOn_finsetSum
    intro i _
    exact continuousOn_const.add (continuousOn_const.mul
      (((hes i).continuousOn.mono hi).norm.pow 2))
  obtain ⟨M,hM⟩ := hd.exists_bound_of_continuousOn hF
  refine ⟨max C (max M L),fun z hz j t ht => ?_⟩
  have hs := strip_point hp j c (hi hz) t (hC j (t,z) ⟨ht,hz⟩)
  have hv : |V j t (c.param z)| ≤ L := hL j (t,z) ⟨ht,hz⟩
  refine ⟨hs.1.trans (le_max_left _ _),le_max_of_le_right (le_max_of_le_left ?_),
    le_max_of_le_right (le_max_of_le_right hv)⟩
  have ha := (hp j).positive t
  rw [Delta.trace_chart hΩ ha c (hi hz),traceA,contraction_formula hΩ c (hi hz) _
    ((ha.1 c).2.2 z (hi hz)).1 (he z (hi hz))]
  refine le_trans ?_ ((le_abs_self (F z)).trans (hM z hz))
  exact Finset.sum_le_sum fun i _ => by
    simpa only [(he z (hi hz)).1,ite_true] using hs.2 (e z i)

omit [CompactSpace Y] in
private theorem strip_near_bound (hp : ∀ j, PotentialPath Ω (ρ j) (V j))
    (hS : StripApproximation Ω U V) (y : Y) :
    ∃ K : ℝ, ∀ᶠ y' in 𝓝 y, StripBoundAt ρ Ω V K y' := by
  obtain ⟨c,x,hx,rfl⟩ := Orbit.covered (n := n) y
  let z := realAxes n x
  have hz : z ∈ c.dom := hx
  obtain ⟨r,hr,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (c.openDom.mem_nhds hz)
  obtain ⟨K,hK⟩ := strip_local_bound hp hS c _ (isCompact_closedBall z r) hd
  obtain ⟨a,ha⟩ := c.inverse
  have he : ∀ᶠ y' in 𝓝 (c.param z), a y' ∈ Metric.closedBall z r :=
    (ha z hz).2.continuousAt.eventually (by rw [(ha z hz).1]; exact Metric.closedBall_mem_nhds _ hr)
  refine ⟨K,?_⟩
  change ∀ᶠ y' in 𝓝 (c.param z), StripBoundAt ρ Ω V K y'
  filter_upwards [he,c.openImage.mem_nhds (mem_image_of_mem c.param hz)] with y' hy hm
  obtain ⟨w,hw,rfl⟩ := hm
  rw [(ha w hw).1] at hy
  exact hK w hy

private theorem strip_compact_bound (hp : ∀ j, PotentialPath Ω (ρ j) (V j))
    (hS : StripApproximation Ω U V) :
    ∃ K : ℝ, 0 < K ∧ ∀ y, StripBoundAt ρ Ω V K y := by
  choose C hC using strip_near_bound hp hS
  let W := fun x => interior {y | StripBoundAt ρ Ω V (C x) y}
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover W (fun _ => isOpen_interior)
    (fun y _ => Set.mem_iUnion.mpr ⟨y,mem_interior_iff_mem_nhds.mpr (hC y)⟩)
  obtain ⟨K,hK⟩ := (s.finite_toSet.image C).bddAbove
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left _ _),fun y j t ht => ?_⟩
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hs (mem_univ y))
  obtain ⟨hm,hy⟩ := Set.mem_iUnion.mp hx
  have hb : StripBoundAt ρ Ω V (C x) y := interior_subset hy
  have hh : C x ≤ max 1 K := le_max_of_le_right (hK ⟨x,hm,rfl⟩)
  obtain ⟨ha,hb',hc⟩ := hb j t ht
  exact ⟨ha.trans hh,hb'.trans hh,hc.trans hh⟩

/-- Uniform estimates on the closed strip, with a common constant in all
complex charts. The estimate on the forms uses only their trace against
the fixed reference metric. -/
theorem strip_uniform_bound (hp : ∀ j, PotentialPath Ω (ρ j) (V j))
    (hS : StripApproximation Ω U V) :
    ∃ K : ℝ, 0 < K ∧
      (∀ j t, t ∈ Icc (0 : ℝ) 1 → ∀ y, 0 ≤ acceleration (ρ j) (V j) t y) ∧
      (∀ j t, t ∈ Icc (0 : ℝ) 1 → ∀ y, timePotential (timePotential (V j)) t y ≤ K) ∧
      (∀ j t, t ∈ Icc (0 : ℝ) 1 → ∀ (c : Patch n Y) z, z ∈ c.dom →
        ∀ w, ρ j t c z w (Complex.I • w) ≤ K * Ω c z w (Complex.I • w)) ∧
      (∀ j t, t ∈ Icc (0 : ℝ) 1 → ∀ y, |V j t y| ≤ K) ∧
      (∀ j t, t ∈ Icc (0 : ℝ) 1 → ∀ y, volumeRatio Ω (ρ j t) y ≤ K^n) := by
  obtain ⟨K,hK,h⟩ := strip_compact_bound hp hS
  have hΩ := (hp 0).base
  have hg (j : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (c : Patch n Y) (z : Coord n)
      (hz : z ∈ c.dom) (w : Coord n) :
      ρ j t c z w (Complex.I • w) ≤ K * Ω c z w (Complex.I • w) := by
    have ha := (hp j).positive t
    have hx := (h (c.param z) j t ht).2.1
    rw [Delta.trace_chart hΩ ha c hz] at hx
    refine (line_le_trace hΩ ha c hz w).trans (mul_le_mul_of_nonneg_right hx ?_)
    by_cases hw : w = 0
    · simp [hw]
    · exact (((hΩ.1 c).2.2 z hz).2.2.1 w hw).le
  refine ⟨K,hK,strip_acceleration hp hS,fun j t ht y => (h y j t ht).1,hg,
    fun j t ht y => (h y j t ht).2.2,?_⟩
  intro j t ht y
  obtain ⟨c,x,hx,rfl⟩ := Orbit.covered (n := n) y
  exact (volume_cofactor_bound hΩ ((hp j).positive t) c hx hK.le (hg j t ht c _ hx)).1

end ComplexFiberBundle.Geometry.Mabuchi.BB
end
