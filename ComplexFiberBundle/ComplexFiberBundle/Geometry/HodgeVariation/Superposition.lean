import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The compact-open condition on the whole parameter space. -/
theorem superposition_open {E : Type*} [TopologicalSpace E] {U : Set E} (hU : IsOpen U) :
    IsOpen {u : C(K,E) | ∀ x, u x ∈ U} := by
  simpa only [MapsTo,mem_univ,forall_true_left] using
    (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_univ (X := K)) hU)

universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Extension to the ambient function space. Only its restriction to
maps taking values in the prescribed open domain will be used. -/
def superpose (f : E → F) (u : C(K,E)) : C(K,F) := by
  classical
  exact if h : Continuous (f ∘ u) then ⟨f ∘ u,h⟩ else 0

omit [CompactSpace K] in
theorem superpose_apply {U : Set E} {f : E → F} (hf : ContinuousOn f U)
    {u : C(K,E)} (hu : ∀ x, u x ∈ U) (x : K) : superpose f u x = f (u x) := by
  have h : Continuous (f ∘ u) := continuousOn_univ.mp
    (hf.comp u.continuous.continuousOn (fun y _ => hu y))
  rw [superpose,dite_eq_left h]
  rfl

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- A continuous field of operators defines an operator on sections.
The norm bound uses the same supremum for both fields. -/
def pointwiseOperator : C(K,E →L[ℝ] F) →L[ℝ] C(K,E) →L[ℝ] C(K,F) := by
  let B : C(K,E →L[ℝ] F) →ₗ[ℝ] C(K,E) →ₗ[ℝ] C(K,F) :=
    { toFun := fun A =>
        { toFun := fun v => ⟨fun x => A x (v x),A.continuous.clm_apply v.continuous⟩
          map_add' := fun v w => ContinuousMap.ext fun x => map_add (A x) (v x) (w x)
          map_smul' := fun a v => ContinuousMap.ext fun x => map_smul (A x) a (v x) }
      map_add' := fun A B => LinearMap.ext fun v => ContinuousMap.ext fun x => rfl
      map_smul' := fun a A => LinearMap.ext fun v => ContinuousMap.ext fun x => rfl }
  refine LinearMap.mkContinuous₂ (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    (E := C(K,E →L[ℝ] F)) (F := C(K,E)) (G := C(K,F)) B 1 ?_
  intro A v
  rw [one_mul]
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg v))).mpr ?_
  intro x
  exact ((A x).le_opNorm (v x)).trans
    (mul_le_mul (A.norm_coe_le_norm x) (v.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _))

/-- Compactness of the image gives one radius for the derivative
estimate at every point of the parameter space. -/
theorem superpose_hasFDerivAt {U : Set E} {f : E → F} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {u : C(K,E)} (hu : ∀ x, u x ∈ U) :
    HasFDerivAt (superpose f) (pointwiseOperator (superpose (fderiv ℝ f) u)) u := by
  obtain ⟨hd,hf'⟩ := (contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hf
  have hc := isCompact_range u.continuous
  have hs : range u ⊆ U := by rintro _ ⟨x,rfl⟩; exact hu x
  obtain ⟨r,hr,hrU⟩ := hc.exists_thickening_subset_open hU hs
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hosc := hc.uniformContinuousAt_of_continuousAt (fderiv ℝ f)
    (fun z hz => hf'.continuousOn.continuousAt (hU.mem_nhds (hs hz)))
    (r := {p | dist p.1 p.2 < ε})
    (Metric.mem_uniformity_dist.mpr ⟨ε,hε,fun _ _ h => h⟩)
  obtain ⟨δ,hδ,hbound⟩ := Metric.mem_uniformity_dist.mp hosc
  let R := min r δ
  have hR : 0 < R := lt_min hr hδ
  have hball (x : K) : ball (u x) R ⊆ U := fun z hz =>
    hrU (mem_thickening_iff.mpr ⟨u x,mem_range_self x,(lt_min_iff.mp (mem_ball.mp hz)).1⟩)
  filter_upwards [ball_mem_nhds u hR] with v hv
  have hnear (x : K) : v x ∈ ball (u x) R :=
    mem_ball.mpr ((ContinuousMap.dist_apply_le_dist x).trans_lt (mem_ball.mp hv))
  have hvU (x : K) : v x ∈ U := hball x (hnear x)
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg (v - u)))).mpr ?_
  intro x
  change ‖superpose f v x - superpose f u x -
    superpose (fderiv ℝ f) u x (v x - u x)‖ ≤ ε * ‖v - u‖
  rw [superpose_apply hf.continuousOn hvU,superpose_apply hf.continuousOn hu,
    superpose_apply hf'.continuousOn hu]
  have hdiff (z : E) (hz : z ∈ ball (u x) R) : DifferentiableAt ℝ f z :=
    (hd z (hball x hz)).differentiableAt (hU.mem_nhds (hball x hz))
  have hvar (z : E) (hz : z ∈ ball (u x) R) :
      ‖fderiv ℝ f z - fderiv ℝ f (u x)‖ ≤ ε := by
    have h : dist (u x) z < δ := by rw [dist_comm]; exact (lt_min_iff.mp (mem_ball.mp hz)).2
    have hb : dist (fderiv ℝ f (u x)) (fderiv ℝ f z) < ε := hbound h (mem_range_self x)
    rw [← dist_eq_norm,dist_comm]
    exact hb.le
  exact ((convex_ball (u x) R).norm_image_sub_le_of_norm_fderiv_le'
    hdiff hvar (mem_ball_self hR) (hnear x)).trans
      (mul_le_mul_of_nonneg_left ((v-u).norm_coe_le_norm x) hε.le)

private theorem superpose_order {U : Set E} (hU : IsOpen U) (n : ℕ) :
    ∀ (Z : Type u) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f : E → Z),
      ContDiffOn ℝ ∞ f U → ContDiffOn ℝ n (superpose f) {u : C(K,E) | ∀ x, u x ∈ U} := by
  induction n with
  | zero =>
    intro Z _ _ f hf
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hu => (superpose_hasFDerivAt hU hf hu).continuousAt.continuousWithinAt
  | succ n ih =>
    intro Z _ _ f hf
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen (superposition_open hU)]
    refine ⟨fun _ hu => (superpose_hasFDerivAt hU hf hu).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hf).2
    have hl : ContDiff ℝ n (pointwiseOperator (K := K) (E := E) (F := Z)) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n) (E := C(K,E →L[ℝ] Z))
        (F := C(K,E) →L[ℝ] C(K,Z)) (pointwiseOperator (K := K) (E := E) (F := Z))
    exact (hl.comp_contDiffOn (ih (E →L[ℝ] Z) (fderiv ℝ f) hd)).congr fun _ hu =>
      (superpose_hasFDerivAt hU hf hu).fderiv

/-- Smooth superposition, in the supremum norm, over any compact space.
Neither the compact space nor the open domain needs to be nonempty. -/
theorem superpose_contDiffOn {U : Set E} {f : E → F} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (superpose f) {u : C(K,E) | ∀ x, u x ∈ U} :=
  contDiffOn_infty.mpr fun n => superpose_order hU n F f hf

/-- In particular the same operator realizes pointwise composition
throughout a neighborhood of each admissible map. -/
theorem superposition {U : Set E} {f : E → F} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) :
    ∃ T : C(K,E) → C(K,F), ∀ u : C(K,E), (∀ x, u x ∈ U) →
      ContDiffAt ℝ ∞ T u ∧ ∀ᶠ w in 𝓝 u, ∀ x : K, T w x = f (w x) := by
  refine ⟨superpose f,fun u hu => ?_⟩
  have ho := (superposition_open hU).mem_nhds (show u ∈ {v : C(K,E) | ∀ x, v x ∈ U} from hu)
  exact ⟨(superpose_contDiffOn hU hf).contDiffAt ho,
    (show ∀ᶠ w in 𝓝 u, ∀ x, w x ∈ U from ho).mono fun _ hw => superpose_apply hf.continuousOn hw⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
