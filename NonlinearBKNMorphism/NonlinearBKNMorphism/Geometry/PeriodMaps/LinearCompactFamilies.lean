import NonlinearBKNMorphism.Geometry.PeriodMaps.AnalyticCompactFamily
import NonlinearBKNMorphism.Geometry.PeriodMaps.CompactOperatorEstimate

noncomputable section
open Filter Topology Set
open scoped ContDiff
namespace ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {E X Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

theorem compact_prod (A : X →L[ℂ] E) (B : X →L[ℂ] Z)
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) : IsCompactOperator (A.prod B) := by
  obtain ⟨K,hK,h⟩ := hA
  obtain ⟨J,hJ,g⟩ := hB
  exact ⟨K ×ˢ J,hK.prod hJ,(inter_mem h g)⟩

variable {ι : Type*} [Fintype ι] {F : ι → Type*}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]

theorem compact_pi (A : ∀ i, X →L[ℂ] F i) (h : ∀ i, IsCompactOperator (A i)) :
    IsCompactOperator (ContinuousLinearMap.pi A) := by
  choose K hK hh using h
  refine ⟨univ.pi K,isCompact_univ_pi hK,?_⟩
  have ht : ∀ᶠ x in 𝓝 (0 : X), ∀ i, A i x ∈ K i := eventually_all.mpr hh
  exact ht.mono fun _ hx i _ => hx i

def bundleLinear : (∀ i, X →L[ℂ] F i) →L[ℂ] (X →L[ℂ] ∀ i, F i) := by
  let A : (∀ i, X →L[ℂ] F i) →ₗ[ℂ] (X →L[ℂ] ∀ i, F i) :=
    { toFun := ContinuousLinearMap.pi
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine A.mkContinuous 1 (fun a => ?_)
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  exact fun i => ((a i).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (norm_le_pi_norm a i) (norm_nonneg _))

theorem diff_pi {a : E → ∀ i, X →L[ℂ] F i} {t : E}
    (h : ∀ i, DifferentiableAt ℂ (fun x => a x i) t) :
    DifferentiableAt ℂ (fun x => ContinuousLinearMap.pi (a x)) t :=
  (bundleLinear (X := X) (F := F)).differentiableAt.comp t (differentiableAt_pi.mpr h)

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

def applyFamily : C(K,X →L[ℂ] Z) →L[ℂ] (X →L[ℂ] C(K,Z)) := by
  let R (a : C(K,X →L[ℂ] Z)) : X →ₗ[ℂ] C(K,Z) :=
    { toFun := fun x => ⟨fun k => a k x,a.continuous.clm_apply continuous_const⟩
      map_add' := fun u v => ContinuousMap.ext fun k => map_add (a k) u v
      map_smul' := fun r x => ContinuousMap.ext fun k => map_smul (a k) r x }
  have hb (a : C(K,X →L[ℂ] Z)) (x : X) : ‖R a x‖ ≤ ‖a‖ * ‖x‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    exact fun k => ((a k).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (a.norm_coe_le_norm k) (norm_nonneg x))
  let L : C(K,X →L[ℂ] Z) →ₗ[ℂ] (X →L[ℂ] C(K,Z)) :=
    { toFun := fun a => (R a).mkContinuous ‖a‖ (hb a)
      map_add' := by intro _ _; ext x k; rfl
      map_smul' := by intro _ _; ext x k; rfl }
  refine LinearMap.mkContinuous (𝕜 := ℂ) (E := C(K,X →L[ℂ] Z)) (F := X →L[ℂ] C(K,Z))
    L 1 (fun a => ?_)
  rw [one_mul]
  exact ContinuousLinearMap.opNorm_le_bound (L a) (norm_nonneg a) (hb a)

theorem applyFamily_eval (a : C(K,X →L[ℂ] Z)) (x : X) (k : K) :
    applyFamily a x k = a k x := rfl

end ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
end
