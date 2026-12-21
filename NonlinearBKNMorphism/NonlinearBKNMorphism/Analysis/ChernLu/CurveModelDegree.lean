import NonlinearBKNMorphism.Analysis.ChernLu.CurveModelVolume

/-!
# Invariance of the actual tangent degree under a linear change of model

The frames unitary at a given centre differ by a constant of modulus
one. Their logarithmic weights agree after the linear reparametrization.
The real Levi identity therefore compares the two Chern curvatures.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.Curve

open Complex Filter Set Bochner Coupling.Global Subfibrations MeasureTheory
open scoped Manifold Topology ContDiff

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S]

attribute [local instance] realAtlas realFinite

namespace ScalarModel

variable [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S]
    {e : ℂ ≃L[ℂ] B} (C : Compatible S e)
    (Ω : Subfibrations.TwoForm B S) (hΩ : Hermitian (baseComplex B S) Ω)

local notation "c" => chartAt ℂ
local notation "d" => chartAt B
local notation "Ψ" => pullTwo ℂ (id : S → S) Ω
local notation "hΨ" => C.hermitian Ω hΩ

omit [FiniteDimensional ℂ B] in
private theorem rotate (A : B [⋀^Fin 2]→L[ℝ] ℝ) (v : B) (a : ℂ) (ha : ‖a‖ ^ 2 = 1) :
    A ![a • v,I • (a • v)] = A ![v,I • v] := by
  let M := Graphs.Hamiltonian.bilinear A
  have hv (u : B) : M u u = 0 :=
    A.map_eq_zero_of_eq ![u,u] (i := 0) (j := 1) rfl (by decide)
  have he : M (I • v) v = - M v (I • v) := by
    have hs := hv (I • v + v)
    simp only [map_add,LinearMap.add_apply,hv,zero_add,add_zero] at hs
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hs)
  have h : a • v = a.re • v + a.im • (I • v) :=
    NonlinearHodge.PaperGeometry.complex_smul_split a v
  change M (a • v) (I • (a • v)) = M v (I • v)
  rw [h,smul_add,smul_comm I a.re,smul_comm I a.im,smul_smul,I_mul_I,neg_one_smul]
  simp only [map_add,map_smul,map_neg,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,hv,he]
  rw [Complex.sq_norm,Complex.normSq_apply] at ha
  refine Eq.trans (b := (a.re * a.re + a.im * a.im) * M v (I • v)) (by ring) ?_
  rw [ha,one_mul]

section Frame

variable [Unique (Index B)]

local instance scalarIndex : Unique (Index ℂ) :=
  Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp
    (show Fintype.card (Index ℂ) = 1 by simp [Index]))

private theorem Compatible.frame_ratio (x : S) :
    ∃ a : ℂ, ‖a‖ ^ 2 = 1 ∧
      e (unitaryFrame Ψ (hΨ) x default) = a • unitaryFrame Ω hΩ x default := by
  let u := unitaryFrame Ψ (hΨ) x default
  let v := unitaryFrame Ω hΩ x default
  let a := coeff Ω hΩ x (e u)
  have ha : e u = a • v := (coeff_mul Ω hΩ x _).symm
  have hu : (baseMetric Ψ (hΨ)).form x u u = 1 := by
    simpa only [realFrame, Sum.elim_inl, ite_true] using!
      unitaryFrame_spec Ψ (hΨ) x (.inl default) (.inl default)
  have hv : ‖unitary Ω hΩ x v‖ ^ 2 = 1 := by
    rw [unitary_norm]
    simpa only [realFrame, Sum.elim_inl, ite_true] using!
      unitaryFrame_spec Ω hΩ x (.inl default) (.inl default)
  refine ⟨a,?_,ha⟩
  rw [C.metric Ω hΩ] at hu
  change val Ω x ![e u,I • (e u)] = 1 at hu
  rw [← unitary_norm Ω hΩ,ha,map_smul,norm_smul,mul_pow,hv,mul_one] at hu
  exact hu

private theorem Compatible.weights (i : S) :
    (tangent Ψ (hΨ)).weightChart i i =ᶠ[𝓝 (c i i)]
      (tangent Ω hΩ).weightChart i i ∘ e := by
  obtain ⟨a,ha,he⟩ := C.frame_ratio Ω hΩ i
  filter_upwards [in_target i] with z hz
  let x := (c i).symm z
  have h : e (frame Ψ (hΨ) i x) = a • frame Ω hΩ i x := by
    rw [frame,frame,C.inverse_jac i ((c i).map_source ((c i).map_target hz)), C.value,he,map_smul]
  change Real.log (‖unitary Ψ (hΨ) x (frame Ψ (hΨ) i x)‖ ^ 2) =
    Real.log (weight Ω hΩ i ((d i).symm (e z)))
  rw [unitary_norm,← C.inverse]
  change Real.log ((baseMetric Ψ (hΨ)).form x (frame Ψ (hΨ) i x) (frame Ψ (hΨ) i x)) =
    Real.log (weight Ω hΩ i x)
  rw [C.metric Ω hΩ, h]
  change Real.log (val Ω x ![a • frame Ω hΩ i x, I • (a • frame Ω hΩ i x)]) = _
  rw [rotate _ _ _ ha,weight,unitary_norm]

theorem Compatible.curvature (x : S) :
    gaussian Ψ (hΨ) x / (2 * Real.pi) = gaussian Ω hΩ x / (2 * Real.pi) := by
  let F := (tangent Ω hΩ).weightChart x x
  let G := (tangent Ψ (hΨ)).weightChart x x
  let u := unitaryFrame Ψ (hΨ) x default
  let v := unitaryFrame Ω hΩ x default
  have hF : ContDiffAt ℝ ∞ F (e (c x x)) := by
    rw [C.value]
    exact (tangent Ω hΩ).chart_log x (mem_chart_target B x)
      ((d x).map_target (mem_chart_target B x))
  have hder : fderiv ℝ e (c x x) = (e.toContinuousLinearMap.restrictScalars ℝ) :=
    (e.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.fderiv
  obtain ⟨a,ha,he⟩ := C.frame_ratio Ω hΩ x
  have hd : levi G (c x x) ![u,I • u] = levi F (d x x) ![v,I • v] := by
    have hv : fderiv ℝ e (c x x) ∘ ![u,I • u] = ![a • v, I • (a • v)] := by
      rw [hder]
      funext i
      fin_cases i
      · exact he
      · exact (map_smul e I u).trans (congrArg (I • ·) he)
    rw [levi_congr (C.weights Ω hΩ x), levi_pull hF e.contDiff.contDiffAt,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,hv,
      C.value,rotate _ _ _ ha]
  rw [← tangent_value,← tangent_value]
  exact congrArg ((-(4 * Real.pi)⁻¹) * ·) hd

end Frame

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S]

theorem Compatible.degree (hn : Module.finrank ℂ B = 1) :
    tangentDegree Ω hΩ hn = tangentDegree Ψ (hΨ) (by simp) := by
  let _ := Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp
    (show Fintype.card (Index B) = 1 by simpa [Index] using hn))
  rw [tangentDegree_eq,tangentDegree_eq,C.volume Ω hΩ hn]
  exact integral_congr_ae (Eventually.of_forall fun x => (C.curvature Ω hΩ x).symm)

end ScalarModel

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S]

/-- The degree of the actual tangent line can be computed in complex
scalar charts, even when the original model is abstract. -/
theorem tangentDegree_complex_model
    (Ω : Subfibrations.TwoForm B S) (hΩ : Hermitian (baseComplex B S) Ω)
    (hn : Module.finrank ℂ B = 1) :
    ∃ (_ : ChartedSpace ℂ S) (_ : IsManifold 𝓘(ℂ,ℂ) 1 S)
      (Ψ : Subfibrations.TwoForm ℂ S) (hΨ : Hermitian (baseComplex ℂ S) Ψ),
      tangentDegree Ω hΩ hn = tangentDegree Ψ hΨ (by simp) := by
  let e := (LinearEquiv.ofFinrankEq (R := ℂ) ℂ B
    (by rw [Module.finrank_self,hn])).toContinuousLinearEquiv
  obtain ⟨A,hA,hc⟩ := ScalarModel.exists_scalar_model S e
  have h : ScalarModel.Compatible S e := hc
  exact ⟨A,hA,pullTwo ℂ id Ω,h.hermitian Ω hΩ,h.degree Ω hΩ hn⟩

end NonlinearBKNMorphism.ChernLu.Normal.Curve
