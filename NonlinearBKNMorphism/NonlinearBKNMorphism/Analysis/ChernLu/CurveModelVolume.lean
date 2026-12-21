import NonlinearBKNMorphism.Analysis.ChernLu.CurveRechart
import Batteries.Tactic.OpenPrivate

/-!
# Invariance of the surface volume under a linear change of model

Use a real basis in the plane and its transport in the original model.
The two Gram matrices then agree, and Haar measure transforms by the
same basis map. This comparison is on the common underlying space.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.Curve.ScalarModel

open Complex Filter Set Bochner Coupling.Global Subfibrations MeasureTheory
open scoped Manifold Topology ContDiff
open private MetricTensor.image_measurable from NonlinearBKNMorphism.Analysis.Bochner.MetricVolume

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S]
    {e : ℂ ≃L[ℂ] B} (C : Compatible S e)
    (Ω : Subfibrations.TwoForm B S) (hΩ : Hermitian (baseComplex B S) Ω)

attribute [local instance] realAtlas realFinite

local notation "c" => chartAt ℂ
local notation "d" => chartAt B
local notation "Ψ" => pullTwo ℂ (id : S → S) Ω
local notation "g" => baseMetric Ω hΩ
local notation "g'" => baseMetric Ψ (C.hermitian Ω hΩ)

theorem Compatible.metric (x : S) (v w : ℂ) :
    (g').form x v w = (g).form x (e v) (e w) := by
  change (Ψ) x ![v,I • w] = val Ω x ![e v,I • e w]
  refine (pullTwo_apply (A := ℂ) Ω (id : S → S) x v (I • w)).trans ?_
  change val Ω x ![D ℂ B (id : S → S) x v,D ℂ B (id : S → S) x (I • w)] = _
  rw [C.jac,C.jac,map_smul]

private theorem vector_inv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {X : Type*} [TopologicalSpace X] [ChartedSpace V X]
    [IsManifold 𝓘(ℂ,V) 1 X] (i x : X) (h : x ∈ (chartAt V i).source) (v : V) :
    (trivializationAt V (TangentSpace 𝓘(ℝ,V)) i).symmL ℝ x v =
      backD i (chartAt V i x) v := by
  rw [TangentBundle.symmL_trivializationAt h]
  change mfderivWithin 𝓘(ℝ,V) 𝓘(ℝ,V) (chartAt V i).symm
    (Set.range (id : V → V)) (chartAt V i x) v = _
  rw [Set.range_id, mfderivWithin_univ]
  exact backD_real i _ ((chartAt V i).map_source h) v

def realModel (e : ℂ ≃L[ℂ] B) : ℂ ≃L[ℝ] B where
  toLinearEquiv := e.toLinearEquiv.restrictScalars ℝ
  continuous_toFun := e.continuous
  continuous_invFun := e.symm.continuous

def transported (e : ℂ ≃L[ℂ] B) : Module.Basis (Fin 2) ℝ B :=
  basisOneI.map (realModel e).toLinearEquiv

theorem Compatible.density (i x : S) (hi : x ∈ (c i).source) :
    (g').density basisOneI 1 i x = (g).density (transported e) 1 i x := by
  have hj : x ∈ (d i).source := by rw [← C.source]; exact hi
  let u (j : Fin 2) : ℂ := (trivializationAt ℂ (TangentSpace 𝓘(ℝ,ℂ)) i).symmL ℝ x (basisOneI j)
  let v (j : Fin 2) : B := (trivializationAt B (TangentSpace 𝓘(ℝ,B)) i).symmL ℝ x (e (basisOneI j))
  have hv (j : Fin 2) : e (u j) = v j := by
    unfold u v
    rw [vector_inv i x hi, vector_inv i x hj, C.inverse_jac i ((c i).map_source hi), C.value]
  unfold MetricTensor.density
  congr 4
  ext j k
  rw [LinearMap.BilinForm.toMatrix_apply,LinearMap.BilinForm.toMatrix_apply]
  change (g').form x (u j) (u k) = (g).form x (v j) (v k)
  rw [C.metric,hv,hv]

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S]

/-- The two top forms give the same Borel measure on the same space. -/
theorem Compatible.volume (hn : Module.finrank ℂ B = 1) :
    wedgeVolume Ψ (C.hermitian Ω hΩ) = wedgeVolume Ω hΩ := by
  let b := transported e
  let E := e.toHomeomorph.toMeasurableEquiv
  have hE : b.addHaar = Measure.map E basisOneI.addHaar :=
    (basisOneI.map_addHaar (realModel e)).symm
  rw [wedgeVolume_eq_metric,wedgeVolume_eq_metric,Module.finrank_self,hn,
    (g).volume_basis (Module.finBasis ℝ B) 1 b,
    (g').volume_basis (Module.finBasis ℝ ℂ) 1 basisOneI]
  apply ((g').existsUnique_volume basisOneI 1).unique ((g').volume_spec _ _)
  intro i A ha hc
  have hd : A ⊆ (d i).source := by rw [← C.source]; exact hc
  have him : E ⁻¹' ((d i) '' A) = (c i) '' A := by
    ext z
    change e z ∈ (d i) '' A ↔ _
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨x,hx,e.injective ((C.value i x).trans h)⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,(C.value i x).symm⟩
  rw [(g).volume_spec b 1 i A ha hd,
    (g).chartMeasure_image b 1 i ha hd,(g').chartMeasure_image basisOneI 1 i ha hc,hE,
    E.measurableEmbedding.restrict_map,lintegral_map_equiv,him]
  apply setLIntegral_congr_fun (MetricTensor.image_measurable i ha hc)
  rintro _ ⟨x,hx,rfl⟩
  change (g).weight (transported e) 1 i (e (c i x)) = _
  rw [C.value,MetricTensor.weight,MetricTensor.weight,(d i).left_inv (hd hx),
    (c i).left_inv (hc hx), C.density Ω hΩ i x (hc hx)]

end NonlinearBKNMorphism.ChernLu.Normal.Curve.ScalarModel
