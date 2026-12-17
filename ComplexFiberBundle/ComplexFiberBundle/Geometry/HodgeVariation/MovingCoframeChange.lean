import ComplexFiberBundle.Geometry.HodgeVariation.CompleteMovingFields

noncomputable section
open Complex Filter Set
open scoped Topology ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open BeltramiEnergy Dirichlet Dirichlet.Parametric
namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι κ : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
    {j' : CurveAtlas X κ} {m : BeltramiRep j}

private theorem real_coframe (D : ℂ →L[ℝ] ℂ) {μ : ℂ}
    (he : D 1 + I * D I = μ * (D 1 - I * D I)) :
    ∃ a : ℂ, ∀ v, D v = coframe μ v * a := by
  let a := (D 1 - I * D I) / 2
  have h₁ : D 1 = (1 + μ) * a := by
    unfold a
    linear_combination he / 2
  have h₂ : D I = I * (1 - μ) * a := by
    unfold a
    linear_combination - I * he / 2 + (D I) * I_mul_I
  refine ⟨a,?_⟩
  intro v
  have hv : v.re • (1:ℂ) + v.im • I = v := by
    rw [← Complex.coe_smul,← Complex.coe_smul,smul_eq_mul,smul_eq_mul,mul_one,re_add_im]
  calc
    D v = D (v.re • (1:ℂ) + v.im • I) := by rw [hv]
    _ = coframe μ v * a := by
      rw [map_add,map_smul,map_smul,h₁,h₂,← Complex.coe_smul,← Complex.coe_smul,
        smul_eq_mul,smul_eq_mul,coframe_apply]
      conv_rhs => rw [← re_add_im v]
      simp only [map_add,map_mul,conj_ofReal,conj_I]
      ring

/-- In one pair of local coordinates the differential of the moving
chart belongs to the line of the normalized Beltrami coframe. -/
def InCoframe (j' : CurveAtlas X κ) (m : BeltramiRep j) (i : ι) (k : κ) (x : X) : Prop :=
  let ζ := j'.e k ∘ (j.e i).symm
  let u := j.e i x
  DifferentiableAt ℝ ζ u ∧ ∃ a : ℂ, ∀ v,
    fderiv ℝ ζ u v = coframe (higgsFactor * m.v i u) v * a

theorem coframe_of_beltrami {i : ι} {k : κ} {x : X}
    (h : DifferentiableAt ℝ (j'.e k ∘ (j.e i).symm) (j.e i x))
    (he : let D := fderiv ℝ (j'.e k ∘ (j.e i).symm) (j.e i x)
          D 1 + I * D I = higgsFactor * m.v i (j.e i x) * (D 1 - I * D I)) :
    InCoframe j' m i k x :=
  ⟨h,real_coframe _ he⟩

theorem InCoframe.source {i i' : ι} {k : κ} {x : X} (h : InCoframe j' m i k x)
    (hi : x ∈ (j.e i).source) (hi' : x ∈ (j.e i').source) :
    InCoframe j' m i' k x := by
  obtain ⟨hd,a,ha⟩ := h
  let u := j.e i' x
  let g := fun z => j.e i ((j.e i').symm z)
  let f := j'.e k ∘ (j.e i).symm
  have he : g u = j.e i x := by unfold g u; rw [(j.e i').left_inv hi']
  have h₁ : HasDerivAt g (j.jac i' i x) u := (j.compatible i' i x hi' hi).hasDerivAt
  have h₂ : HasFDerivAt f (fderiv ℝ f (j.e i x)) (g u) := by
    rw [he]
    exact hd.hasFDerivAt
  have ht : j'.e k ∘ (j.e i').symm =ᶠ[𝓝 u] f ∘ g := by
    have ht' : (j.e i').symm u ∈ (j.e i).source := by
      unfold u; rw [(j.e i').left_inv hi']; exact hi
    filter_upwards [((j.e i').continuousAt_symm ((j.e i').map_source hi')).eventually
      ((j.e i).open_source.eventually_mem ht')] with z hz
    exact congrArg (j'.e k) ((j.e i).left_inv hz).symm
  have hh := (h₂.comp u (h₁.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq ht
  refine ⟨hh.differentiableAt,j.jac i' i x * a,?_⟩
  intro v
  have hμ : j.jac i' i x * (higgsFactor * m.v i' u) =
      conj (j.jac i' i x) * (higgsFactor * m.v i (j.e i x)) := by
    unfold u
    linear_combination higgsFactor * m.law i' i x hi' hi
  rw [hh.fderiv]
  change fderiv ℝ f (j.e i x) (v * j.jac i' i x) = _
  rw [mul_comm v,ha,coframe_change _ _ _ hμ]
  ring

theorem InCoframe.target {i : ι} {k k' : κ} {x : X} (h : InCoframe j' m i k x)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j'.e k).source)
    (hk' : x ∈ (j'.e k').source) : InCoframe j' m i k' x := by
  obtain ⟨hd,a,ha⟩ := h
  let u := j.e i x
  let f := j'.e k ∘ (j.e i).symm
  let g := fun z => j'.e k' ((j'.e k).symm z)
  have he : f u = j'.e k x := by unfold f u; rw [Function.comp_apply,(j.e i).left_inv hi]
  have h₁ : HasDerivAt g (j'.jac k k' x) (f u) := by
    rw [he]
    exact (j'.compatible k k' x hk hk').hasDerivAt
  have ht : j'.e k' ∘ (j.e i).symm =ᶠ[𝓝 u] g ∘ f := by
    have ht' : (j.e i).symm u ∈ (j'.e k).source := by
      unfold u; rw [(j.e i).left_inv hi]; exact hk
    filter_upwards [((j.e i).continuousAt_symm ((j.e i).map_source hi)).eventually
      ((j'.e k).open_source.eventually_mem ht')] with z hz
    exact congrArg (j'.e k') ((j'.e k).left_inv hz).symm
  have hh := ((h₁.hasFDerivAt.restrictScalars ℝ).comp u hd.hasFDerivAt).congr_of_eventuallyEq ht
  refine ⟨hh.differentiableAt,a * j'.jac k k' x,?_⟩
  intro v
  rw [hh.fderiv]
  change fderiv ℝ f (j.e i x) v * j'.jac k k' x = _
  rw [ha,mul_assoc]

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
