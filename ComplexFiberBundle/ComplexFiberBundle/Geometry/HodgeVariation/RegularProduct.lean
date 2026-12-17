import ComplexFiberBundle.Geometry.HodgeVariation.RegularKernel
import ComplexFiberBundle.Geometry.HodgeVariation.SliceLocalProduct
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open TwoLevelSlice
variable {E G N H : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {X : Type*} {q : X} {R : Y → X → Prop} {O : Set Y}
    (I : E →L[ℂ] Y) (L : Y →L[ℂ] E)
    {d : ℕ} {a : G × (Fin d → ℂ) → E}
    {B : G × (Fin d → ℂ) →L[ℂ] E}
    (e : ((G × (Fin d → ℂ)) × N) ≃L[ℂ] E)

omit [CompleteSpace E] [CompleteSpace G] [CompleteSpace N] in
theorem measured_immersion (hl : Function.LeftInverse L I)
    (ht : range (fun g : G => I (B (g,0))) = closure O)
    (he : ∀ v, e (v,0) = B v)
    (ha : a 0 = 0) (sa : ContDiffAt ℝ 1 a 0)
    (da : HasFDerivAt a (B.restrictScalars ℝ) 0) :
    Immersion O (I ∘ a) := by
  let T := I.comp B
  have hT : HasFDerivAt (I ∘ a) (T.restrictScalars ℝ) 0 :=
    (I.restrictScalars ℝ).hasFDerivAt.comp 0 da
  let J := (ContinuousLinearMap.fst ℂ (G × (Fin d → ℂ)) N).comp
    (e.symm.toContinuousLinearMap.comp L)
  have hj : Function.LeftInverse J T := by
    intro v
    change (e.symm (L (I (B v)))).1 = v
    rw [hl (B v),← he,e.symm_apply_apply]
  refine ⟨by simp [ha],(I.restrictScalars ℝ).contDiff.contDiffAt.comp 0 sa,
    ?_,?_,?_,?_⟩
  · have di : HasFDerivAt (fun y : (Fin d → ℂ) => ((0 : G),y))
        (ContinuousLinearMap.inr ℝ G (Fin d → ℂ)) 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : G) (0 : (Fin d → ℂ))).prodMk
        (hasFDerivAt_id (0 : (Fin d → ℂ)))
    exact (hasFDerivAt_of_restrictScalars ℝ
      (f' := T.comp (ContinuousLinearMap.inr ℂ G (Fin d → ℂ)))
      (hT.comp (f := fun y : (Fin d → ℂ) => ((0 : G),y)) 0 di) rfl).differentiableAt
  · rw [hT.fderiv]
    exact hj.injective
  · have hr : range T = {x : Y | T (J x) = x} := by
      ext x
      constructor
      · rintro ⟨v,rfl⟩
        exact congrArg T (hj v)
      · exact fun hx => ⟨J x,hx⟩
    rw [hT.fderiv]
    change IsClosed (range T)
    rw [hr]
    exact isClosed_eq (T.continuous.comp J.continuous) continuous_id
  · rw [hT.fderiv]
    exact ht

omit [CompleteSpace E] in
/-- Pass from smooth orbit and slice directions in the linearized
equation to an honest local product for all nearby representatives.
The quotient test concerns only individual configurations. -/
theorem product_of_regular_solution (hl : Function.LeftInverse L I)
    (ht : range (fun g : G => I (B (g,0))) = closure O)
    (he : ∀ v, e (v,0) = B v)
    {D : E →L[ℂ] N} (hD : ∀ v w, D (e (v,w)) = w) {F : E → N}
    (hf : F 0 = 0) (sf : ContDiffAt ℂ 1 F 0) (df : HasFDerivAt F D 0)
    (ha : a 0 = 0) (sa : ContDiffAt ℝ 1 a 0)
    (da : HasFDerivAt a (B.restrictScalars ℝ) 0)
    (hz : ∀ᶠ x in 𝓝 0, F (a x) = 0)
    (hr : ∀ᶠ y in 𝓝 0, ∀ x, R y x → I (L y) = y ∧ F (L y) = 0)
    (π : (Fin d → ℂ) → X) (hπ : π 0 = q)
    (hq : ∀ᶠ z in 𝓝 0, ∀ x, R (I (a z)) x → π z.2 = x) :
    ∃ C : LocalProduct O R q,
      ∃ b : (Fin C.d → ℂ) ≃L[ℂ] (Fin d → ℂ), ∀ y, C.label y = π (b y) := by
  have cov : ∀ U ∈ 𝓝 0, ∀ᶠ y in 𝓝 0, (∃ x, R y x) → y ∈ (I ∘ a) '' U := by
    intro U hU
    have h := regular_coverage e he hD hf sf df ha sa da hz U hU
    have ht₁ : Tendsto L (𝓝 0) (𝓝 0) := by
      simpa only [ContinuousAt,map_zero] using (L.continuous.continuousAt (x := 0))
    filter_upwards [hr,ht₁.eventually h] with y hy h'
    rintro ⟨x,hx⟩
    obtain ⟨v,hv,heq⟩ := h' (hy x hx).2
    exact ⟨v,hv,(congrArg I heq).trans (hy x hx).1⟩
  let C : LocalProduct O R q := {
    GroupModel := G
    ng := inferInstance
    rg := inferInstance
    cg := inferInstance
    d := d
    act := I ∘ a
    chart := measured_immersion I L e hl ht he ha sa da
    label := π
    origin := hπ
    cover := cov
    quotient := hq }
  exact ⟨C,ContinuousLinearEquiv.refl ℂ (Fin d → ℂ),fun _ => rfl⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
end
