import ComplexFiberBundle.Geometry.HodgeVariation.InjectiveDerivative
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic

noncomputable section

open Set Filter TopologicalSpace
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry.MultiComplexRegularity

namespace ComplexFiberBundle.Analysis.ComplexAnalysis

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {A B : Opens V} {x : A} {f : A → B}

private theorem ambient_analytic
    (h : ∀ᶠ u in 𝓝 x, ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,V) 1 f u)
    {F : V → V} (he : ∀ z : A, F z = (f z).val) :
    AnalyticAt ℂ F x.val := by
  let _ : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  let _ : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  obtain ⟨U,hU,hUo,hx⟩ := mem_nhds_iff.mp
    (show {u | ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,V) 1 f u} ∈ 𝓝 x from h)
  refine differentiableOn_analyticOnNhd (A.isOpen.isOpenMap_subtype_val U hUo) ?_ _
    (mem_image_of_mem _ hx)
  rintro _ ⟨z,hz,rfl⟩
  have hd : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,V) 1 F z.val := by
    apply (contMDiffAt_subtype_iff (U := A) (x := z) (f := F)).mp
    rw [show (fun u : A => F u.val) = Subtype.val ∘ f from funext he]
    exact (contMDiff_subtype_val _).comp _ (hU hz)
  exact (hd.contDiffAt.differentiableAt (by simp)).differentiableWithinAt

/-- An open-set holomorphic germ, given in the open submanifold charts,
is smooth as a real germ. -/
theorem open_holomorphic_real_smooth [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (h : ∀ᶠ u in 𝓝 x, ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,V) 1 f u) :
    ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ f x := by
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let F : V → V := Function.extend Subtype.val (Subtype.val ∘ f) (fun _ => 0)
  have he (z : A) : F z = (f z).val := Subtype.val_injective.extend_apply _ _ _
  have ha := ambient_analytic h he
  apply (ContMDiffAt.subtypeVal_comp_iff B f x).mp
  rw [show Subtype.val ∘ f = fun z : A => F z.val from (funext he).symm]
  apply (contMDiffAt_subtype_iff (U := A) (x := x) (f := F)).mpr
  exact ((ha.contDiffAt (n := ∞)).restrict_scalars ℝ).contMDiffAt

/-- The analytic inverse function theorem applied to the actual
derivative of the injective germ. -/
theorem analytic_inverse_germ {F : V → V} {y : V}
    (ha : AnalyticAt ℂ F y) {U : Set V} (hu : U ∈ 𝓝 y) (hi : InjOn F U) :
    ∃ G : V → V, AnalyticAt ℂ G (F y) ∧
      (∀ᶠ z in 𝓝 (F y), F (G z) = z) ∧ (∀ᶠ z in 𝓝 y, G (F z) = z) := by
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let hD := injective_derivative_isUnit ha hu hi
  let L := ContinuousLinearEquiv.ofUnit hD.unit
  have hd : HasStrictFDerivAt F L.toContinuousLinearMap y := ha.hasStrictFDerivAt
  let e := hd.toOpenPartialHomeomorph F
  have hm : y ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  refine ⟨e.symm,?_,hd.eventually_right_inverse,hd.eventually_left_inverse⟩
  obtain ⟨p,hp⟩ := ha
  apply (e.hasFPowerSeriesAt_symm hm (p := p) hp (i := L) ?_).analyticAt
  apply (continuousMultilinearCurryFin1 ℂ V V).injective
  exact (hp.hasFDerivAt.unique hd.hasFDerivAt).trans
    ((continuousMultilinearCurryFin1 ℂ V V).apply_symm_apply L.toContinuousLinearMap).symm

/-- The inverse is represented by a map of the given open submanifolds.
Both inverse laws hold as germs. -/
theorem open_holomorphic_inverse
    (h : ∀ᶠ u in 𝓝 x, ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,V) 1 f u)
    (hi : ∃ U ∈ 𝓝 x, Set.InjOn f U) :
    ∃ g : B → A, (∀ᶠ b in 𝓝 (f x), ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,V) 1 g b ∧ f (g b) = b) ∧
      (∀ᶠ u in 𝓝 x, g (f u) = u) := by
  classical
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let F : V → V := Function.extend Subtype.val (Subtype.val ∘ f) (fun _ => 0)
  have he (z : A) : F z = (f z).val := Subtype.val_injective.extend_apply _ _ _
  have ha := ambient_analytic h he
  obtain ⟨U,hu,hi⟩ := hi
  have hi' : InjOn F (Subtype.val '' U) := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ e
    rw [he,he] at e
    exact congrArg Subtype.val (hi hu hv (Subtype.ext e))
  obtain ⟨G,hG,hr,hl⟩ := analytic_inverse_germ ha
    (A.isOpen.isOpenMap_subtype_val.image_mem_nhds hu) hi'
  have h0 := hl.self_of_nhds
  rw [he] at hG hr h0
  let g := fun b : B => if h : G b ∈ A then (⟨G b,h⟩ : A) else x
  have tb : Tendsto (Subtype.val : B → V) (𝓝 (f x)) (𝓝 (f x).val) :=
    continuous_subtype_val.continuousAt
  have hg : Subtype.val ∘ g =ᶠ[𝓝 (f x)] G ∘ Subtype.val := by
    have hm : G (f x).val ∈ A := by rw [h0]; exact x.property
    filter_upwards [tb.eventually (hG.continuousAt.eventually (A.isOpen.eventually_mem hm))]
      with b hb
    have hb' : G b.val ∈ A := hb
    simp only [Function.comp_apply,g,dite_eq_left hb']
  refine ⟨g,?_,?_⟩
  · filter_upwards [tb.eventually hr,tb.eventually hG.eventually_analyticAt,
      hg.eventuallyEq_nhds] with b hb hab heq
    constructor
    · have hd : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,V) ∞ (G ∘ Subtype.val) b :=
        (contMDiffAt_subtype_iff (U := B) (x := b) (f := G)).mpr hab.contDiffAt.contMDiffAt
      have hg' : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,V) ∞ g b :=
        (ContMDiffAt.subtypeVal_comp_iff A g b).mp (hd.congr_of_eventuallyEq heq)
      exact hg'.of_le (by simp)
    · apply Subtype.ext
      rw [← he,show (g b).val = G b.val from heq.self_of_nhds]
      exact hb
  · have ta : Tendsto (Subtype.val : A → V) (𝓝 x) (𝓝 x.val) :=
      continuous_subtype_val.continuousAt
    filter_upwards [ta.eventually hl,h.self_of_nhds.continuousAt.eventually hg] with u hu heq
    apply Subtype.ext
    rw [show (g (f u)).val = G (f u).val from heq,← he]
    exact hu

end ComplexFiberBundle.Analysis.ComplexAnalysis
end
