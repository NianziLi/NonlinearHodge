import ComplexFiberBundle.Geometry.HodgeVariation.ProductFiberMap

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.ProductGerm

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {s t : S}


def OverTransition
    (J : FiberSpace L (curveCoordinates A) s ≃ FiberSpace L (curveCoordinates A) t)
    (B D : QuotientChart L (curveCoordinates A)) (x : B.D.Pts) (y : D.D.Pts)
    (F : Coord B.D.dim → Coord D.D.dim) : Prop :=
  F x.val = y.val ∧ AnalyticAt ℂ F x.val ∧
    ∀ᶠ z in 𝓝 x.val, ∀ u : B.D.Pts, u.val = z → ∀ hu : (B.c u).1 = s,
      ∃ v : D.D.Pts, v.val = F z ∧ (J ⟨chartPoint B u,hu⟩).val = chartPoint D v

section
variable {J : FiberSpace L (curveCoordinates A) s ≃ FiberSpace L (curveCoordinates A) t}
    {B D : QuotientChart L (curveCoordinates A)} {x : B.D.Pts} {y : D.D.Pts}
    {F : Coord B.D.dim → Coord D.D.dim} {G₁ : Coord D.D.dim → Coord B.D.dim}

theorem OverTransition.inverse (h : OverTransition J B D x y F)
    (h' : OverTransition J.symm D B y x G₁) :
    ∀ᶠ z in 𝓝 x.val, z ∈ slice B s → F z ∈ slice D t ∧ G₁ (F z) = z := by
  have ht : Tendsto F (𝓝 x.val) (𝓝 y.val) := h.1 ▸ h.2.1.continuousAt.tendsto
  filter_upwards [h.2.2,ht.eventually h'.2.2] with z hz hw
  rintro ⟨u,eu,hu⟩
  obtain ⟨v,ev,he⟩ := hz u eu hu
  let a : FiberSpace L (curveCoordinates A) s := ⟨chartPoint B u,hu⟩
  have hv : (D.c v).1 = t := by
    change (chartPoint D v).val.1 = t
    rw [← he]
    exact (J a).property
  obtain ⟨u',eu',he'⟩ := hw v ev hv
  have hJ : (⟨chartPoint D v,hv⟩ : FiberSpace L (curveCoordinates A) t) = J a :=
    Subtype.ext he.symm
  rw [hJ,J.symm_apply_apply] at he'
  have huu : u = u' := B.inj (congrArg Subtype.val he')
  exact ⟨⟨v,ev,hv⟩,eu'.symm.trans ((congrArg Subtype.val huu.symm).trans eu)⟩

theorem OverTransition.speed (h : OverTransition J B D x y F)
    (h' : OverTransition J.symm D B y x G₁)
    {v : Coord B.D.dim} (hv : Speed (slice B s) x.val v) :
    Speed (slice D t) y.val (fderiv ℂ F x.val v) ∧
    fderiv ℂ G₁ y.val (fderiv ℂ F x.val v) = v := by
  obtain ⟨γ,hx,hγ,hu⟩ := hv
  have ht : Tendsto γ (𝓝 0) (𝓝 x.val) := hx ▸ hγ.continuousAt.tendsto
  have hm : ∀ᶠ r in 𝓝 (0:ℝ), F (γ r) ∈ slice D t ∧ G₁ (F (γ r)) = γ r := by
    filter_upwards [ht.eventually (h.inverse h'),hu] with r hr hu'
    exact hr hu'
  have hy : (F ∘ γ) 0 = y.val := by rw [Function.comp_apply,hx,h.1]
  have hd := (h.2.1.differentiableAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    (s := slice B s) |>.comp_hasDerivAt_of_eq 0 hγ hu hx.symm
  refine ⟨⟨F ∘ γ,hy,hd,hm.mono fun _ hr => hr.1⟩,?_⟩
  have hd' := (h'.2.1.differentiableAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    (s := slice D t) |>.comp_hasDerivAt_of_eq 0 hd (hm.mono fun _ hr => hr.1) hy.symm
  exact (hd'.congr_of_eventuallyEq (show γ =ᶠ[𝓝 0] G₁ ∘ F ∘ γ from
    hm.mono fun _ hr => hr.2.symm)).unique hγ

theorem OverTransition.tangent (h : OverTransition J B D x y F)
    (h' : OverTransition J.symm D B y x G₁)
    (hv : ∀ v, v ∈ HolProduct.velocities B s x ↔ FiberVelocity B s x v)
    (hv' : ∀ v, v ∈ HolProduct.velocities D t y ↔ FiberVelocity D t y v) :
    ∃ E : ↥(verticalTangent B s x) ≃ₗ[ℂ] ↥(verticalTangent D t y),
      (∀ v, (E v).val = fderiv ℂ F x.val v.val) ∧
      (∀ w, (E.symm w).val = fderiv ℂ G₁ y.val w.val) := by
  have h₁ (v : ↥(verticalTangent B s x)) :=
    h.speed h' ((flat_speeds s B x v.val).mp ((hv _).mp v.property))
  have h₂ (v : ↥(verticalTangent D t y)) :=
    h'.speed h ((flat_speeds t D y v.val).mp ((hv' _).mp v.property))
  let a := ((fderiv ℂ F x.val).toLinearMap.comp (verticalTangent B s x).subtype).codRestrict
    (verticalTangent D t y) (fun v => (hv' _).mpr ((flat_speeds t D y _).mpr (h₁ v).1))
  let b := ((fderiv ℂ G₁ y.val).toLinearMap.comp (verticalTangent D t y).subtype).codRestrict
    (verticalTangent B s x) (fun v => (hv _).mpr ((flat_speeds s B x _).mpr (h₂ v).1))
  have hL : Function.LeftInverse b a := fun v => Subtype.ext (h₁ v).2
  have hR : Function.RightInverse b a := fun w => Subtype.ext (h₂ w).2
  exact ⟨LinearEquiv.ofLinearMap a b (LinearMap.ext hR) (LinearMap.ext hL),
    fun _ => rfl,fun _ => rfl⟩

end

theorem fiber_equiv (N : MarkedNeighborhood A s) (M : MarkedNeighborhood A t)
    (J : FiberSpace L (curveCoordinates A) s ≃ FiberSpace L (curveCoordinates A) t)
    (hj : ∀ (P : Parameter) (q : P.Pts → FiberSpace L (curveCoordinates A) s),
      ChartPlot (Classifying L (curveCoordinates A)) P (fun z => (q z).val.val) →
      ChartPlot (Classifying L (curveCoordinates A)) P (fun z => (J (q z)).val.val))
    (hj' : ∀ (P : Parameter) (q : P.Pts → FiberSpace L (curveCoordinates A) t),
      ChartPlot (Classifying L (curveCoordinates A)) P (fun z => (q z).val.val) →
      ChartPlot (Classifying L (curveCoordinates A)) P (fun z => (J.symm (q z)).val.val))
    (B D : QuotientChart L (curveCoordinates A)) (x : B.D.Pts) (y : D.D.Pts)
    (hx : (B.c x).1 = s) (he : (J ⟨chartPoint B x,hx⟩).val = chartPoint D y)
    (hv : ∀ v, v ∈ HolProduct.velocities B s x ↔ FiberVelocity B s x v)
    (hv' : ∀ v, v ∈ HolProduct.velocities D t y ↔ FiberVelocity D t y v) :
    ∃ (F : Coord B.D.dim → Coord D.D.dim) (G₁ : Coord D.D.dim → Coord B.D.dim)
      (E : ↥(verticalTangent B s x) ≃ₗ[ℂ] ↥(verticalTangent D t y)),
      OverTransition J B D x y F ∧ OverTransition J.symm D B y x G₁ ∧
      (∀ v, (E v).val = fderiv ℂ F x.val v.val) ∧
      (∀ w, (E.symm w).val = fderiv ℂ G₁ y.val w.val) := by
  have hy : (D.c y).1 = t := by
    change (chartPoint D y).val.1 = t
    rw [← he]
    exact (J ⟨chartPoint B x,hx⟩).property
  have h₀ : (J.symm ⟨chartPoint D y,hy⟩).val = chartPoint B x := by
    have he' : (⟨chartPoint D y,hy⟩ : FiberSpace L (curveCoordinates A) t) =
        J ⟨chartPoint B x,hx⟩ := Subtype.ext he.symm
    rw [he',J.symm_apply_apply]
  obtain ⟨F,hF⟩ := fiber_map N J hj B D x y hx he
  obtain ⟨G₁,hG⟩ := fiber_map M J.symm hj' D B y x hy h₀
  obtain ⟨E,hE⟩ := OverTransition.tangent hF hG hv hv'
  exact ⟨F,G₁,E,hF,hG,hE⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.ProductGerm
end
