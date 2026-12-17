import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonProductCharts

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}


variable {s₀ r : S}


namespace HolProduct

/-- The actual fiber tangent, viewed as a real subspace of the
coordinates of the ambient differential quotient. -/
abbrev velocities (D : QuotientChart L (curveCoordinates A)) (s₀ : S) (y : D.D.Pts) :=
  (verticalTangent D s₀ y).restrictScalars ℝ

variable [T2Space G] [ConnectedSpace G]
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    (hsemi : SemisimpleGroup G)
    (T : HolProduct L A s₀) (hr : r ∈ T.U)
    (B D : QuotientChart L (curveCoordinates A)) (x : B.D.Pts) (y : D.D.Pts)

include genus hsemi hr in
/-- Compute the real derivative of any holomorphic trivialization.
The point may lie over any base value in its domain. The product chart
on the right uses the ambient de Rham chart restricted to its fiber. -/
theorem product_differential (hx : (B.c x).1 = r)
    (hy : T.project ⟨chartPoint B x,by change (B.c x).1 ∈ T.U;rw [hx];exact hr⟩ =
      chartPoint D y) :
    ∃ (Z : Coord B.D.dim → Coord (A.baseDimension r) × Coord D.D.dim)
      (e : Coord B.D.dim ≃ₗ[ℝ] (Coord (A.baseDimension r) × ↥(velocities D s₀ y))),
      Z x.val = (0,y.val) ∧ DifferentiableAt ℝ Z x.val ∧
      (∀ v, fderiv ℝ Z x.val v = ((e v).1,(e v).2.val)) ∧
      ∀ᶠ z in 𝓝 x.val, ∃ (a : B.D.Pts) (b : D.D.Pts) (ha : (B.c a).1 ∈ T.U),
        a.val = z ∧ T.project ⟨chartPoint B a,ha⟩ = chartPoint D b ∧
          Z z = ((Common.base A).c r (B.c a).1,b.val) := by
  obtain ⟨N⟩ := marking A genus L hsemi s₀
  obtain ⟨F,G,hF,hG,dF,dG,eF,hL,hR⟩ := T.vertical_coordinates N hr B D x y hx hy
  have hy' : (D.c y).1 = s₀ := by
    change (chartPoint D y).val.1 = s₀
    rw [← hy,T.project_base]
  let p := ((fderiv ℂ (projectionIn B r) x.val).restrictScalars ℝ).toLinearMap
  obtain ⟨j,hj⟩ := projection_split genus hsemi B x hx
  have hp : Function.Surjective p := fun v => ⟨j v,hj v⟩
  have hm (v) : p v = 0 ↔ Speed (slice B r) x.val v :=
    (fiberVelocity_iff genus hsemi B x hx v).symm.trans (flat_speeds r B x v)
  have hn (w) : w ∈ velocities D s₀ y ↔ Speed (slice D s₀) y.val w :=
    (fiberVelocity_iff genus hsemi D y hy' w).symm.trans (flat_speeds s₀ D y w)
  have df := dF.differentiableAt (by simp)
  obtain ⟨e,he⟩ := product_velocity p (velocities D s₀ y) hp hm hn df
    (dG.differentiableAt (by simp)) hF hG hL hR
  obtain ⟨h₀,hd,_⟩ := projection_regular B x hx
  have dp := hd.self_of_nhds.hasFDerivAt.restrictScalars ℝ
  have dz := dp.prodMk df.hasFDerivAt
  refine ⟨fun z => (projectionIn B r z,F z),e,Prod.ext h₀ hF,dz.differentiableAt,?_,?_⟩
  · intro v
    rw [dz.fderiv,(he v).1,(he v).2]
    rfl
  · filter_upwards [eF] with z hz
    obtain ⟨a,b,ha,ea,eb,h⟩ := hz
    refine ⟨a,b,ha,ea,h,Prod.ext ?_ eb.symm⟩
    change projectionIn B r z = _
    rw [← ea,projectionIn_apply]
    rfl
end HolProduct

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
