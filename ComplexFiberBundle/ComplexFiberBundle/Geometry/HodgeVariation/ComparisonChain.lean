import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonProductTangent
import ComplexFiberBundle.Geometry.HodgeVariation.HodgeLocalDiffeomorphism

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

variable [T2Space G] [ConnectedSpace G]
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    (hsemi : SemisimpleGroup G)
    {U : Set S} (H : D ≃ Part L A U) (T : HolProduct L A s₀)

include genus hsemi in
theorem compose_differential (hs : SmoothInCharts H plots)
    (C : GeometricChart plots) (x : C.D.Pts)
    (R : QuotientChart L (curveCoordinates A)) (y : R.D.Pts)
    (hx : (H (C.c x)).val.val.1 = r) (hr : r ∈ T.U)
    (hy : T.project ⟨(H (C.c x)).val,by rw [hx];exact hr⟩ = chartPoint R y) :
    ∃ (Z : Coord C.D.dim → Coord (A.baseDimension r) × Coord R.D.dim)
      (e : Coord C.D.dim ≃ₗ[ℝ] (Coord (A.baseDimension r) × ↥(velocities R s₀ y))),
      Z x.val = (0,y.val) ∧ DifferentiableAt ℝ Z x.val ∧
      (∀ v, fderiv ℝ Z x.val v = ((e v).1,(e v).2.val)) ∧
      ∀ᶠ z in 𝓝 x.val, ∃ (a : C.D.Pts) (b : R.D.Pts)
        (ha : (H (C.c a)).val.val.1 ∈ T.U),
        a.val = z ∧
        (T.τ ⟨(H (C.c a)).val,ha⟩).2.val = chartPoint R b ∧
        Z z = ((Common.base A).c r (T.τ ⟨(H (C.c a)).val,ha⟩).1.val,b.val) := by
  obtain ⟨B,u,hu⟩ := (H (C.c x)).val.property
  have e₀ : chartPoint B u = (H (C.c x)).val := Subtype.ext hu
  have hb : (B.c u).1 = r := by rw [hu,hx]
  have h₀ : (B.c u).1 ∈ T.U := hb.symm ▸ hr
  have hey : T.project ⟨chartPoint B u,h₀⟩ = chartPoint R y :=
    (congrArg T.project (Subtype.ext e₀)).trans hy
  obtain ⟨Z,e,hZ,dZ,hE,eZ⟩ := product_differential genus hsemi T hr B R u y hb hey
  obtain ⟨F,_,hF,_,dF,_,hi,eF,_⟩ := hs C x B u e₀
  let l := LinearEquiv.ofBijective (fderiv ℝ F x.val).toLinearMap hi
  have ht : Tendsto F (𝓝 x.val) (𝓝 u.val) := hF ▸ dF.continuousAt.tendsto
  have dz : DifferentiableAt ℝ Z (F x.val) := hF.symm ▸ dZ
  have df := dF.differentiableAt (by simp)
  refine ⟨Z ∘ F,l.trans e,by rw [Function.comp_apply,hF,hZ],dz.comp _ df,?_,?_⟩
  · intro v
    rw [fderiv_comp x.val dz df,ContinuousLinearMap.comp_apply,hF,hE]
    rfl
  · filter_upwards [eF,ht.eventually eZ] with z hf hz
    obtain ⟨a,w,ha,hw,ew⟩ := hf
    obtain ⟨w',b,hm,hw',he,eq⟩ := hz
    have eww : w' = w := Subtype.ext (hw'.trans hw.symm)
    subst w'
    have ha' : (H (C.c a)).val.val.1 ∈ T.U := by rw [ew];exact hm
    let Y : Part L A T.U := ⟨(H (C.c a)).val,ha'⟩
    have ey : Y = ⟨chartPoint B w,hm⟩ := Subtype.ext ew
    refine ⟨a,b,ha',ha,(congrArg T.project ey).trans he,?_⟩
    change Z (F z) = ((Common.base A).c r (T.τ Y).1.val,b.val)
    rw [T.base_eq,ey]
    exact eq
end HolProduct

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
