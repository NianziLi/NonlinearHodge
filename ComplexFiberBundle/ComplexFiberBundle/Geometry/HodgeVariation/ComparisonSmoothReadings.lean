import ComplexFiberBundle.Geometry.HodgeVariation.NormalizedGaussManin
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D} {U : Set S} {s : S}
    {H : D ≃ Part L A U} {T : HolProduct L A s}
    {C : GeometricChart plots} {a : C.D.Pts}
    {B : QuotientChart L (curveCoordinates A)} {b : B.D.Pts}
    {r : S}

/-- The same representatives in the two original quotient charts work
throughout a neighborhood, including for differentiation of every order. -/
theorem SmoothInCharts.nearby (hs : SmoothInCharts H plots)
    (hc : chartPoint B b = (H (C.c a)).val) :
    ∃ (F : Coord C.D.dim → Coord B.D.dim) (G : Coord B.D.dim → Coord C.D.dim),
      F a.val = b.val ∧ G b.val = a.val ∧
      (∀ᶠ z in 𝓝 a.val, ∃ (u : C.D.Pts) (w : B.D.Pts),
        u.val = z ∧ w.val = F z ∧ (H (C.c u)).val = chartPoint B w ∧
        ContDiffAt ℝ ∞ F z ∧ ContDiffAt ℝ ∞ (fderiv ℝ F) z ∧
        Function.Bijective (fderiv ℝ F z)) ∧
      ∀ᶠ z in 𝓝 b.val, ∃ (w : B.D.Pts) (u : C.D.Pts),
        w.val = z ∧ u.val = G z ∧ (H (C.c u)).val = chartPoint B w ∧
        ContDiffAt ℝ ∞ G z ∧ ContDiffAt ℝ ∞ (fderiv ℝ G) z := by
  obtain ⟨F,G,hF,hG,_,_,_,eF,eG⟩ := hs C a B b hc
  refine ⟨F,G,hF,hG,?_,?_⟩
  · filter_upwards [eventually_eventually_nhds.mpr eF] with z ez
    obtain ⟨u,w,eu,ew,h⟩ := ez.self_of_nhds
    subst z
    obtain ⟨F',_,_,_,d,_,hbij,eF',_⟩ := hs C u B w h.symm
    have eq : F =ᶠ[𝓝 u.val] F' := by
      filter_upwards [ez,eF'] with y hy hy'
      obtain ⟨i,j,ei,ej,he⟩ := hy
      obtain ⟨i',j',ei',ej',he'⟩ := hy'
      have hii : i' = i := Subtype.ext (ei'.trans ei.symm)
      subst i'
      have hjj := (chartPoint_open B).injective (he.symm.trans he')
      exact ej.symm.trans ((congrArg Subtype.val hjj).trans ej')
    have df := d.congr_of_eventuallyEq eq
    exact ⟨u,w,rfl,ew,h,df,df.fderiv_right (by simp),by rw [eq.fderiv_eq]; exact hbij⟩
  · filter_upwards [eventually_eventually_nhds.mpr eG] with z ez
    obtain ⟨w,u,ew,eu,h⟩ := ez.self_of_nhds
    subst z
    obtain ⟨_,G',_,_,_,d,_,_,eG'⟩ := hs C u B w h.symm
    have eq : G =ᶠ[𝓝 w.val] G' := by
      filter_upwards [ez,eG'] with y hy hy'
      obtain ⟨j,i,ej,ei,he⟩ := hy
      obtain ⟨j',i',ej',ei',he'⟩ := hy'
      have hjj : j' = j := Subtype.ext (ej'.trans ej.symm)
      subst j'
      have hii : i = i' := C.inj (H.injective (Subtype.ext (he.trans he'.symm)))
      exact ei.symm.trans ((congrArg Subtype.val hii).trans ei')
    have dg := d.congr_of_eventuallyEq eq
    exact ⟨w,u,rfl,eu,h,dg,dg.fderiv_right (by simp)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
