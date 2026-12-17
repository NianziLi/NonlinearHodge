import ComplexFiberBundle.Geometry.HodgeVariation.GeometricMatchingDimensions

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
universe u v w
variable {X : Type u} [TopologicalSpace X] {Y : Type v}
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {forget : X → Y} {r : Plots Y} {x y : X}

namespace ChartFamily
variable {X' Y' : Type*} [TopologicalSpace X'] {forget' : X' → Y'}
    {s : Plots Y'} (A : ChartFamily forget r) (B : ChartFamily forget' s)


def restrict {n : ℕ} (f : X → X') (h : ∀ x ∈ A.layer n, f x ∈ B.layer n) :
    ↥(A.layer n) → ↥(B.layer n) := fun x => ⟨_,h x.val x.property⟩

variable {A B} {n : ℕ}

theorem Analytic.restrict_smooth {f : X → X'} (hf : A.Analytic B f)
    (hc : Continuous f) (h : ∀ x ∈ A.layer n, f x ∈ B.layer n) :
    letI := (A.realization n).charts
    letI := (B.realization n).charts
    ContMDiff 𝓘(ℝ,Coord n) 𝓘(ℝ,Coord n) ω (A.restrict B f h) := by
  let _ := (A.realization n).charts
  let _ := (B.realization n).charts
  let F := A.restrict B f h
  intro x
  let c := A.selected x
  let d := B.selected (F x)
  have e : f (A.lift c.chart c.center) = B.lift d.chart d.center := by
    have h₁ : A.lift c.chart c.center = x.val := congrArg Subtype.val c.value
    have h₂ : B.lift d.chart d.center = f x.val := congrArg Subtype.val d.value
    exact (congrArg f h₁).trans h₂.symm
  obtain ⟨g,eg,dg,hg⟩ := hf _ _ _ _ e
  have cx : c.model.symm (c.coord x) = c.center.val := by
    rw [c.at_center,c.model.symm_apply_apply]
  have tc : Tendsto c.model.symm (𝓝 (c.coord x)) (𝓝 c.center.val) := by
    rw [← cx]
    exact c.model.symm.continuous.continuousAt
  let G := d.model ∘ g ∘ c.model.symm
  have hG : ContDiffAt ℝ ω G (c.coord x) := by
    have dg' : ContDiffAt ℝ ω g (c.model.symm (c.coord x)) := by rw [cx]; exact dg
    exact (d.model.contDiff.restrict_scalars ℝ).contDiffAt.comp _ (dg'.comp _
      (c.model.symm.contDiff.restrict_scalars ℝ).contDiffAt)
  have ht : d.coord ∘ F ∘ c.coord.symm =ᶠ[𝓝 (c.coord x)] G := by
    filter_upwards [tc.eventually hg] with z hz
    obtain ⟨p,q,hp,hq,e⟩ := hz
    have cp : c.model p.val = z := c.model.eq_symm_apply.mp hp
    have hF : F (c.realize p) = d.realize q := Subtype.ext e
    change d.coord (F (c.coord.symm z)) = d.model (g (c.model.symm z))
    rw [← hq,← cp,c.inv_apply,hF,d.coord_apply]
  apply contMDiffAt_iff.mpr
  constructor
  · exact (hc.comp continuous_subtype_val).subtype_mk _ |>.continuousAt
  · have h1 := (hG.congr_of_eventuallyEq ht).contDiffWithinAt (s := Set.univ)
    simpa only [writtenInExtChartAt,mfld_simps] using! h1

end ChartFamily
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end