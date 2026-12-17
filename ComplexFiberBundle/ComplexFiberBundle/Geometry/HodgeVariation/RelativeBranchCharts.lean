import ComplexFiberBundle.Geometry.HodgeVariation.BranchChartSections
import ComplexFiberBundle.Geometry.HodgeVariation.OriginalFiberRestriction
import ComplexFiberBundle.Geometry.HodgeVariation.RelativeHodgeHomeomorphism

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes SmoothModel Isom

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w l
variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G] {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e} {s : S}

namespace RadialCoordinates
variable {R : RadialCoordinates A genus L s}
    {κ : Type w} {c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ}
    (hc : R.Compatible c) (ss : SemisimpleGroup G)

include hc in
theorem Compatible.local_sections (h : HolomorphicSections A (R.actualPlots ss) (R.projection ss)) :
    ChartSections (R.plots ss c) (fun z => z.2.1) R.M := by
  let p : R.dolbeault ss c → S := fun z => z.2.1.val
  have ht : HolomorphicSections A (R.plots ss c) p :=
    ChangePlots.sections (hc.toMarked ss) (hc.test ss) p h
  intro z
  obtain ⟨W,hW,hz,σ,he,hp,hq⟩ := ht z
  let Q : Set ↥R.N.domain := Subtype.val ⁻¹' W
  let b : Q → W := fun t => ⟨t.val.val,t.property⟩
  refine ⟨Q,hW.preimage continuous_subtype_val,hz,σ ∘ b,he,?_,?_⟩
  · exact fun t => Subtype.ext (hp (b t))
  · intro T a ha
    apply hq T (b ∘ a)
    have hu := (R.base_iff T (fun t => (a t).val)).mp ha
    rw [Common.plots_eq] at hu
    exact hu


include hc in
/-- Recode the original atlas and local sections on the moving family.
Both restrict to each smooth bundle type before the fixed-fiber
identification is used. -/
theorem Compatible.branch_cover
    (h : HolomorphicSections A (R.actualPlots ss) (R.projection ss))
    (ha : ∀ z, ∃ C : GeometricChart (R.actualPlots ss), z ∈ range C.c)
    (δ : bundleLabels A genus L s ss) :
    let _ := R.top
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    let α := fun y => (R.α y).symm
    let P := toModel (SmoothModel.rep δ).pr
    let a := Representatives.relative hg c R.φ α P R.M
    (∀ z, ∃ C : GeometricChart a, z ∈ range C.c) ∧ ChartSections a Sigma.fst R.M := by
  let _ := R.top
  intro _ hg α P a
  let t := fun δ : bundleLabels A genus L s ss =>
    Representatives.relative hg c R.φ α (toModel (SmoothModel.rep δ).pr) R.M
  have h₁ (k) : ParamStable (t k) := by
    intro T Q v f hv hf
    exact Descent.stable _ _ _ _ _ hv hf
  have h₂ (k) : Descent.Local (t k) := by
    intro T v hv
    exact Saturated.locality _ _ _ hv
  have hcov := ChangePlots.cover (hc.toMarked ss) (hc.test ss) ha
  have hsec := hc.local_sections ss h
  exact ⟨component_atlas (r := t) h₁ h₂ hcov δ,
    component_sections (r := t) (p := fun z => z.2.1) h₁ h₂ hsec δ⟩

include hc in
/-- Pass to the branch using only the original atlas, its sections
and the analytic identification on each fixed fiber. -/
theorem Compatible.branch_charts
    (h : HolomorphicSections A (R.actualPlots ss) (R.projection ss))
    (ha : ∀ z, ∃ C : GeometricChart (R.actualPlots ss), z ∈ range C.c)
    (hf : R.FixedFibers ss) (δ : bundleLabels A genus L s ss) :
    let _ := R.top
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    let α := fun y => (R.α y).symm
    let P := toModel (SmoothModel.rep δ).pr
    Representatives.RelativeCharts hg c R.φ α P R.M := by
  let _ := R.top
  obtain ⟨h₁,h₂⟩ := hc.branch_cover ss h ha δ
  exact ⟨h₁,h₂,hc.relative_fiber ss hf δ⟩

end RadialCoordinates

namespace Relative
variable (ss : SemisimpleGroup G) (R : ∀ s, RadialCoordinates A genus L s)
    {κ : S → Type w} (c : ∀ s, (R s).Base → κ s → OpenPartialHomeomorph (CurveFiber f s) ℂ)
    (legal : ∀ s, (R s).Compatible (c s))
    {Y : ∀ s, bundleLabels A genus L s ss → Type l}
    (χ : ∀ s (δ : bundleLabels A genus L s ss) b,
      Marked.GoodFiber (ℂ × Coord (LieCharts.ofComplex e L).dim) (rep δ).A (c s b)
        (hodgeGroup L) 1 ≃ Y s δ)
    (K : Subgroup G) (σ : Cartan L K)

include legal in
theorem branch_charts (bg : Background ss R c χ K σ) (s : S)
    (hf : (R s).FixedFibers ss) (δ : bundleLabels A genus L s ss) :
    let _ := (R s).top
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    let α := fun y => ((R s).α y).symm
    let P := toModel (SmoothModel.rep δ).pr
    Representatives.RelativeCharts hg (c s) (R s).φ α P (R s).M := by
  let _ := (R s).top
  obtain ⟨_,_,h,_,ha⟩ := bg s
  exact (legal s).branch_charts ss h ha hf δ

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
