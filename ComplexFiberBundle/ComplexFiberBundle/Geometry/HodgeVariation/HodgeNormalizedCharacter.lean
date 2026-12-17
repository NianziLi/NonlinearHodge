import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonTypes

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


open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

namespace Universal


open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
open SmoothModel

universe u

variable {s : S} (N : MarkedNeighborhood A s)
    {E Z ι κ ζ η B : Type*} [TopologicalSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    (D : Charts (CurveFiber f s) (Fin 2 → ℝ) ζ)
    (K : Charts G Z η) (k : η) (hg : ComplexSemisimple K k)
    (c : B → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ) (T : ComplexBase B)
    (φ : ↥N.domain → B)
    (α : ∀ t : ↥N.domain, CurveFiber f s ≃ₜ CurveFiber f t.val)

abbrev labelAtlas (δ : Labels.{u} E ι D hg) (_ : B) := (rep δ).A

variable (b₀ : B)
    (h : Marked.AtBase (labelAtlas D K k hg (E := E) (ι := ι)) c K k b₀ ≃
      FiberSpace L (curveCoordinates A) s)
    {Y : Labels.{u} E ι D hg → Type*}
    (χ : ∀ δ : Labels.{u} E ι D hg, ∀ b, Marked.GoodFiber (ℂ × Z) (rep δ).A (c b) K k ≃ Y δ)

/-- Normalize the separate marked character products at one fixed
fiber. Index by actual smooth principal bundles in the atlas convention
of `PrincipalComponents`. On each pulled-back curve this is still a complete list with
no repeated smooth type. -/
theorem all_characters [T2Space (CurveFiber f s)] [CompactSpace (CurveFiber f s)]
    (hc : SurfaceCharts D c) :
    let J := labelAtlas (E := E) (ι := ι) (B := B) D K k hg
    let H := normalizedCharacter J c K k b₀ h χ
    let R := fun δ : Labels.{u} E ι D hg => (rep δ).A
    (∀ P : SmoothModel.{u} E ι D K, ∃! δ, SmoothIsom P.A (R δ)) ∧
    (∀ t : ↥N.domain, ∀ P : SmoothModel.{u} E ι (markedSurface (α t).symm D) K,
      ∃! δ, SmoothIsom P.A (familyAtlas N J φ α δ t)) ∧
    inducedPlots (Saturated (across (ℂ × Z) R c K k T))
      (regularInclusion (ℂ × Z) R c K k) = Marked.totalPlots J c K k T ∧
    H b₀ = h ∧
    (∀ δ, ∀ x y : Marked.SmoothPart (ℂ × Z) (J δ) c K k,
      character J c K k H ⟨δ,x⟩ = character J c K k H ⟨δ,y⟩ ↔
        χ δ x.1 x.2 = χ δ y.1 y.2) ∧
    ∀ z : Family N J c K k φ α,
      let y := toJoint N J c K k φ α z
      (flatProduct N L).τ (localMap N J c K k φ α H z) =
        (z.2.1,h ⟨y.1,(χ y.1 b₀).symm (χ y.1 y.2.1 y.2.2)⟩) := by
  intro J H R
  have hR := principalComponents.{u} (ℂ × Z) c K k T E ι hg hc
  refine ⟨hR.1,fun t P => transported_exhaustive hg (α t).symm P,hR.2.2.2,
    normalized_center J c K k b₀ h χ,fun _ => normalized_level J c K k b₀ h χ,?_⟩
  exact fun z => in_marking N J c K k φ α H z

end Universal

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
