import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonCharacter
import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonNormalize
import ComplexFiberBundle.Geometry.HodgeVariation.IncludeTypeChart
import ComplexFiberBundle.Geometry.HodgeVariation.PlaqueRetraction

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

variable {s : S} (N : MarkedNeighborhood A s)
    {E Z ι κ η Δ B : Type*} [TopologicalSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {V : Δ → B → Type*} [∀ a b, TopologicalSpace (V a b)]
    (J : ∀ a b, Atlas (V a b) E (CurveFiber f s) G ι)
    (c : B → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ)
    (K : Charts G Z η) (k : η)
    (φ : ↥N.domain → B)
    (α : ∀ u : ↥N.domain, CurveFiber f s ≃ₜ CurveFiber f u.val)




variable (T : ComplexBase B) {Y : Δ → Type*}
    (χ : ∀ δ b, Marked.GoodFiber (ℂ × Z) (J δ b) (c b) K k ≃ Y δ)

/-- For each fixed smooth bundle, the universal marked space has
a smooth horizontal foliation whose plaques have constant character.
No topology on the sets of characters is involved. -/
def BranchFoliations : Prop :=
  ∀ (δ : Δ) (z : Marked.SmoothPart (ℂ × Z) (J δ) c K k),
    ∃ (C : GeometricChart (Marked.smoothPlots (ℂ × Z) (J δ) c K k T))
      (x : C.D.Pts), C.c x = z ∧
        Nonempty (Isomonodromy.Plaque T (fun a => a.1) (fun a => χ δ a.1 a.2) C x)

/-- Smoothness on each fixed curve, measured only on the fiber
slice of the corresponding branch. The character is measured in
the de Rham fiber of the central marked curve. -/
def VerticalReadout
    (h : ∀ b, Marked.AtBase J c K k b ≃ FiberSpace L (curveCoordinates A) s) : Prop :=
  ∀ (δ : Δ) (C : GeometricChart (Marked.smoothPlots (ℂ × Z) (J δ) c K k T))
    (x : C.D.Pts), ∃ (R : QuotientChart L (curveCoordinates A)) (y : R.D.Pts),
      chartPoint R y = (character J c K k h ⟨δ,C.c x⟩).val ∧
      Isomonodromy.FiberTrace (fun a => a.1) C x
        (fun a => (character J c K k h ⟨δ,a⟩).val) R.D (chartPoint R) y

omit [TopologicalSpace S] [IsTopologicalGroup G] in
private theorem stable_branch (a : Δ) :
    ParamStable (Marked.smoothPlots (ℂ × Z) (J a) c K k T) := by
  intro P Q b i hb hi
  exact Descent.stable (families (ℂ × Z) (J a) c K k T) P Q
    (fun t => inclusion (ℂ × Z) (J a) c K k (b t)) i hb hi

omit [TopologicalSpace S] [IsTopologicalGroup G] in
private theorem local_branch (a : Δ) :
    Descent.Local (Marked.smoothPlots (ℂ × Z) (J a) c K k T) := by
  intro P b hb
  exact Saturated.locality (families (ℂ × Z) (J a) c K k T) P
    (fun t => inclusion (ℂ × Z) (J a) c K k (b t)) hb

/-- The normalized character is smooth jointly in the marked
complex structure and the Higgs bundle. The proof stays on a
single branch for the transverse projection and only then takes
its open inclusion in the disjoint union. -/
theorem foliated_product_readout
    (b₀ : B) (h : Marked.AtBase J c K k b₀ ≃ FiberSpace L (curveCoordinates A) s)
    (hp : BranchFoliations J c K k T χ)
    (hv : VerticalReadout J c K k T (normalizedCharacter J c K k b₀ h χ)) :
    ProductReadout J c K k (normalizedCharacter J c K k b₀ h χ) T ∞ := by
  rintro ⟨δ,z⟩
  obtain ⟨C,x,rfl,⟨p⟩⟩ := hp δ z
  obtain ⟨R,y,hy,hf⟩ := hv δ C x
  let U := GeometricChart.includeType (stable_branch J c K k T)
    (local_branch J c K k T δ) C
  refine ⟨U,x,R,y,rfl,hy,?_⟩
  exact p.extend (fun a b hab =>
    congrArg Subtype.val ((normalized_level J c K k b₀ h χ a b).mpr hab)) hf
end Universal

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
