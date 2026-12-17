import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonUniversal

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

variable {s : S}
    {E Z ι κ η Δ B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {V : Δ → B → Type*} [∀ a b, TopologicalSpace (V a b)]
    (J : ∀ a b, Atlas (V a b) E (CurveFiber f s) G ι)
    (c : B → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ)
    (K : Charts G Z η) (k : η)
    (b₀ : B) (h : Marked.AtBase J c K k b₀ ≃ FiberSpace L (curveCoordinates A) s)
    {Y : Δ → Type*}
    (χ : ∀ δ b, Marked.GoodFiber (ℂ × Z) (J δ b) (c b) K k ≃ Y δ)

/-- Use the fixed-bundle character spaces separately. The only map
with values in the central de Rham fiber is the fixed comparison h. -/
def normalizedCharacter (b : B) :
    Marked.AtBase J c K k b ≃ FiberSpace L (curveCoordinates A) s :=
  (Equiv.sigmaCongrRight (fun δ => (χ δ b).trans (χ δ b₀).symm)).trans h

theorem normalized_center : normalizedCharacter J c K k b₀ h χ b₀ = h := by
  apply Equiv.ext
  rintro ⟨δ,x⟩
  change h ⟨δ,(χ δ b₀).symm (χ δ b₀ x)⟩ = h ⟨δ,x⟩
  rw [Equiv.symm_apply_apply]

theorem normalized_value {δ : Δ} (x : Marked.SmoothPart (ℂ × Z) (J δ) c K k) :
    character J c K k (normalizedCharacter J c K k b₀ h χ) ⟨δ,x⟩ =
      h ⟨δ,(χ δ b₀).symm (χ δ x.1 x.2)⟩ := rfl

theorem normalized_level {δ : Δ} (x y : Marked.SmoothPart (ℂ × Z) (J δ) c K k) :
    character J c K k (normalizedCharacter J c K k b₀ h χ) ⟨δ,x⟩ =
      character J c K k (normalizedCharacter J c K k b₀ h χ) ⟨δ,y⟩ ↔
    χ δ x.1 x.2 = χ δ y.1 y.2 := by
  rw [normalized_value,normalized_value]
  constructor
  · intro hxy
    exact (χ δ b₀).symm.injective (eq_of_heq (Sigma.mk.inj (h.injective hxy)).2)
  · intro hxy
    rw [hxy]

theorem normalized_separates {δ ε : Δ}
    (x : Marked.SmoothPart (ℂ × Z) (J δ) c K k)
    (y : Marked.SmoothPart (ℂ × Z) (J ε) c K k)
    (he : character J c K k (normalizedCharacter J c K k b₀ h χ) ⟨δ,x⟩ =
      character J c K k (normalizedCharacter J c K k b₀ h χ) ⟨ε,y⟩) :
    δ = ε := by
  rw [normalized_value,normalized_value] at he
  exact (Sigma.mk.inj (h.injective he)).1

end Universal

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
