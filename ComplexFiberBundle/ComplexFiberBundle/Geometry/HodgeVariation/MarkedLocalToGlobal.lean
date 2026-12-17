import ComplexFiberBundle.Geometry.HodgeVariation.GlueMarkedComparisons

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking

open MarkedGluing

/-- The local-to-global part of marked curve classification in
Li–Sheng, proof of Theorem 6.32. For a fixed base map, local marked
comparisons suffice and need no prescribed agreement on overlaps.
Construction of the local classifying maps is separate. -/
theorem markingAndGluing
    {V W L : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup L] [NormedSpace ℂ L]
    {B S T Y Z : Type*} [TopologicalSpace B] [ChartedSpace V B]
    [TopologicalSpace S] [ChartedSpace Plane S]
    [TopologicalSpace Y] [ChartedSpace W Y] [TopologicalSpace Z] [ChartedSpace L Z]
    [IsManifold 𝓘(ℝ, V) ∞ B] [IsManifold 𝓘(ℝ, Plane) ∞ S] [IsManifold 𝓘(ℝ, W) ∞ Y]
    [T2Space S] [CompactSpace S] [T2Space Y]
    {p : Y → B} {q : Z → T} {φ : B → T}
    [∀ b, ChartedSpace ℂ (Fiber p b)] [∀ t, ChartedSpace ℂ (Fiber q t)]
    {o : SurfaceOrientation S} {P : Y → Set (W × W)}
    {g : ℕ} (hg : HasGenus S g) (h2 : 2 ≤ g)
    (hx : ∀ b, ComplexAtlas (Fiber p b))
    (hp : ContMDiff 𝓘(ℂ,W) 𝓘(ℂ,V) 1 p)
    (F : SurfaceTrivialization V W p o P) (n : ∀ t, S ≃ₜ Fiber q t) :
    (∀ (A : Opens B)
        (G : SurfaceTrivialization V W (LocalMarking.restriction F A) o (LocalMarking.frames F A))
        (b : A), ∀ᶠ c in 𝓝 b,
      SmoothlyIsotopic o (transitionDiffeo (LocalMarking.restrict F A) G b)
        (transitionDiffeo (LocalMarking.restrict F A) G c) ∧
      isotopyClass o (transitionDiffeo (LocalMarking.restrict F A) G b) =
        isotopyClass o (transitionDiffeo (LocalMarking.restrict F A) G c)) ∧
    ((∀ b : B, ∃ D ∈ 𝓝 b, Nonempty (Piece V W L o (LocalMarking.marking F) n φ D)) →
      ∃! e : Y ≃ₜ Pullback q φ,
        IsMarkedPullback V W L o (LocalMarking.marking F) n φ e) := by
  let _ : ConnectedSpace S := hg.1
  exact ⟨fun A G b => LocalMarking.localMarking F A G b,glue hg h2 hx hp⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
end
