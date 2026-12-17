import ComplexFiberBundle.Geometry.HodgeVariation.RelativeHodgeHomeomorphism
import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonAllProducts


noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes
universe u v w l

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    (A : SmoothProjectiveCurves f)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (L : ComplexLieChart e)


open SmoothModel Isom
namespace Relative


/-- For every base center and holomorphic de Rham trivialization,
the product of the Hodge comparison with the projection has
invertible differential on the full smooth Dolbeault locus.
The equality on all points of each original relative quotient
identifies the germ being differentiated. -/
theorem totalHodgeDifferential (ss : SemisimpleGroup G) :
    let R := chosen A genus L
    let c := coordinates A genus L
    let legal := compatible A genus L
    ∀ (H : ∀ s, Center ss R s ≃ FiberSpace L (curveCoordinates A) s)
      {Y : ∀ s, bundleLabels A genus L s ss → Type l}
      (χ : ∀ s (δ : bundleLabels A genus L s ss) b,
        Marked.GoodFiber (ℂ × Coord (LieCharts.ofComplex e L).dim) (rep δ).A (c s b)
          (hodgeGroup L) 1 ≃ Y s δ)
      (K : Subgroup G) (σ : Cartan L K),
    FixedHodge ss R H K σ →
    FixedInjective ss R K σ →
    CharacterValues ss R c χ σ.adjoint K →
    Background ss R c χ K σ →
    ∃ m : Identified ss R,
      (∀ x : Total ss R, ∃ z : Actual ss R x.1, put ss R m x.1 z = x) ∧
      ∀ s, let J := (legal s).originalMap ss (χ s) (H s)
           (∀ z : Actual ss R s, (J z).val =
             (H z.2.1.val (put ss R m s z).2).val) ∧
           ProductDerivative J ((R s).actualPlots ss) ((R s).projection ss) := by
  intro R c legal H Y χ K σ hh hi hv bg
  let m := descent ss R c (changesOf R c legal) H χ K σ hh hv hi
  refine ⟨m,fun x => ⟨x.2.val,put_center ss R m x.1 x.2⟩,?_⟩
  intro s J
  refine ⟨fun z => (hodge_restrict ss R c (changesOf R c legal) H χ K σ hh hv hi m s z).symm,?_⟩
  exact hasProductDerivative J ((R s).actualPlots ss) ((R s).projection ss) genus ss
    (onOriginal_base ss R c (changesOf R c legal) H χ s)
    (smooth_in_original ss R c legal H χ K σ hh hv bg s)
    (bg s).2.2.2.2

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
