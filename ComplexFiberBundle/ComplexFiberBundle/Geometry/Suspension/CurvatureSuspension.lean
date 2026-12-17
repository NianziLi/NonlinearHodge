import ComplexFiberBundle.Geometry.FlatBundles.CompleteRiemannHilbert
import ComplexFiberBundle.Geometry.AdaptedFrames.AdaptedBaseCurvature
import ComplexFiberBundle.Geometry.WeilCriterion.WeilFlatCriterion
import ComplexFiberBundle.Geometry.HolomorphicConnections.BundleConnectionInAtlas

/-! # Corollary 3.22: from zero mixed curvature to a holonomy suspension -/

noncomputable section

open TopologicalSpace CategoryTheory
open scoped Manifold

namespace NonlinearHodge.PaperGeometry
open CoverDolbeault AdaptedFrames FlatCharts

universe u
variable {X B Y Z : ComplexManifold.{u}} {f : X.carrier → B.carrier}
  {ι κ : Type u} {O : OpenCover X.carrier ι} {V : Type u}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℂ V]
  {k : Atlas (E := X.model) (B := B.model) f O V}
  (C : Calculus k) (h : C.ImageAnalysis) (nabla : C.PureConnection)
  (L : BaseObstruction.SaturatedSplittings (AdaptedFrames.Calculus.underlyingFibrationMap (k := k)) k.holomorphicSequence κ)
  (zero : C.directImageCurvatureClass L h nabla = 0)

/-- The zero curvature class produces an actual global holomorphic
splitting. -/
def liftOfCurvatureVanishing : k.HolomorphicLift :=
  let r := (C.directImageCurvatureClass_zero_iff L h nabla).mp zero
  ⟨r.choose,r.choose_spec⟩

variable (Frobenius : ∀ x, FirstIntegral (liftOfCurvatureVanishing C h nabla L zero).val Z x)
  (d : ∀ _ : B.carrier, Bundle.Trivialization Y.carrier f)
  (covers : ∀ b, b ∈ (d b).baseSet)
  (forward : ∀ b x, x ∈ (d b).source → MDifferentiableAt 𝓘(ℂ,X.model)
    (𝓘(ℂ,B.model).prod 𝓘(ℂ,Y.model)) (d b) x)
  (inverse : ∀ b q, q ∈ (d b).target → MDifferentiableAt
    (𝓘(ℂ,B.model).prod 𝓘(ℂ,Y.model)) 𝓘(ℂ,X.model) (d b).toOpenPartialHomeomorph.symm q)

open Suspension
variable {E Γ : Type u} [TopologicalSpace E] [Group Γ] [MulAction Γ E]
  [ContinuousConstSMul Γ E] {p : E → B.carrier} (cover : IsCoveringMap p)
  (invariant : ∀ a : Γ, ∀ e : E, p (a • e) = p e)
  (frame : (s : B.carrier) → CoverFiber p s)
  (free : ∀ s (a : Γ), a • (frame s).val = (frame s).val → a = 1)
  (transitive : ∀ s (e : CoverFiber p s), ∃ a : Γ, a • (frame s).val = e.val)
  [Nonempty B.carrier] [SimplyConnectedSpace E] [TopologicalSpace Γ] [DiscreteTopology Γ]
  [LocallyPathConnectedSpace B.carrier] [Nonempty Y.carrier] [CompactSpace Y.carrier]
  [CompactlyGeneratedSpace B.carrier] (D : DeckAtlas p invariant)

/-- Reconstruction on the original total space from the vanishing class.
The local first integrals come from holomorphic Frobenius. In the curve
case, the holomorphic splitting is automatically flat. -/
def curvatureZeroSuspension :=
  properSuspensionIso _ k.holomorphic Frobenius d covers forward inverse
    cover invariant frame free transitive D
    (compactFiber_isProperMap (continuous_iff_continuousAt.mpr
      (fun x => (k.holomorphic x).continuousAt)) d covers)

section Curve

variable {M S W α β : Type} [NormedAddCommGroup M] [NormedSpace ℂ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
  [FiniteDimensional ℂ W] [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace α] [ChartedSpace M α] {g : α → S} {U : OpenCover α β}
  {a : Atlas (E := M) (B := ℂ) g U W}
  (c : Calculus a) (m : c.ImageAnalysis) (s : c.PureConnection)
  {J : Type} (l : BaseObstruction.SaturatedSplittings (AdaptedFrames.Calculus.underlyingFibrationMap (k := a)) a.holomorphicSequence J)

/-- The direct-image curvature class vanishes exactly when the given
holomorphic tangent sequence over a curve has a flat holomorphic splitting.
Flatness is the bracket identity in the adapted charts. -/
theorem curve_curvatureZero_iff_flat :
    c.directImageCurvatureClass l m s = 0 ↔ ∃ σ : a.HolomorphicLift, Weil.FlatInCharts σ :=
  (c.directImageCurvatureClass_zero_iff l m s).trans
    (Weil.exists_flat_iff_globalSplitting c.inverseHol).symm

theorem curve_curvatureZero_flat (hz : c.directImageCurvatureClass l m s = 0) :
    ∃ σ : a.HolomorphicLift, Weil.FlatInCharts σ :=
  (curve_curvatureZero_iff_flat c m s l).mp hz

/-- For a holomorphic fiber bundle, the local splittings used in the
base curvature class are supplied by the actual trivializations. -/
theorem curve_bundle_curvatureZero_iff_flat
    {Y₀ : Type} [TopologicalSpace Y₀] [ChartedSpace W Y₀] [IsManifold 𝓘(ℂ,W) 1 Y₀]
    [IsManifold 𝓘(ℂ,ℂ) 1 S] {J₀ : Type}
    (t : J₀ → Bundle.Trivialization Y₀ g) (covers : ∀ b, ∃ j, b ∈ (t j).baseSet)
    (hol : ∀ j, (t j).toOpenPartialHomeomorph.MDifferentiable 𝓘(ℂ,M)
      (𝓘(ℂ,ℂ).prod 𝓘(ℂ,W))) :
    c.directImageCurvatureClass
      (a.saturatedSplittings_of_trivializations c.inverseHol t covers hol) m s = 0 ↔
        ∃ σ : a.HolomorphicLift, Weil.FlatInCharts σ :=
  curve_curvatureZero_iff_flat c m s
    (a.saturatedSplittings_of_trivializations c.inverseHol t covers hol)

end Curve
end NonlinearHodge.PaperGeometry
