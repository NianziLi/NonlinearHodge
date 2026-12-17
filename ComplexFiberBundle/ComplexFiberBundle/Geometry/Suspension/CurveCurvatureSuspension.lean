import ComplexFiberBundle.Geometry.Suspension.CurvatureSuspension
import ComplexFiberBundle.Geometry.ParallelTransport.CurveFirstIntegral

/-! # Curvature-zero reconstruction on a curve without a first-integral input -/

noncomputable section

open scoped Manifold

namespace NonlinearHodge.PaperGeometry

open CoverDolbeault AdaptedFrames FlatCharts Suspension

variable {X Y : ComplexManifold} {S V ι κ : Type}
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) ⊤ S]
  [T2Space S] [SecondCountableTopology S]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℂ V] [SecondCountableTopology V]
  {f : X.carrier → S} {O : OpenCover X.carrier ι}
  {k : Atlas (E := X.model) (B := ℂ) f O V}
  (C : Calculus k) (h : C.ImageAnalysis) (nabla : C.PureConnection)
  (L : BaseObstruction.SaturatedSplittings (AdaptedFrames.Calculus.underlyingFibrationMap (k := k))
    k.holomorphicSequence κ)
  (zero : C.directImageCurvatureClass L h nabla = 0)
  (d : ∀ _ : S, Bundle.Trivialization Y.carrier f)
  (covers : ∀ b, b ∈ (d b).baseSet)
  (forward : ∀ b x, x ∈ (d b).source → MDifferentiableAt 𝓘(ℂ,X.model)
    (𝓘(ℂ,ℂ).prod 𝓘(ℂ,Y.model)) (d b) x)
  (inverse : ∀ b q, q ∈ (d b).target → MDifferentiableAt
    (𝓘(ℂ,ℂ).prod 𝓘(ℂ,Y.model)) 𝓘(ℂ,X.model) (d b).toOpenPartialHomeomorph.symm q)
  {E Γ : Type} [TopologicalSpace E] [Group Γ] [MulAction Γ E]
  [ContinuousConstSMul Γ E] {p : E → S} (cover : IsCoveringMap p)
  (invariant : ∀ a : Γ, ∀ e : E, p (a • e) = p e)
  (frame : (s : S) → CoverFiber p s)
  (free : ∀ s (a : Γ), a • (frame s).val = (frame s).val → a = 1)
  (transitive : ∀ s (e : CoverFiber p s), ∃ a : Γ, a • (frame s).val = e.val)
  [Nonempty S] [SimplyConnectedSpace E] [TopologicalSpace Γ] [DiscreteTopology Γ]
  [LocallyPathConnectedSpace S] [Nonempty Y.carrier] [CompactSpace Y.carrier]
  [CompactlyGeneratedSpace S] (D : DeckAtlas p invariant)

private def curvatureZeroFirstIntegrals (x : X.carrier) :
    FirstIntegral (X := X) (B := scalarComplexManifold S) (f := f)
      (liftOfCurvatureVanishing (X := X) (B := scalarComplexManifold S) C h nabla L zero).val (PeriodCoordinates.vectorComplexManifold V) x := by
  apply Classical.choice
  refine curve_firstIntegral k (liftOfCurvatureVanishing (X := X) (B := scalarComplexManifold S) C h nabla L zero) (fun i z => ?_) x
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact C.inverseHol i z

/-- Corollary 3.22 with the local first integrals constructed from the
holomorphic splitting supplied by curvature vanishing. -/
def curveCurvatureZeroSuspension :=
  letI : Nonempty (scalarComplexManifold S).carrier := inferInstanceAs (Nonempty S)
  letI : LocallyPathConnectedSpace (scalarComplexManifold S).carrier := inferInstanceAs (LocallyPathConnectedSpace S)
  letI : CompactlyGeneratedSpace (scalarComplexManifold S).carrier :=
    inferInstanceAs (CompactlyGeneratedSpace S)
  curvatureZeroSuspension (B := scalarComplexManifold S)
    C h nabla L zero (curvatureZeroFirstIntegrals C h nabla L zero) d covers forward inverse
    cover invariant frame free transitive D

end NonlinearHodge.PaperGeometry
