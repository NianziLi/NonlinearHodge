import NonlinearBKNMorphism.Geometry.Subbundles.GaugeCompression
import NonlinearBKNMorphism.Examples.ProjectiveSubbundle

/-!
# The projective degree test in the harmonic case

In the affine description of the projectivized subbundle the ambient
unitary connection is the same one as in the harmonic bundle. Its
regularity and metric compatibility follow from the adapted gauges.
The projective exterior degree vanishes precisely for a flat subbundle.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner Subbundles.Projective537

universe v w z d t

variable {B V : Type} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {k : ℕ}
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × (Affine.Model k)) T] [IsManifold 𝓘(ℂ,B × (Affine.Model k)) 1 T]

namespace ImmersedFamily.Projective
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

open Coupling.Global MeasureTheory MetricTensor

local instance adaptedProjectiveSource : IsManifold 𝓘(ℝ,B × (Affine.Model k)) ∞ T := Graphs.realBaseSmooth (B × (Affine.Model k)) T
local instance adaptedProjectiveBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance adaptedProjectiveBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

open GeometricData

variable {g : FiberwiseKahlerMetric P} {R : RealConnection B V P.f}
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {m : FiberComoment B V P.f}
    (hs : SmoothConjugateField P θbar)
    (ha : FiberAdapted θ θbar m)
    (law : RelativeLaw g m)
    {Ω : Subfibrations.TwoForm (B × V) X}
    (ind : Induces g R (fun x => bilinear (val Ω x)))
    (hΩ : SmoothTwo Ω)

local notation "I₀" => inducedJ P R
local notation "θ₀" => realHiggs P θ
local notation "A₀" => shiftedHorizontal P R θ θbar hs

variable {η : Subfibrations.TwoForm B S}
    {F : ImmersedFamily (inducedJ P R) (B × (Affine.Model k)) T} (H : F.PureLift) {l : ℝ}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)

open Subbundles Subbundles.Projective537 Affine
open scoped LinearAlgebra.Projectivization InnerProductSpace

variable [MeasurableSpace T]
    {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] [MeasurableSpace (ℙ ℂ G)]
    {j : S → G →ₗᵢ[ℂ] E}
    {q : ∀ s, F.Fiber s ≃ᵐ ℙ ℂ G}
    {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (D : Adapted.Gauges B S U W)
    (e : S → OrthonormalBasis (U ⊕ W) ℂ E)
    (d : S → OrthonormalBasis U ℂ G)
    (hj : ∀ s u, j s (d s u) = e s (.inl u))

local notation "n₀" => Module.finrank ℂ B

/-- The only geometric input needed for the affine atlas is the affine
patch data and its covering property. -/
def adaptedAtlas (C : ∀ s, F.Fiber s → AffinePatch (D.projectiveGauge (e s) s) (j s) (q s) Ω)
    (mem : ∀ s y, y ∈ (C s y).c.source) : AffineAtlas (fun s => D.projectiveGauge (e s) s) j q Ω where
  diff s := D.projectiveGauge_differentiable _ s
  unitary s := D.projectiveGauge_unitary _ s
  patch := C
  mem := mem

variable [BorelSpace T] [SecondCountableTopology T] [BorelSpace (ℙ ℂ G)]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [CompactSpace T] [T2Space T]
    (A : AffineAtlas (fun s => D.projectiveGauge (e s) s) j q Ω)

include ha law hj A

/-- Corollary 5.38 in the same convention as the two harmonic subbundle
criteria. The scalar on the right uses the induced Chern form. -/
theorem adapted_degree (hn : 0 < n₀) (hl : 0 < l) :
    F.exteriorDegree (θ₀) (A₀) (verticalModel g) Ω 0 (H.splitForm Ω η l)
        (H.hermitian_of_induces ind hΩ hη hl) =
      -(l ^ (n₀-1)) / ((k : ℝ) + 1) * ((n₀+k-1).choose k : ℝ) * D.degree η hη := by
  rw [A.split_adiabatic hs ha law ind hΩ H hη hn hl]
  have he : (fun s => firstChern (Subbundles.Projective537.induced (D.projectiveGauge (e s) s) (j s)) 0) = D.firstChern :=
    funext fun s => D.firstChern_induced (e s) (d s) (j s) (hj s) s
  rw [he]
  rfl

/-- For a Higgs subbundle of a harmonic bundle, vanishing of the
projectivized exterior degree at any positive scale detects flatness. -/
theorem projective_degree_zero_iff_flat (hh : D.Harmonic) (hg : D.Higgs)
    (hn : 0 < n₀) (hl : 0 < l) :
    F.exteriorDegree (θ₀) (A₀) (verticalModel g) Ω 0 (H.splitForm Ω η l)
        (H.hermitian_of_induces ind hΩ hη hl) = 0 ↔ D.Flat := by
  let : CompactSpace S := isCompact_univ_iff.mp
    ((Set.range_eq_univ.mpr F.surj) ▸ isCompact_range (P.smooth.comp F.smooth).continuous)
  have hk : 0 < (n₀+k-1).choose k := Nat.choose_pos (by omega)
  have hne : -(l ^ (n₀-1)) / ((k : ℝ) + 1) * ((n₀+k-1).choose k : ℝ) ≠ 0 :=
    mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hl.ne')) (by positivity))
      (by positivity)
  rw [adapted_degree hs ha law ind hΩ H hη D e d hj A hn hl, mul_eq_zero,
    or_iff_right hne, D.flat_iff_degree_zero η hη hh hg]

end ImmersedFamily.Projective
end NonlinearBKNMorphism.Subfibrations
