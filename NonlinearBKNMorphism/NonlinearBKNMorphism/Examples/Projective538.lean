import NonlinearBKNMorphism.Geometry.Subfibrations.SplitComoment
import NonlinearBKNMorphism.Examples.Projective537Gram

/-!
# The exact split adiabatic degree for a projective subbundle

Use the differential of the inclusion in a unitary gauge, with
covariant vertical velocities perpendicular to the tautological
line. Orthogonality characterizes the induced lift, so the fiber
average is the normalized negative trace of the induced curvature.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × W) T] [IsManifold 𝓘(ℂ,B × W) 1 T]

namespace ImmersedFamily.Projective
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

open Coupling.Global MeasureTheory MetricTensor

local instance projectiveAdiabaticSource : IsManifold 𝓘(ℝ,B × W) ∞ T := Graphs.realBaseSmooth (B × W) T
local instance projectiveAdiabaticBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance projectiveAdiabaticBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance projectiveAdiabaticFiberRank : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W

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
    {F : ImmersedFamily (inducedJ P R) (B × W) T} (H : F.PureLift) {l : ℝ}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace T] [BorelSpace T] [T2Space T] [CompactSpace T] [SecondCountableTopology T]
    [MeasurableSpace S] [BorelSpace S]
    {U : S → Type d} [∀ s, TopologicalSpace (U s)] [∀ s, ChartedSpace W (U s)]
    [∀ s, IsManifold 𝓘(ℂ,W) 1 (U s)] [∀ s, CompactSpace (U s)]
    [∀ s, SecondCountableTopology (U s)]
    [∀ s, MeasurableSpace (U s)] [∀ s, BorelSpace (U s)]
    (Z : ∀ s, FiberSlice W (U s) (P.f ∘ F.u) s (pullTwo (B × W) F.u Ω))
    (hol : ∀ s y v, D W (B × W) (Z s).incl y (Complex.I • v) =
      Complex.I • D W (B × W) (Z s).incl y v)

local instance projectiveAdiabaticFibers (s : S) : IsManifold 𝓘(ℝ,W) ∞ (U s) := Graphs.realBaseSmooth W (U s)

local notation "a₀" => Module.finrank ℂ (B × W)
local notation "n₀" => Module.finrank ℂ B
local notation "k₀" => Module.finrank ℂ W

open Subbundles Subbundles.Projective537
open scoped LinearAlgebra.Projectivization InnerProductSpace

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] [MeasurableSpace (ℙ ℂ G)] [BorelSpace (ℙ ℂ G)]
    (K : S → Gauge B E) (j : S → G →ₗᵢ[ℂ] E)
    (point : ∀ s, U s ≃ᵐ ℙ ℂ G)

/-- Adapted unitary coordinates of the projectivized subbundle.
The curvature identity is for the full form on arbitrary pairs of
vectors. No horizontal lift in the immersed family is prescribed. -/
structure Coordinates : Prop where
  diff : ∀ s, DifferentiableAt ℝ (K s) 0
  unitary : ∀ s, unitaryAt (K s) 0
  coordinates : ∀ s (y : U s), ∃ t : (B × W) →ₗ[ℝ] B × G,
    (∀ v, (t v).1 = F.π ((Z s).incl y) v) ∧
    (∀ v, ⟪(point s y).rep, (t v).2 +
      induced (K s) (j s) 0 (t v).1 (point s y).rep⟫_ℂ = 0) ∧
    (∀ w : G, ⟪(point s y).rep,w⟫_ℂ = 0 → ∃ v, t v = (0,w)) ∧
    (∀ u v, F.pullForm Ω ((Z s).incl y) u v =
      chernForm ((-1 : ℝ) • coefficient (K s)) (0,j s (point s y).rep)
        (includeRep (j s) (t u)) (includeRep (j s) (t v)))

variable {Z K j point}
    (C : Coordinates Z K j point)
    (frame : S → Affine.Ambient (Module.finrank ℂ W) ≃ₗᵢ[ℂ] G)
    (vol : ∀ s, (Z s).measure.map (point s) =
      Affine.curvatureVolume (frame s) (induced (K s) (j s)) 0)
    (L : F.OrthogonalLift Ω)

include C

omit [FiniteDimensional ℂ W] [IsManifold 𝓘(ℂ, B × W) 1 T] [MeasurableSpace B]
    [BorelSpace B] [MeasurableSpace W] [BorelSpace W] [MeasurableSpace T] [BorelSpace T]
    [T2Space T] [CompactSpace T] [SecondCountableTopology T] [MeasurableSpace S] [BorelSpace S]
    [∀ s, IsManifold 𝓘(ℂ,W) 1 (U s)] [∀ s, CompactSpace (U s)]
    [∀ s, SecondCountableTopology (U s)] [∀ s, BorelSpace (U s)] [BorelSpace (ℙ ℂ G)] in
theorem horizontal (s : S) (y : U s) (a b : B) :
    L.block 0 ((Z s).incl y) a b =
      includedForm (K s) (j s) 0 a b (point s y) := by
  obtain ⟨t,proj,normal,onto,curv⟩ := C.coordinates s y
  let x := (Z s).incl y
  have he (c : B) : t (L.lift x c) = lift (induced (K s) (j s)) 0 (point s y).rep c := by
    have h := inclusion_horizontal_unique (K s) (j s) (C.diff s)
      (point s y).rep_ne_zero (C.unitary s) _ (normal (L.lift x c))
    have hp : (t (L.lift x c)).1 = c := (proj _).trans (L.right x c)
    rw [hp] at h
    apply h
    intro w hw
    obtain ⟨v,hv⟩ := onto w hw
    have hm : F.π x v = 0 := (proj v).symm.trans (congrArg Prod.fst hv)
    have h₁ := (curv (L.lift x c) v).symm.trans (L.orth x c v hm)
    rw [hv] at h₁
    exact h₁
  rw [OrthogonalLift.block_apply,curv,he,he]
  change includedForm _ _ _ _ _ _ - 0 = _
  rw [sub_zero]

include vol

omit [IsManifold 𝓘(ℂ, B × W) 1 T] [MeasurableSpace B] [BorelSpace B] [MeasurableSpace T]
    [BorelSpace T] [T2Space T] [CompactSpace T] [SecondCountableTopology T] [MeasurableSpace S]
    [BorelSpace S] [∀ s, CompactSpace (U s)] in
theorem integral_block (s : S) (a b : B) :
    (∫ y, L.block 0 ((Z s).incl y) a b ∂(Z s).measure) =
      -firstChern (induced (K s) (j s)) 0 a b / ((k₀ : ℝ) + 1) := by
  have hd := induced_differentiable (K s) (j s) (C.diff s)
  have hm := vol s
  rw [Affine.curvatureVolume_eq _ _ hd] at hm
  have hr : Module.finrank ℂ G = k₀ + 1 :=
    (frame s).toLinearEquiv.finrank_eq.symm.trans (Affine.ambient_finrank _)
  simp_rw [horizontal C L s, includedForm_eq (K s) (j s) (C.diff s)]
  rw [← integral_map_equiv,hm, invariant_line (Affine.fsVolume_invariant (frame s)) _ hd,hr,
    Nat.cast_add,Nat.cast_one]

include hη hΩ ind H in
omit [MeasurableSpace T] [BorelSpace T] [T2Space T] [CompactSpace T]
    [SecondCountableTopology T] in
theorem degree_eq_trace (hn : 0 < n₀) (hl : 0 < l) :
    L.transgressedDegree hη Z 0 =
      -(Bochner.degree (wedgeVolume η hη) (unitaryFrame η hη)
        (fun s => firstChern (induced (K s) (j s)) 0)) / ((k₀ : ℝ) + 1) := by
  have hG := H.hermitian_of_induces ind hΩ hη hl
  have he (s : S) (a b : B) :
      L.transgression Z 0 s a b =
        -firstChern (induced (K s) (j s)) 0 a b / ((k₀ : ℝ) + 1) :=
    (L.transgression_eq hη hG hΩ Z 0 s a b).trans (integral_block C frame vol L s a b)
  rw [OrthogonalLift.transgressedDegree,wedgeDegree_eq_degree hη hn,← wedgeVolume_eq_metric]
  simp only [Bochner.degree, Bochner.contraction, he, ← Finset.sum_div,Finset.sum_neg_distrib,
    integral_div, integral_neg]
  ring

include hη hΩ ind H hol ha law in
/-- Corollary 5.38. The scale is arbitrary and positive, and the
identity includes projective fibers of dimension zero. -/
theorem split_adiabatic_exact (hn : 0 < n₀) (hl : 0 < l) :
    F.exteriorDegree (θ₀) (A₀) (verticalModel g) Ω 0 (H.splitForm Ω η l)
        (H.hermitian_of_induces ind hΩ hη hl) =
      -(l ^ (n₀-1)) / ((k₀ : ℝ) + 1) * ((n₀+k₀-1).choose k₀ : ℝ) *
        Bochner.degree (wedgeVolume η hη) (unitaryFrame η hη)
          (fun s => firstChern (induced (K s) (j s)) 0) := by
  have hz : SmoothTwo (0 : Subfibrations.TwoForm B S) := by
    intro n p U ho hp
    exact contDiffOn_const (c := 0)
  obtain ⟨M,hM⟩ := combined_degree_of_comoment hs ha law ind hΩ H hη hz Z hol hn hl
  rw [hM,degree_eq_trace ind hΩ H hη C frame vol M hn hl]
  ring

end ImmersedFamily.Projective
end NonlinearBKNMorphism.Subfibrations
