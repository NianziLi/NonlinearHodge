import NonlinearBKNMorphism.Geometry.Correspondence.FamilyTrace
import NonlinearBKNMorphism.Cohomology.Transgression.CanonicalEnergies

/-!
# Real energy on the proper fibers of an immersed family

The horizontal coefficient is computed by the real comoment on
the entire ambient fiber. Relative holomorphy of the horizontal
lifts is only needed to rewrite it as mixed curvatures.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × W) T] [IsManifold 𝓘(ℂ,B × W) 1 T]

namespace ImmersedFamily
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

open Coupling.Global MeasureTheory MetricTensor

local instance realPushSource : IsManifold 𝓘(ℝ,B × W) ∞ T := Graphs.realBaseSmooth (B × W) T
local instance realPushBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance realPushBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance realPushFiberRank : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W

open GeometricData

variable {g : FiberwiseKahlerMetric P} {R : RealConnection B V P.f}
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {m : FiberComoment B V P.f}
    (hs : SmoothConjugateField P θbar)
    (hm : FiberDomain θ θbar m) (he : Equivariant g m)
    (law : RelativeLaw g m)
    {Ω : Subfibrations.TwoForm (B × V) X}
    (ind : Induces g R (fun x => bilinear (val Ω x)))
    (hΩ : SmoothTwo Ω)

local notation "I₀" => inducedJ P R
local notation "θ₀" => realHiggs P θ
local notation "A₀" => shiftedHorizontal P R θ θbar hs

variable {η ζ : Subfibrations.TwoForm B S}
    {F : ImmersedFamily (inducedJ P R) (B × W) T} (H : F.PureLift) {l : ℝ}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)
    (hζ : SmoothTwo ζ)

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace T] [BorelSpace T] [T2Space T] [SecondCountableTopology T]
    [MeasurableSpace S] [BorelSpace S]

local instance realPushV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance realPushMV : MeasurableSpace V := borel V
local instance realPushMY : MeasurableSpace Y := borel Y
local instance realPushBV : BorelSpace V := ⟨rfl⟩
local instance realPushBY : BorelSpace Y := ⟨rfl⟩

variable (corr : BaseCorrection (P := P) R m Ω ζ)

local notation "Z₀" => F.slice_of_induces ind hΩ
local notation "b₀" => unitaryFrame η hη
local notation "n₀" => Module.finrank ℂ B
local notation "k₀" => Module.finrank ℂ W
local notation "J₀" => F.jet (θ₀) (A₀) (verticalModel g)
local notation "M₀" => realMoment R θ θbar m

set_option maxHeartbeats 900000

omit [IsManifold 𝓘(ℂ,B × W) 1 T] [T2Space T] [SecondCountableTopology T]
  [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace W] [BorelSpace W] [MeasurableSpace T] [BorelSpace T] in
include hm he ind corr in
theorem real_direction (K : F.OrthogonalLift Ω) (x : T) (b : B) :
    (((J₀) x).coeff b).prime - (((J₀) x).coeff b).doublePrime =
      K.block ζ x b (Complex.I • b) +
        F.thetaPair (θ₀) (A₀) (verticalModel g) x b (Complex.I • b) +
        M₀ (F.u x) b := by
  have h := immersed_prime F hs g ind corr hm he x (K.lift x b)
  dsimp only at h
  have hk := K.degreeForm_diag ζ (e := verticalModel g) (θ := θ₀) (A := A₀)
    (fun y v w => (ind.restricts y v w).trans (fiberHermitian_im P g y v w).symm)
    (by intro y r v; rw [shifted_unshift]; exact ind.orthogonal y r v) x (K.lift x b)
  rw [normal_on_lift (θ := θ) (g := g) hs F x b _ (K.right x b), h, hk, K.right]
  have hd : ‖((J₀) x).tangent.starProjection (((J₀) x).op.t (K.lift x b))‖ ^ 2 -
        ‖((J₀) x).tangent.starProjection (((J₀) x).op.b (K.lift x b))‖ ^ 2 =
      F.thetaPair (θ₀) (A₀) (verticalModel g) x (F.π x (K.lift x b))
        (Complex.I • F.π x (K.lift x b)) :=
    SplitCorrection.difference ((J₀) x).K ((J₀) x).tangent (F.π x (K.lift x b))
  rw [K.right] at hd
  rw [hd]


variable (F) (hp : IsProperMap (P.f ∘ F.u))

section Proper
omit [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
include hp hm he law corr

theorem level_energy_real (s : S) :
    fiberPrime (g := g) (θ := θ) hs hη (Z₀) s - fiberDouble (g := g) (θ := θ) hs hη (Z₀) s =
      ∑ i, (levelTransgression ind hΩ F hη ζ s ((b₀) s i) (Complex.I • (b₀) s i) +
        ∫ y, M₀ (F.u (F.fiberInclusion s y)) ((b₀) s i) ∂((Z₀) s).measure) := by
  let : ∀ s, CompactSpace (F.Fiber s) := F.compactFiber hp
  obtain ⟨J⟩ := F.pureLift_nonempty
  let K := canonicalLift ind hΩ F hη
  let Z := (Z₀) s
  have hG := J.hermitian_of_induces ind hΩ hη (one_pos : (0 : ℝ) < 1)
  have reg (b : B) :
      Integrable (fun y => (((J₀) (Z.incl y)).coeff b).prime) Z.measure ∧
      Integrable (fun y => (((J₀) (Z.incl y)).coeff b).doublePrime) Z.measure := by
    have := Z.finite
    obtain ⟨h₁,h₂⟩ := K.continuous_fiber_energies (e := verticalModel g) hη hG hΩ
      (fun x v w => (ind.restricts x v w).trans (fiberHermitian_im P g x v w).symm)
      (bundle_continuousData P R θ θbar hs (Graphs.continuousForm_of_smooth hΩ))
      (p := Z.incl) Z.smooth.continuous Z.projects b
    exact ⟨h₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      h₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩
  rw [fiberPrime,fiberDouble,integral_finsetSum _ (fun i _ => (reg ((b₀) s i)).1),
    integral_finsetSum _ (fun i _ => (reg ((b₀) s i)).2), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let b := (b₀) s i
  change (∫ y, (((J₀) (Z.incl y)).coeff b).prime ∂Z.measure) -
    (∫ y, (((J₀) (Z.incl y)).coeff b).doublePrime ∂Z.measure) =
      K.transgression (Z₀) ζ s b (Complex.I • b) +
        ∫ y, M₀ (F.u (Z.incl y)) b ∂Z.measure
  have hp := reg b
  have ht := thetaPair_integral (e := verticalModel g)
    (fun x v w => (ind.restricts x v w).trans (fiberHermitian_im P g x v w).symm)
    Z (closed_slice ind hΩ (Z₀) s) (fun _ => fiberHamiltonian_of_comoment hs (fiberAdapted_iff.mpr hm) law ind)
    b (Complex.I • b)
  have hk := K.integrable_block hη hG hΩ (Z₀) ζ s b (Complex.I • b)
  suffices he : (∫ y, M₀ (F.u (Z.incl y)) b ∂Z.measure) =
      ((∫ y, (((J₀) (Z.incl y)).coeff b).prime ∂Z.measure) -
        (∫ y, (((J₀) (Z.incl y)).coeff b).doublePrime ∂Z.measure)) -
        K.transgression (Z₀) ζ s b (Complex.I • b) by rw [he]; abel
  rw [K.transgression_eq hη hG hΩ, ← integral_sub hp.1 hp.2]
  have hz := integral_add hk ht.1
  rw [ht.2,add_zero] at hz
  rw [← hz]
  refine Eq.trans ?_ (integral_sub (hp.1.sub hp.2) (hk.add ht.1))
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only [Pi.sub_apply,Pi.add_apply]
  rw [real_direction hs hm he ind corr K]
  abel


theorem level_energy_mixed [PreconnectedSpace Y] (q : RelativePair R θ θbar)
    (hcurv : CurvatureInDomain R m) (s : S) :
    fiberPrime (g := g) (θ := θ) hs hη (Z₀) s - fiberDouble (g := g) (θ := θ) hs hη (Z₀) s =
      ∑ i, (levelTransgression ind hΩ F hη ζ s ((b₀) s i) (Complex.I • (b₀) s i) +
        ∫ y, q.mixedMoment hm he hcurv (F.u (F.fiberInclusion s y)) ((b₀) s i) ∂((Z₀) s).measure) := by
  simp_rw [RelativePair.mixed_moment]
  exact level_energy_real hs hm he law ind hΩ F hη corr hp s

end Proper


section Harmonic
variable [PreconnectedSpace Y] (a : StableOperators g R θ θbar m)
local notation "D₀" => shiftedHorizontal P R θ θbar a.conjugate

omit [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S] in
include a corr hp in
theorem level_energy_harmonic (s : S) :
    fiberPrime (g := g) (θ := θ) a.conjugate hη (Z₀) s -
      fiberDouble (g := g) (θ := θ) a.conjugate hη (Z₀) s =
        ∑ i, levelTransgression ind hΩ F hη ζ s ((b₀) s i) (Complex.I • (b₀) s i) := by
  rw [level_energy_real a.conjugate a.domain a.equivariant a.vertical ind hΩ F hη corr hp]
  simp only [a.realMoment_zero,integral_zero,add_zero]

omit [PreconnectedSpace Y] in
include a hp ind hΩ hη in
/-- Theorem 5.32 on a compact base. A proper projection supplies compactness
of the source. No parallel comoment or semi-Kähler form is required. -/
theorem level_degree [CompactSpace S] [ConnectedSpace Y]
    (hc : ClosedTwo Ω) (hn : 0 < n₀) :
    letI : CompactSpace T := isCompact_univ_iff.mp (by
      simpa using hp.isCompact_preimage (show IsCompact (Set.univ : Set S) from isCompact_univ))
    ∃! z : Subfibrations.TwoForm B S, SmoothTwo z ∧ BaseCorrection (P := P) R m Ω z ∧
      (F.IsFlat (D₀) → intrinsicDegree hΩ hη (Z₀) z = 0) ∧
      (F.IsHiggs (θ₀) → 0 ≤ intrinsicDegree hΩ hη (Z₀) z ∧
        (F.IsFlat (D₀) ↔ intrinsicDegree hΩ hη (Z₀) z = 0)) := by
  let : CompactSpace T := isCompact_univ_iff.mp (by
    simpa using hp.isCompact_preimage (show IsCompact (Set.univ : Set S) from isCompact_univ))
  obtain ⟨z,⟨hz,heq⟩,_⟩ := a.correction ind hΩ hc
  exact ⟨z,⟨hz,heq,canonical_criterion a.conjugate (fiberAdapted_iff.mpr a.domain)
    a.vertical ind hΩ F hη hz a.degree.presentation ((a.corrected_iff z).mpr heq)
    a.degree.flat a.degree.higgs hn⟩, fun w hw => hw.2.1.unique heq⟩

end Harmonic
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
