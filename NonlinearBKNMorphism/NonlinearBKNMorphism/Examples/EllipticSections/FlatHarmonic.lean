import NonlinearBKNMorphism.Geometry.Correspondence.UnifiedCharts

/-!
# Flat harmonic charts with zero Higgs field

The restricted zero comoment works in positive-dimensional fibers when
the horizontal fields have zero vertical component in adapted coordinates.
All differential conditions are imposed on the actual connection and
fiberwise Kähler metric.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z j

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {U : X → Opens (B × F)} {ι : X → Type j} {x : X}

open Bochner GeometricData

namespace FlatHarmonic

open UnifiedCharts Filter
local notation "IX" => 𝓘(ℝ,B × V)

def zeroHiggs (P : ComplexFiberBundleOver B V X S Y) : AlmostHiggsField P where
  field _ := 0
  smooth _ _ _ := by
    simp only [SmoothComplexAt,SmoothTangentAt,LinearMap.zero_apply,Submodule.coe_zero,
      vr_zero,vi_zero,map_zero]
    exact ⟨contMDiffAt_const,contMDiffAt_const⟩

theorem generator_zero (r : S) (b : B) :
    realGenerator (zeroHiggs P) 0 r b = 0 := by
  funext y
  simp only [realGenerator,intrinsic,zeroHiggs,Pi.zero_apply,LinearMap.zero_apply,
    sub_zero,smul_zero]
  rfl

private theorem value_zero (Z : (y : X) → TangentSpace IX y) :
    (zeroMoment P).value Z = fun _ => 0 := by
  funext y
  unfold FiberComoment.value
  split <;> rfl

private theorem admissible_zero {r : S} {Z : (y : X) → TangentSpace IX y}
    (h : (zeroMoment P).Admissible Z r) (x : X) (hx : P.f x ∈ (chartAt B r).source) :
    Z =ᶠ[𝓝 x] 0 := by
  filter_upwards [(P.smooth x).continuousAt.eventually
    ((chartAt B r).open_source.eventually_mem hx)] with y hy
  have he : FiberComoment.along P.f Z (P.f y) = 0 := (h y hy).2
  exact congrFun he ⟨y,rfl⟩

private theorem bracket_zero {r : S} {Z W : (y : X) → TangentSpace IX y}
    (h : (zeroMoment P).Admissible Z r) (hx : P.f x ∈ (chartAt B r).source) :
    FiberComoment.along P.f (mlieBracket IX W Z) (P.f x) = 0 := by
  funext y
  have hy := admissible_zero h y.val (y.property.symm ▸ hx)
  have e := (Filter.EventuallyEq.rfl (f := W)).mlieBracket_vectorField_eq hy
  erw [mlieBracket_zero_right] at e
  exact e

theorem parallel (H : RealConnection B V P.f) : (zeroMoment P).Parallel H := by
  intro r a Z hZ y hy
  let W := horizontalAxis H r a
  let R := mlieBracket IX W Z
  change FiberComoment.along P.f R (P.f y) ∈ (zeroMoment P).space (P.f y) ∧
    D (B × V) ℝ ((zeroMoment P).value Z) y (W y) = (zeroMoment P).value R y
  rw [value_zero,value_zero]
  exact ⟨bracket_zero hZ hy,by simp [D]; rfl⟩

theorem relative (g : FiberwiseKahlerMetric P) : RelativeLaw g (zeroMoment P) := by
  intro r Z hZ y hy
  rw [value_zero]
  refine ⟨contMDiffAt_const,?_⟩
  intro v
  have h : verticalField (zeroMoment P) hZ y hy = 0 :=
    Subtype.ext (admissible_zero hZ y hy).eq_of_nhds
  rw [h,map_zero,LinearMap.zero_apply,neg_zero]
  simp [D]
  rfl

theorem equivariant (g : FiberwiseKahlerMetric P) : Equivariant g (zeroMoment P) := by
  intro r Z hZ W hW y hy
  refine ⟨bracket_zero hW hy,?_⟩
  have h : fiberValue (zeroMoment P) Z y (hZ y hy).2 = 0 :=
    Subtype.ext (admissible_zero hZ y hy).eq_of_nhds
  rw [h,map_zero]
  rfl


variable {W : Opens (B × F)} {J : Type j}
    (q : AdaptedCoordinates (P := P) H x W J)

def ConstantLift : Prop :=
  ∀ i t, t ∈ W → ∀ b, q.horizontalPart i t b = 0

omit [FiniteDimensional ℂ F] in
private theorem generatorPart_zero (i : J) (t : B × F) (b : B) :
    q.generatorPart (zeroHiggs P) 0 i t b = 0 := by
  change (D (B × V) (B × F) (q.charts.p i).symm (q.charts.p i t)
    (realGenerator (zeroHiggs P) 0 (P.f x) (axisCoord (P.f x) b) (q.charts.p i t))).2 = 0
  simp only [generator_zero,Pi.zero_apply]
  change (D (B × V) (B × F) (q.charts.p i).symm (q.charts.p i t) (0 : B × V)).2 = 0
  rw [map_zero]
  rfl

def axes (h : ConstantLift q) :
    HolomorphicAxes H (zeroHiggs P) 0 (zeroMoment P) x W J where
  coordinates := q
  horizontal := by
    intro b i t ht
    have hc : ContinuousAt (fun z => (t.1,z)) t.2 :=
      continuousAt_const.prodMk_nhds continuousAt_id
    exact (differentiableAt_const (0 : F)).congr_of_eventuallyEq
      ((hc.eventually (W.isOpen.eventually_mem ht)).mono fun z hz => h i _ hz b)
  vertical := by
    intro b i t ht
    exact (differentiableAt_const (0 : F)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => generatorPart_zero q i (t.1,z) b)
  adapted := by
    intro b y hy
    have hs : SmoothConjugateField P 0 := by
      intro a y ha
      simp only [SmoothComplexAt,SmoothTangentAt,Pi.zero_apply,LinearMap.zero_apply,
        Submodule.coe_zero,vr_zero,vi_zero,map_zero]
      exact ⟨contMDiffAt_const,contMDiffAt_const⟩
    refine ⟨realGenerator_smooth H hs _ _ _ hy,?_⟩
    rw [generator_zero]
    exact (zeroMoment P).space (P.f y) |>.zero_mem

omit [FiniteDimensional ℂ F] in
private theorem pair_zero (h : ConstantLift q) :
    (axes q h).pair.Γ = 0 ∧ (axes q h).pair.R = 0 := by
  constructor
  · apply LinearMap.ext
    intro b
    funext i
    exact functions_ext fun t ht => ((axes q h).read_lift b i ht).trans (h i t ht b)
  · apply LinearMap.ext
    intro b
    funext i
    exact functions_ext fun t ht => ((axes q h).read_gen b i ht).trans
      (generatorPart_zero q i t b)

open Linearization NzLean.DifferentialGeometry.Lemma232

omit [FiniteDimensional ℂ F] in
private theorem flat_pair (d : CoordinatePair W J)
    (h : d.Γ = 0 ∧ d.R = 0) : d.Harmonic := by
  have ht (p : Bool) (t : B × F) (a : B) (i : J) :
      (d.coefficients i).total p t a = 0 := by
    cases p
    · change (2 : ℝ)⁻¹ • ((d.Γ a i).val t + Complex.I • (d.Γ (Complex.I • a) i).val t) +
         -((d.R a i).val t + Complex.I • (d.R (Complex.I • a) i).val t) = _
      simp [h.1,h.2]
    · change (2 : ℝ)⁻¹ • ((d.Γ a i).val t - Complex.I • (d.Γ (Complex.I • a) i).val t) +
         ((d.R a i).val t - Complex.I • (d.R (Complex.I • a) i).val t) = _
      simp [h.1,h.2]
  have hd (t : B × F) (a : B) (i : J) : (d.coefficients i).dbar t a = 0 := by
    change (2 : ℝ)⁻¹ • ((d.Γ a i).val t + Complex.I • (d.Γ (Complex.I • a) i).val t) = _
    simp [h.1]
  have hr (t : B × F) (a : B) (i : J) : (d.coefficients i).theta t a = 0 := by
    change (d.R a i).val t - Complex.I • (d.R (Complex.I • a) i).val t = _
    simp [h.2]
  intro i t _ a b
  refine Prod.ext (funext fun p => funext fun r => ?_) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp [Products.Coefficients.tensors,chartCurvature,mixedPseudo,fieldBracket,delta,splitC,
      NzLean.ComplexGeometry.AssociatedBundle.coeff01,
      NzLean.ComplexGeometry.AssociatedBundle.coeff10,ht,hd,hr]

variable [Nontrivial F]

def harmonic (g : FiberwiseKahlerMetric P)
    (q : (x : X) → AdaptedCoordinates (P := P) H x (U x) (ι x))
    (hc : ∀ x, ConstantLift (q x)) (hp : PreservesFiberForm g H) :
    HarmonicCharts g H (zeroHiggs P) 0 U ι :=
  .of_coordinates (fun x => axes (q x) (hc x)) (parallel H) (equivariant g)
    (relative g) hp (fun x => flat_pair _ (pair_zero _ (hc x)))

def unified (g : FiberwiseKahlerMetric P)
    (q : (x : X) → AdaptedCoordinates (P := P) H x (U x) (ι x))
    (hc : ∀ x, ConstantLift (q x)) (hp : PreservesFiberForm g H) :
    UnifiedCharts.{u,v,w,z,j} g H (zeroHiggs P) 0 F :=
  .positive (harmonic g q hc hp)

end FlatHarmonic
end NonlinearBKNMorphism.Graphs.Hamiltonian
