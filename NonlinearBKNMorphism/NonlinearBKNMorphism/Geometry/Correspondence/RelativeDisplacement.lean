import NonlinearBKNMorphism.Geometry.Correspondence.RelativeAxes
import NonlinearBKNMorphism.Geometry.Correspondence.QuotientOperators
import NonlinearBKNMorphism.Geometry.Correspondence.ProperAxes

/-!
# Relative holomorphicity under a change of connection

The rotated difference of horizontal lifts determines the real generators
of the Higgs pair. This identifies relative holomorphicity of the generators
with that of the second connection when the first has the lifting property.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian.AdaptedCoordinates

open Coupling Sections LocalField TopologicalSpace Global Filter Set ComplexCoordinates GeometricData
open NonlinearBKNMorphism.Linearization.Curved
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232

universe u v w z j

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {H : RealConnection B V P.f} {U : Opens (B × F)} {ι : Type j} {x : X}
  (q : AdaptedCoordinates (P := P) H x U ι)

local notation "E" => B × V
local notation "G" => B × F
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IG" => 𝓘(ℝ,B × F)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)


open ConnectionFields NzLean.RelativelyKahlerFibrations.Definition42
variable {K : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}

set_option maxHeartbeats 800000

/-- Displacement in any adapted chart, with no flatness assumption. -/
theorem relative_displacement
    (hs : ∀ y a, H.lift y a + realShift P θ θbar y a = K.lift y a)
    (i : ι) (t : G) (ht : t ∈ U) (a : B) :
    (2 : ℂ) • q.generatorPart θ θbar i t a =
      Complex.I • (q.horizontalPart i t (Complex.I • a) -
        q.fiberComponent (lifts (P := P) K (P.f x)) i t (Complex.I • a)) := by
  let y := q.charts.p i t
  let s := P.f x
  let b := baseAxis s (axisCoord s a) (P.f y)
  let r := Complex.I • b
  let v : verticalSpace B V P.f y := ⟨H.lift y r - K.lift y r,by
    change bundleD (B := B) (V := V) P.f y (H.lift y r - K.lift y r) = 0
    rw [map_sub, H.right, K.right, sub_self]⟩
  have rot : (P.J y v).val = (2 : ℝ) • realField θ θbar b y :=
    ((inducedJ P H).vertical y v).symm.trans (displacement_field hs y b).symm
  have hb : baseAxis s (axisCoord s (Complex.I • a)) (P.f y) = r :=
    axis_I s _ (q.region _ (q.charts.covers i ht)) a
  have hy : y ∈ (q.charts.p i).target := (q.charts.p i).map_source (q.charts.mem i ht)
  let C := fiberComponentD B V (fun z => ((q.charts.p i).symm z).2) y
  have cv (R : RealConnection B V P.f) : C (R.lift y r) =
      q.fiberComponent (lifts (P := P) R (P.f x)) i t (Complex.I • a) := by
    rw [← hb]
    exact q.read_snd i hy _
  have hol : C (P.J y v).val = Complex.I • C (H.lift y r - K.lift y r) :=
    q.verticalCR i t ht v
  rw [rot,map_smul,map_sub,cv,cv,← Complex.coe_smul,Complex.ofReal_ofNat] at hol
  unfold horizontalPart
  rw [← hol,show C (realField θ θbar b y) = q.generatorPart θ θbar i t a from
    q.read_snd i hy _]

theorem relative_generator_formula
    (hs : ∀ y a, H.lift y a + realShift P θ θbar y a = K.lift y a)
    (i : ι) (t : G) (ht : t ∈ U) (a : B) :
    q.generatorPart θ θbar i t a =
      (2 : ℂ)⁻¹ • Complex.I • (q.horizontalPart i t (Complex.I • a) -
        q.fiberComponent (lifts (P := P) K (P.f x)) i t (Complex.I • a)) := by
  rw [← q.relative_displacement hs i t ht a,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

theorem relative_shift_formula
    (hs : ∀ y a, H.lift y a + realShift P θ θbar y a = K.lift y a)
    (i : ι) (t : G) (ht : t ∈ U) (a : B) :
    q.fiberComponent (lifts (P := P) K (P.f x)) i t a =
      q.horizontalPart i t a +
        Complex.I • (2 : ℂ) • q.generatorPart θ θbar i t (-(Complex.I • a)) := by
  rw [q.relative_displacement hs i t ht]
  simp only [smul_neg,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg]
  abel

/-- Under the lifting property for the first connection, relative
holomorphicity of the generators is equivalent to that of the second
connection. The statement also applies when its curvature is nonzero. -/
theorem relative_shift_iff
    (hs : ∀ y a, H.lift y a + realShift P θ θbar y a = K.lift y a)
    (hH : q.charts.RelativeHol (lifts (P := P) H (P.f x))) :
    q.charts.RelativeHol (lifts (P := P) K (P.f x)) ↔
      q.charts.RelativeHol (generators θ θbar (P.f x)) := by
  constructor
  · intro hK a i t ht
    have h := (hH (Complex.I • a) i t ht).sub (hK (Complex.I • a) i t ht)
    apply ((h.const_smul Complex.I).const_smul ((2 : ℂ)⁻¹)).congr_of_eventuallyEq
    have hm : ContinuousAt (fun z => (t.1,z)) t.2 :=
      continuousAt_const.prodMk_nhds continuousAt_id
    filter_upwards [hm (U.isOpen.mem_nhds ht)] with z hz
    exact q.relative_generator_formula hs i (t.1,z) hz a
  · intro hg a i t ht
    have h := ((hg (-(Complex.I • a)) i t ht).const_smul (2 : ℂ)).const_smul Complex.I
    apply ((hH a i t ht).add h).congr_of_eventuallyEq
    have hm : ContinuousAt (fun z => (t.1,z)) t.2 :=
      continuousAt_const.prodMk_nhds continuousAt_id
    filter_upwards [hm (U.isOpen.mem_nhds ht)] with z hz
    exact q.relative_shift_formula hs i (t.1,z) hz a

/-- The two quotient splittings here are those induced by the
given real connection. -/
theorem relative_of_quotients
    (hA : RelativeLift (RealConnection.quotientPartial P K))
    (hd : Lifting (RealConnection.quotientDbar P K)) :
    q.charts.RelativeHol (lifts (P := P) K (P.f x)) :=
  q.relative_lifts hA hd (RealConnection.inducesPartial P K) (RealConnection.inducesDbar P K)

def axesFromLifts {m : FiberComoment B V P.f}
    (ha : RelativeLift (RealConnection.quotientPartial P H))
    (hd : Lifting (RealConnection.quotientDbar P H))
    (ha' : RelativeLift (RealConnection.quotientPartial P K))
    (hd' : Lifting (RealConnection.quotientDbar P K))
    (hm : RotatedDomain P H K m) :
    HolomorphicAxes H (theta P H K) (thetaBar P H K) m x U ι where
  coordinates := q
  horizontal := q.relative_of_quotients ha hd
  vertical := (q.relative_shift_iff (recover P H K) (q.relative_of_quotients ha hd)).mp
    (q.relative_of_quotients ha' hd')
  adapted := hm.generators.admissible H (smooth_bar P H K) _

section Proper

open Bochner
variable {W : X → Opens (B × F)} {J : X → Type j}
  (c : (y : X) → AdaptedCoordinates (P := P) H y (W y) (J y))
  {g : FiberwiseKahlerMetric P}

local instance displacementRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance displacementBase : IsManifold IB ∞ S := realBaseSmooth B S
local instance displacementV : MeasurableSpace V := borel V
local instance displacementY : MeasurableSpace Y := borel Y
local instance displacementVB : BorelSpace V := ⟨rfl⟩
local instance displacementYB : BorelSpace Y := ⟨rfl⟩

/-- A family of adapted charts acquires the two relative holomorphicity
conditions of a proper Hamiltonian presentation directly from the
intrinsic bracket criteria. -/
theorem proper_of_lifts {A : AlmostConnection P} {d : QuotientDbar P}
    (ha : InducesPartial P H A) (he : InducesDbar P H d)
    (hA : RelativeLift A) (hd : Lifting d)
    (hs : SmoothConjugateField P θbar) (hh : GeneratorHolomorphic P θ θbar)
    (hm : ∀ s b, FiberComoment.along P.f (realField θ θbar b) s ∈
      (RealFiber.slice P g H s).hamiltonians) :
    ProperAxes g H θ θbar c where
  horizontal y := (c y).relative_lifts hA hd ha he
  vertical y := (c y).relative_generators hs hh
  conjugate := hs
  hamiltonian := hm

/-- For a pair of connections the holomorphicity of the generators and
the smoothness of the conjugate field both follow from the connections. -/
theorem proper_of_connections
    (ha : RelativeLift (RealConnection.quotientPartial P H))
    (hd : Lifting (RealConnection.quotientDbar P H))
    (ha' : RelativeLift (RealConnection.quotientPartial P K))
    (hd' : Lifting (RealConnection.quotientDbar P K))
    (hm : ∀ s b, FiberComoment.along P.f (realField (theta P H K) (thetaBar P H K) b) s ∈
      (RealFiber.slice P g H s).hamiltonians) :
    ProperAxes g H (theta P H K) (thetaBar P H K) c where
  horizontal y := (c y).relative_of_quotients ha hd
  vertical y := ((c y).relative_shift_iff (recover P H K)
    ((c y).relative_of_quotients ha hd)).mp ((c y).relative_of_quotients ha' hd')
  conjugate := smooth_bar P H K
  hamiltonian := hm

end Proper
end NonlinearBKNMorphism.Graphs.Hamiltonian.AdaptedCoordinates
