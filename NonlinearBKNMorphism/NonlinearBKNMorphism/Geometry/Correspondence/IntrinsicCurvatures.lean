import NonlinearBKNMorphism.Geometry.Correspondence.OperatorBrackets
import NonlinearBKNMorphism.Geometry.Correspondence.RelativeDisplacement
import NonlinearBKNMorphism.Geometry.Correspondence.AxesProjection
import NonlinearBKNMorphism.Geometry.Linearization.RealFlatAxes

/-!
# Curvature and pseudo-curvature on the original tangent bundle

We contract against constant vectors in any preferred base chart.
The two vertical bracket equations with the complex structure express
the (0,2) and mixed components of the pseudo-curvature. The last one
is commutation of Higgs fields. These equations require no product
coordinates and no complex chart on the total space.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology Manifold ContDiff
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
  {U : Opens (B × F)} {ι : Type j} {x : X}

open Bochner GeometricData MeasureTheory

local instance intrinsicCurvRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance intrinsicCurvReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S


open CoefficientData

set_option maxHeartbeats 1000000

attribute [local instance 100] LieRing.ofAssociativeRing
local instance curvTower : IsScalarTower ℝ ℂ (fields U ι) := inferInstance

local notation "IX" => 𝓘(ℝ,B × V)

def higgsAxis (θ : AlmostHiggsField P) (r : S) (a : B) (y : X) : TangentSpace IX y :=
  (realHiggs P θ).contraction r a y

structure PseudoFlat (H : RealConnection B V P.f) (θ : AlmostHiggsField P) : Prop where
  dbar : ∀ (r : S) (y : X), P.f y ∈ (chartAt B r).source → ∀ a b : B,
    curvatureAxis H r a b y - curvatureAxis H r (Complex.I • a) (Complex.I • b) y +
      (inducedJ P H).J y (curvatureAxis H r (Complex.I • a) b y +
        curvatureAxis H r a (Complex.I • b) y) = 0
  mixed : ∀ (r : S) (y : X), P.f y ∈ (chartAt B r).source → ∀ a b : B,
    mlieBracket IX (horizontalAxis H r a) (higgsAxis θ r b) y +
      (inducedJ P H).J y (mlieBracket IX (horizontalAxis H r (Complex.I • a)) (higgsAxis θ r b) y) = 0
  commute : ∀ (r : S) (y : X), P.f y ∈ (chartAt B r).source → ∀ a b : B,
    mlieBracket IX (higgsAxis θ r a) (higgsAxis θ r b) y = 0

namespace AdaptedCoordinates
variable (c : AdaptedCoordinates (P := P) H x U ι)
    {R T : (y : X) → TangentSpace 𝓘(ℝ,B × V) y} {A Z : ι → functions U}

omit [FiniteDimensional ℂ F] in
theorem vertical_zero (hr : c.charts.Related R 0 A)
    (hz : ∀ y, P.f y ∈ (chartAt B (P.f x)).source → R y = 0) :
    A = 0 := by
  funext i
  apply functions_ext
  intro t ht
  have e := hr.read i ht
  rw [hz _ (c.region _ (c.charts.covers i ht))] at e
  erw [map_zero] at e
  exact (congrArg Prod.snd e).symm

omit [FiniteDimensional ℂ F] in
theorem vertical_complex_zero (hr : c.charts.Related R 0 A) (ht : c.charts.Related T 0 Z)
    (hz : ∀ y, P.f y ∈ (chartAt B (P.f x)).source → R y + (inducedJ P H).J y (T y) = 0) :
    A + Complex.I • Z = 0 := by
  have hi : c.charts.Related (fun y => (inducedJ P H).J y (T y)) 0 (Complex.I • Z) := by
    intro i t h
    change D (B × F) (B × V) _ _ (0,Complex.I • (Z i).val t) = _
    rw [c.hol i t h,ht i t h]
  have h : c.charts.Related (R + fun y => (inducedJ P H).J y (T y)) 0 (A + Complex.I • Z) :=
    by simpa only [add_zero] using hr.add hi
  exact c.vertical_zero h hz

end AdaptedCoordinates

namespace HolomorphicAxes
variable {m : FiberComoment B V P.f} (d : HolomorphicAxes H θ θbar m x U ι)
    {hs : SmoothConjugateField P θbar}

omit [T2Space S] [SecondCountableTopology S] in
private theorem axis_eq (s : S) (a : B) : axisCoord s a = a :=
  DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓘(ℝ,B)) (x := s)) a

omit [FiniteDimensional ℂ F] in
theorem lift_axis (a : B) :
    d.coordinates.charts.Related (horizontalAxis H (P.f x) a) a (d.pair.Γ a) := by
  simpa only [axis_eq] using d.lift a

omit [FiniteDimensional ℂ F] in
theorem higgs_axis (a : B) :
    d.coordinates.charts.Related (higgsAxis θ (P.f x) a) 0 (linearPart d.pair.R a) := by
  intro i t ht
  have e := d.push_theta i ht a
  rw [axis_eq] at e
  exact e

omit [FiniteDimensional ℂ F] in
theorem shifted_axis (hs : SmoothConjugateField P θbar) (a : B) :
    d.coordinates.charts.Related (horizontalAxis (totalConnection P H θ θbar hs) (P.f x) a)
      a (d.pair.shifted a) := by
  let K := totalConnection P H θ θbar hs
  let c := d.coordinates
  have e := (projects (θ := θ) (θbar := θbar) (H := K) (P.f x) c.charts c.region c.adapt).1
  intro i t ht
  let Q := lifts (P := P) K (P.f x)
  have he : (a,(d.pair.shifted a i).val t) = c.charts.push Q a i t := by
    refine Prod.ext (e a i t ht).symm ?_
    have hf := c.relative_shift_formula (K := K) (θ := θ) (θbar := θbar)
      (fun _ _ => rfl) i t ht a
    change (d.pair.Γ a i).val t + Complex.I • (-((d.pair.R (Complex.I • a) i).val t +
      (d.pair.R (Complex.I • a) i).val t)) = c.fiberComponent Q i t a
    rw [d.read_lift a i ht,d.read_gen _ i ht,show Q = lifts (P := P) K (P.f x) from rfl,
      hf,map_neg,two_smul,neg_add]
  rw [he]
  have hq := c.charts.dp_dq ht i (Q a (c.charts.p i t))
  change _ = horizontalAxis K (P.f x) (axisCoord (P.f x) a) (c.charts.p i t) at hq
  rw [axis_eq] at hq
  exact hq

theorem total_bracket (hf : Linearization.RealChart.Flat (totalConnection P H θ θbar hs))
    (a b : B) : ⁅d.pair.totalReal a,d.pair.totalReal b⁆ = 0 := by
  rw [d.pair.projectable_total,d.pair.projectable_total,bracket_lie]
  have hz := d.coordinates.vertical_zero ((d.shifted_axis hs a).lie (d.shifted_axis hs b))
    (fun y hy => hf (P.f x) y hy a b)
  rw [hz,map_zero]

theorem theta_bracket (h : PseudoFlat H θ) (a b : B) : ⁅d.pair.φ a,d.pair.φ b⁆ = 0 := by
  change ⁅projectable 0 0 (linearPart d.pair.R a),projectable 0 0 (linearPart d.pair.R b)⁆ = 0
  rw [bracket_lie]
  have hz := d.coordinates.vertical_zero ((d.higgs_axis a).lie (d.higgs_axis b))
    (fun y hy => h.commute (P.f x) y hy a b)
  rw [hz,map_zero]

theorem mixed_bracket (h : PseudoFlat H θ) (a b : B) : ⁅d.pair.D a,d.pair.φ b⁆ = 0 := by
  let A := LocalField.horizontal d.pair.Γ
  have hz := d.coordinates.vertical_complex_zero ((d.lift_axis a).lie (d.higgs_axis b))
    ((d.lift_axis (Complex.I • a)).lie (d.higgs_axis b)) (fun y hy => h.mixed (P.f x) y hy a b)
  change ⁅(2 : ℝ)⁻¹ • (A a + Complex.I • A (Complex.I • a)),d.pair.φ b⁆ = 0
  rw [← Complex.coe_smul,smul_lie,add_lie,smul_lie]
  change _ • (⁅projectable a 0 (d.pair.Γ a),projectable 0 0 (linearPart d.pair.R b)⁆ +
    Complex.I • ⁅projectable (Complex.I • a) 0 (d.pair.Γ (Complex.I • a)),
      projectable 0 0 (linearPart d.pair.R b)⁆) = 0
  rw [bracket_lie,bracket_lie,← map_smul,← map_add,hz,map_zero,smul_zero]

theorem dbar_bracket (h : PseudoFlat H θ) (a b : B) : ⁅d.pair.D a,d.pair.D b⁆ = 0 := by
  let A := LocalField.horizontal d.pair.Γ
  let c := d.coordinates
  let Z (u v : B) := bracket u v (d.pair.Γ u) (d.pair.Γ v)
  let L (u v : B) := curvatureAxis H (P.f x) u v
  let ia := Complex.I • a
  let ib := Complex.I • b
  have r (u v : B) : c.charts.Related (L u v) 0 (Z u v) := (d.lift_axis u).lie (d.lift_axis v)
  have r₁ : c.charts.Related (L a b - L ia ib) 0 (Z a b - Z ia ib) := by
    simpa only [neg_one_smul,neg_one_smul ℝ (Z ia ib),smul_zero,add_zero,← sub_eq_add_neg] using
      (r a b).add ((r ia ib).smul (-1))
  have r₂ : c.charts.Related (L ia b + L a ib) 0 (Z ia b + Z a ib) := by
    simpa only [add_zero] using (r ia b).add (r a ib)
  have hz := c.vertical_complex_zero r₁ r₂ (fun y hy => h.dbar (P.f x) y hy a b)
  change ⁅(2 : ℝ)⁻¹ • (A a + Complex.I • A ia),(2 : ℝ)⁻¹ • (A b + Complex.I • A ib)⁆ = 0
  rw [← Complex.coe_smul,← Complex.coe_smul,smul_lie,lie_smul,add_lie,lie_add,
    lie_add (Complex.I • A ia),smul_lie,smul_lie,lie_smul,lie_smul,smul_smul Complex.I Complex.I,
    Complex.I_mul_I,neg_one_smul]
  have he (u v : B) : ⁅A u,A v⁆ = includeVertical U ι (Z u v) := bracket_lie _ _ _ _
  rw [he,he,he,he]
  suffices includeVertical U ι (Z a b) + Complex.I • includeVertical U ι (Z a ib) +
      (Complex.I • includeVertical U ι (Z ia b) + -includeVertical U ι (Z ia ib)) = 0 by
    rw [this,smul_zero,smul_zero]
  have h' := congrArg (includeVertical U ι) hz
  rw [map_add,map_sub,map_smul,map_add,map_zero,smul_add] at h'
  rw [← h']
  abel

/-- The original two curvature equations imply all local tensors vanish. -/
theorem harmonic_of_curvatures
    (hf : Linearization.RealChart.Flat (totalConnection P H θ θbar hs))
    (h : PseudoFlat H θ) : d.coordinates.Harmonic θ θbar :=
  d.harmonic_iff.mp <| d.pair.harmonic_of_brackets (d.total_bracket hf)
    (d.dbar_bracket h) (d.mixed_bracket h) (d.theta_bracket h)

end HolomorphicAxes
end NonlinearBKNMorphism.Graphs.Hamiltonian
