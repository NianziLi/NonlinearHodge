import NonlinearBKNMorphism.Geometry.Subfibrations.SplitComoment
import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedCriterion

/-!
# The real normal energy difference on a lifted direction

The correction is evaluated using the comoment of the actual bracket.
The curvature calculation does not assume flatness of either operator.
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
    [IsScalarTower ℝ ℂ W]
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × W) T]

namespace ImmersedFamily
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

open Coupling.Global MeasureTheory MetricTensor

local instance normalPointBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance normalPointBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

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

variable {η ζ : Subfibrations.TwoForm B S}
    {F : ImmersedFamily (inducedJ P R) (B × W) T}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)
    (hζ : SmoothTwo ζ)


variable {C : Type u} [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedSpace ℂ C]
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {E ι : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    (c : (x : X) → Presentation g R θ θbar x C (L x) (E x) (ι x))
    (corr : Corrected c Ω ζ)

variable (F)

local notation "J₀" => F.jet (θ₀) (A₀) (verticalModel g)

/-- The trace coefficient of the real curvature plus the Higgs bracket. -/
def directionCurvature (x : X) (b : B) :=
  let d := ((c x).direction b).inModel (verticalModel g x)
  d.μ (diag (⁅d.A,d.B⁆ + ⁅d.theta,d.thetaBar⁆))

/-- The decomposition into curvature and the two pseudocurvatures. -/
theorem directionCurvature_eq (x : X) (b : B) :
    let d := ((c x).direction b).inModel (verticalModel g x)
    directionCurvature c x b = d.μ (diag (d.curvature - d.pseudoPrime - d.pseudoDouble)) := by
  intro d
  have he : d.curvature - d.pseudoPrime - d.pseudoDouble =
      ⁅d.A,d.B⁆ + ⁅d.theta,d.thetaBar⁆ := by rw [d.curvature_decomposition]; abel
  rw [he]
  rfl

include ind

private theorem lifted_pair (x : T) (v : B × W) :
    ‖((J₀) x).op.p v‖ ^ 2 - ‖((J₀) x).op.q v‖ ^ 2 =
      bilinear (val Ω (F.u x)) (F.du x v) (F.du x (Complex.I • v)) -
      bilinear (val Ω (F.u x)) (R.lift (F.u x) (F.π x v))
        (R.lift (F.u x) (Complex.I • F.π x v)) := by
  let e := verticalModel g
  have hres (a b : F.Space x) :
      bilinear (val Ω (F.u x)) (F.inclusion e x a) (F.inclusion e x b) = (inner ℂ a b).im := by
    obtain ⟨u,rfl⟩ := (e (F.u x)).toEuclidean.surjective a
    obtain ⟨w,rfl⟩ := (e (F.u x)).toEuclidean.surjective b
    rw [F.iota_coord, F.iota_coord, Graphs.Hermitian.Model.isometric]
    exact (ind.restricts _ u w).trans (fiberHermitian_im _ _ _ u w).symm
  have hor (b : B) (a : F.Space x) :
      bilinear (val Ω (F.u x)) (R.lift (F.u x) b) (F.inclusion e x a) = 0 :=
    ind.orthogonal _ b ((e (F.u x)).toEuclidean.symm a)
  have he := horizontal_identity (((J₀) x).op.p v) (((J₀) x).op.q v)
    _ _ _ _ (ind.alternating _) hres (hor (F.π x v)) (hor (Complex.I • F.π x v))
  rw [RelativeJet.real_part, show Complex.I • (((J₀) x).op.p v - ((J₀) x).op.q v) =
    ((J₀) x).A (Complex.I • v) from TypeParts.rotate _ _] at he
  simp only [e, F.iota_A,map_smul (F.π x),shifted_unshift,add_sub_cancel] at he
  exact he

include corr

theorem normal_difference_at
    (x : T) (v : B × W) :
    ((((J₀) x).op.atVector v).normal ((J₀) x).tangent).prime -
        ((((J₀) x).op.atVector v).normal ((J₀) x).tangent).doublePrime =
      F.degreeForm (θ₀) (A₀) (verticalModel g) Ω ζ x v (Complex.I • v) +
        directionCurvature c (F.u x) (F.π x v) := by
  let z := F.u x
  let b := F.π x v
  let d := ((c z).direction b).inModel (verticalModel g z)
  have ht : ((J₀) x).op.t v = d.ev d.theta := by
    refine (F.shift_parts (θ₀) (A₀) (verticalModel g) x b).1.trans ?_
    have h := (c z).field b
    rw [(c z).adapted b] at h
    exact congrArg (fiberCoordinates (verticalModel g z)) h
  have hb : ((J₀) x).op.b v = d.ev d.thetaBar := by
    refine (F.shift_parts (θ₀) (A₀) (verticalModel g) x b).2.trans ?_
    have h := (c z).conjugate_field b
    rw [(c z).conjugate b] at h
    rw [shifted_anti]
    exact congrArg (fiberCoordinates (verticalModel g z)) h
  have hm : bilinear (val Ω z) (R.lift z b) (R.lift z (Complex.I • b)) =
      -d.μ (diag ⁅d.A,d.B⁆) + bilinear (val ζ (P.f z)) b (Complex.I • b) := by
    have h := corr z b (Complex.I • b)
    rw [realPotential, potential_diag] at h
    exact eq_neg_add_iff_add_eq.mpr ((add_comm _ _).trans h)
  have h := Coupling.real_identity _ _ _ _ _ _ _ d ht hb (lifted_pair (θ := θ) hs ind F x v) hm
  rw [Components.normal_difference, F.degreeForm_diag]
  change (‖((J₀) x).op.p v‖^2 + ‖((J₀) x).op.b v‖^2 -
      (‖((J₀) x).op.q v‖^2 + ‖((J₀) x).op.t v‖^2)) + _ = _
  rw [h]
  unfold directionCurvature
  dsimp only [b,z,d]
  abel

omit ind corr in
/-- A normal coefficient can be computed on any lift of the given vector. -/
theorem normal_on_lift (x : T) (b : B) (v : B × W) (hv : F.π x v = b) :
    ((J₀) x).coeff b = (((J₀) x).op.atVector v).normal ((J₀) x).tangent :=
  ((J₀) x).op.descends _ _ ((J₀) x).vertical _ _ ((((J₀) x).projects b).trans hv.symm)

variable {F} (K : F.OrthogonalLift Ω)

set_option maxHeartbeats 500000 in
/-- The tangential correction here has zero integral along each compact fiber. -/
theorem normal_direction (x : T) (b : B) :
    (((J₀) x).coeff b).prime - (((J₀) x).coeff b).doublePrime =
      K.block ζ x b (Complex.I • b) +
        F.thetaPair (θ₀) (A₀) (verticalModel g) x b (Complex.I • b) +
        directionCurvature c (F.u x) b := by
  have h := normal_difference_at hs ind F c corr x (K.lift x b)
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

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations

