import NonlinearBKNMorphism.Geometry.Correspondence.FamilyPrime
import NonlinearBKNMorphism.Geometry.Correspondence.FamilyDegrees
import NonlinearBKNMorphism.Geometry.Correspondence.TotalExterior

/-!
# The harmonic specialization for sub-fibrations

Contract the two real curvature contributions on the original
bundle before restricting to a source. This keeps the same
correction for all the sub-fibrations.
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

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {m : FiberComoment B V P.f} {Ω : Subfibrations.TwoForm (B × V) X}

open Bochner GeometricData MeasureTheory

local instance famTraceBundleRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance famTraceBundleReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local instance famTraceBundleV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance famTraceMeasV : MeasurableSpace V := borel V
local instance famTraceMeasY : MeasurableSpace Y := borel Y
local instance famTraceBorelV : BorelSpace V := ⟨rfl⟩
local instance famTraceBorelY : BorelSpace Y := ⟨rfl⟩

open Subfibrations NonlinearBKNMorphism.Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232

open SmoothMorphism Transgression

variable {D : Type d} [NormedAddCommGroup D] [NormedSpace ℂ D]
  {T : Type t} [TopologicalSpace T] [ChartedSpace D T]

set_option maxHeartbeats 900000


namespace StableOperators
variable [PreconnectedSpace Y] (a : StableOperators g H θ θbar m)
    {ζ : Subfibrations.TwoForm B S}
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (corr : BaseCorrection (P := P) H m Ω ζ)
    (F : ImmersedFamily (inducedJ P H) D T)
    (M : HolomorphicLift (inducedJ P H) D T)

local notation "θ₀" => realHiggs P θ
local notation "H₀" => shiftedHorizontal P H θ θbar a.conjugate
local notation "J₀" => F.jet θ₀ H₀ (verticalModel g)
local notation "J₁" => M.jet θ₀ H₀ (verticalModel g)

include a in
theorem realMoment_zero (x : X) (b : B) :
    realMoment H θ θbar m x b = 0 := by
  let c := a.degree.presentation x
  let d := BundleDirection.inModel (Presentation.direction c b) (verticalModel g x)
  have ht := c.field b
  have hb := c.conjugate_field b
  have hf := c.curvature_zero (a.degree.flat x) b b
  have hg := c.pseudo_zero (a.degree.higgs x) b b
  rw [c.adapted] at ht hg
  rw [c.conjugate] at hb
  rw [c.adapted,c.conjugate] at hf
  let e := fiberCoordinates (verticalModel g x)
  let w := -(d.μ (diag ⁅d.A,d.B⁆))
  have h := harmonic_identity 0 0 (e (θ.field x b)) (e (θbar x (baseBar b))) w w 0 d
    (congrArg e ht) (congrArg e hb) (by simp) (by rw [add_zero]) (c.preserves b) hf hg
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add,sub_zero] at h
  have hμ : d.μ (diag ⁅d.A,d.B⁆) = m.value (curvatureAxis H (P.f x) b (Complex.I • b)) x := by
    have h₀ := (a.degree.action.represents (P.f x) b (Complex.I • b) x (mem_chart_source _ _)).2
    rw [coefficients,eval_comp,GeneratorAction.chart_inverse_id,GeneratorAction.chart_inverse_id,
      realPotential,potential_diag,a.degree_moment] at h₀
    exact h₀
  have hθ : ‖e (θbar x (baseBar b))‖ ^ 2 - ‖e (θ.field x b)‖ ^ 2 =
      4 * m.value (thetaCommutator θ θbar (P.f x) b) x :=
    (a.domain.theta_bracket_norm a.conjugate a.equivariant H x b).2
  rw [realMoment,← hθ,h]
  unfold w
  rw [hμ,add_neg_cancel]

include ind corr in
theorem immersed_trace {n : ℕ} (fr : T → Module.Basis (Fin n) ℂ D) (x : T) :
    let C := Frame.sampled (fun y => RelativeJet.op ((J₀) y)) fr
    let N := Frame.normal C (fun y => RelativeJet.tangent ((J₀) y))
    Frame.prime N x - Frame.doublePrime N x =
      contraction (fr x) (fun v w => F.degreeForm θ₀ H₀ (verticalModel g) Ω ζ x v w) := by
  dsimp only
  unfold Frame.prime Frame.doublePrime contraction
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := immersed_prime F a.conjugate g ind corr a.domain a.equivariant x (fr x i)
  rw [a.realMoment_zero,add_zero] at h
  exact h

include ind corr in
theorem lift_trace {n : ℕ} (fr : T → Module.Basis (Fin n) ℂ D) (x : T) :
    let C := Frame.sampled (fun y => RelativeJet.op ((J₁) y)) fr
    Frame.prime C x - Frame.doublePrime C x =
      contraction (fr x) (fun v w => M.degreeForm Ω ζ x v w) := by
  dsimp only
  unfold Frame.prime Frame.doublePrime contraction
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := lift_prime M a.conjugate g ind corr a.domain a.equivariant x (fr x i)
  rw [a.realMoment_zero,add_zero] at h
  exact h

end StableOperators

end NonlinearBKNMorphism.Graphs.Hamiltonian
