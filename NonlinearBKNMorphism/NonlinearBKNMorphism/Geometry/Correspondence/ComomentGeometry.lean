import NonlinearBKNMorphism.Geometry.Correspondence.IntrinsicCurvatures
import NonlinearBKNMorphism.Geometry.Correspondence.IntrinsicRelativeAtlas
import NonlinearBKNMorphism.Geometry.Correspondence.ComomentCriteria

/-!
# Hamiltonian operators on a complex fiber bundle

The input fields live on the original total space. Relative brackets give
holomorphic coefficients in saturated product charts constructed from
the vertical complex structure. No almost complex structure on the total
space is assumed integrable. A proper projection admits a canonical
mean-zero comoment.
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

universe u v w z l k p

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

local instance operatorBundleRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance operatorBundleReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local instance operatorBundleV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance operatorMeasV : MeasurableSpace V := borel V
local instance operatorMeasY : MeasurableSpace Y := borel Y
local instance operatorBorelV : BorelSpace V := ⟨rfl⟩
local instance operatorBorelY : BorelSpace Y := ⟨rfl⟩

open Subfibrations NonlinearBKNMorphism.Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232

set_option maxHeartbeats 900000

/-- The two quotient lifts and the (real) generators are relatively
holomorphic. The connection and the Higgs field may have curvature. -/
structure RelativePair (H : RealConnection B V P.f)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x) : Prop where
  hpartial : RelativeLift (RealConnection.quotientPartial P H)
  hdbar : Lifting (RealConnection.quotientDbar P H)
  conjugate : SmoothConjugateField P θbar
  generators : AdaptedCoordinates.GeneratorHolomorphic P θ θbar

/-- Hamiltonian assumptions before testing membership of the curvature.
The domain may be a Lie subalgebra of the Hamiltonian fields. -/
structure ComomentGeometry (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (m : FiberComoment B V P.f) (Ω : Subfibrations.TwoForm (B × V) X) : Prop
    extends RelativePair H θ θbar where
  domain : FiberDomain θ θbar m
  vertical : RelativeLaw g m
  parallel : m.Parallel H
  equivariant : Equivariant g m
  induces : Induces g H (fun y => bilinear (Global.val Ω y))
  smooth : SmoothTwo Ω
  closed : ClosedTwo Ω

/-- The correction expressed using the original connection and comoment. -/
def BaseCorrection (H : RealConnection B V P.f) (m : FiberComoment B V P.f)
    (Ω : Subfibrations.TwoForm (B × V) X) (ζ : Subfibrations.TwoForm B S) : Prop :=
  ∀ x a b, Ω x ![H.lift x a,H.lift x b] + m.value (curvatureAxis H (P.f x) a b) x =
    ζ (P.f x) ![a,b]

theorem SectionAction.corrected_iff
    (d : SectionAction.{u,v,w,z,v} g H θ θbar m V) (ζ : Subfibrations.TwoForm B S) :
    Corrected d.presentation Ω ζ ↔ BaseCorrection (P := P) H m Ω ζ := by
  have e (s : S) (a : B) : D B B (chartAt B s).symm (chartAt B s s) a = a := by
    have h := GeometricData.center_axis s a
    rw [show axisCoord s a = a from
      DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓘(ℝ,B)) (x := s)) a] at h
    exact h
  have val (x : X) (a b : B) : realPotential d.presentation x ![a,b] =
      m.value (curvatureAxis H (P.f x) a b) x := by
    have h := (d.action.represents (P.f x) a b x (mem_chart_source B (P.f x))).2
    rw [coefficients,eval_comp,e,e] at h
    exact h
  simp only [Corrected,BaseCorrection,val]

namespace ComomentGeometry
variable [ConnectedSpace Y]
    (d : ComomentGeometry g H θ θbar m Ω)

def axes : Σ (U : X → Opens (B × V)) (ι : X → Type v),
    (x : X) → HolomorphicAxes H θ θbar m x (U x) (ι x) := by
  let e := adapted_of_bundle P H
  let U := e.choose
  let ι := e.choose_spec.choose
  let q := Classical.choice e.choose_spec.choose_spec
  exact ⟨U,ι,fun x => ⟨q x,(q x).relative_of_quotients d.hpartial d.hdbar,
    (q x).relative_generators d.conjugate d.generators,
    d.domain.admissible H d.conjugate _⟩⟩

def action (hd : CurvatureInDomain H m) : SectionAction.{u,v,w,z,v} g H θ θbar m V :=
  SectionAction.of_axes d.axes.2.2 d.parallel d.equivariant hd

def unified (hf : Linearization.RealChart.Flat (totalConnection P H θ θbar d.conjugate))
    (h : PseudoFlat H θ) : UnifiedCharts.{u,v,w,z,v} g H θ θbar V :=
  UnifiedCharts.of_operators d.axes.2.2 d.parallel d.equivariant d.vertical
    (RestrictedMetric.preserves_of_closed P Ω d.smooth d.closed d.induces)
    (fun x => (d.axes.2.2 x).harmonic_of_curvatures hf h)

theorem unified_moment (hf : Linearization.RealChart.Flat (totalConnection P H θ θbar d.conjugate))
    (h : PseudoFlat H θ) : (d.unified hf h).moment = m := by
  unfold unified UnifiedCharts.of_operators
  split <;> rfl

variable (hp : IsProperMap P.f) (rel : RelativePair H θ θbar)
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (ho : SmoothTwo Ω) (hc : ClosedTwo Ω)
    (hm : ∀ s b, FiberComoment.along P.f (realField θ θbar b) s ∈
      (RealFiber.slice P g H s).hamiltonians)

include rel hm in
theorem proper : ComomentGeometry g H θ θbar (ProperAxes.moment hp ind ho hc) Ω := by
  obtain ⟨hl,ha,he,_⟩ := ProperAxes.laws hp ind ho hc
  refine ⟨rel,?_,hl,ha,he,ind,ho,hc⟩
  intro s b
  rw [(ProperAxes.moment_normalized hp ind ho hc).1]
  exact hm s b

end ComomentGeometry
end NonlinearBKNMorphism.Graphs.Hamiltonian
