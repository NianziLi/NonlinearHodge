import NonlinearBKNMorphism.Geometry.Correspondence.MomentAxis
import NonlinearBKNMorphism.Geometry.Coupling.MomentBracket

/-!
# Regularity and curvature of the Hamiltonian difference field

The real covariant derivative has smooth coefficients on every
fixed fiber. For a relatively holomorphic action its comoment on a
complex line is precisely the difference of the pseudocurvature
comoments.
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

local instance momentCurvBundleRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance momentCurvBundleReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local instance momentCurvBundleV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance momentCurvMeasV : MeasurableSpace V := borel V
local instance momentCurvMeasY : MeasurableSpace Y := borel Y
local instance momentCurvBorelV : BorelSpace V := ⟨rfl⟩
local instance momentCurvBorelY : BorelSpace Y := ⟨rfl⟩

open Subfibrations NonlinearBKNMorphism.Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232

set_option maxHeartbeats 900000


open SmoothMorphism Transgression

variable (hm : FiberDomain θ θbar m)
    (hl : RelativeLaw g m) (hp : m.Parallel H)

include hm hl hp in
theorem kBracket_smooth (hs : SmoothConjugateField P θbar)
    (s : S) (a b : B) (x : X) (hx : P.f x ∈ (chartAt B s).source) :
    ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,ℝ) ∞ (m.value (kBracket H θ θbar s a b)) x := by
  have ha := hm.kAxis_admissible H hs s b
  have hg := (hl s _ ha x hx).1
  have h := smooth_action_at (T := horizontalAxis H s a) hg
    (horizontal_smooth (P := P) (K := H) hx a)
  apply h.congr_of_eventuallyEq
  filter_upwards [(P.smooth x).continuousAt.eventually
    ((chartAt B s).open_source.eventually_mem hx)] with y hy
  exact (hp s a _ ha y hy).2.symm

namespace GeneratorAction

variable (a : GeneratorAction g H θ θbar m)

local notation "c₀" => a.presentation

theorem chart_moment_axis (s : S) (b : B) :
    (fun y => inChart c₀ (chartAt B s) y b) = m.value (kAxis θ θbar s b) := by
  funext y
  rw [along_kAxis,(kField_moment a.presentation a.action y _).2]
  rfl

include hm hl hp in
theorem covariant_difference (x : X) (b : B) :
    kCovariant H θ θbar m x b (Complex.I • b) = a.difference x b := by
  let s := P.f x
  let i := Complex.I • b
  let e := verticalModel g x
  have par := a.action.localParallel a.conjugate (hl.canonical H) hp (connectionTwo_induces g H)
  obtain ⟨δ,tx,ty⟩ := (par x).tests (mem_chart_source _ _) contMDiffOn_chart contMDiffOn_chart_symm
    a.conjugate e b b i (chart_inverse_id _ _) (chart_inverse_id _ _)
  have hor (u v : B) :
      m.value (kBracket H θ θbar s u v) x =
        mvfderiv 𝓘(ℝ,B × V) (fun y => inChart c₀ (chartAt B s) y v) x
          (((shiftedHorizontal P H θ θbar a.conjugate).unshift
            (inducedJ P H) (realHiggs P θ)).lift x u) := by
    rw [a.chart_moment_axis,shifted_unshift]
    have h := (hp s u _ (hm.kAxis_admissible H a.conjugate s v) x
      (mem_chart_source B s)).2
    change D (B × V) ℝ _ x (H.lift x (baseAxis s u s)) = _ at h
    rw [baseAxis,chart_inverse_id] at h
    exact h.symm
  rw [kCovariant,hor b i,hor i b,tx.parallel,ty.parallel,add_sub_add_right_eq_sub,a.difference_eq]
  exact comoment_difference (BundleDirection.inModel (Presentation.direction (c₀ x) b) e)

end GeneratorAction
end NonlinearBKNMorphism.Graphs.Hamiltonian
