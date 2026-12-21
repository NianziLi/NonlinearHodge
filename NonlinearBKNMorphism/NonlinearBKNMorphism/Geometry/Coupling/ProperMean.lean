import NonlinearBKNMorphism.Geometry.Coupling.ProperCoupling

/-!
# The fiber average of the horizontal block

The correction on the base is the normalized integral of the inducing
form evaluated on two horizontal lifts. The measure is the volume of
the transported relative metric in real coordinates.
-/

noncomputable section
open Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Coupling.Global

open Bochner MetricTensor Graphs.Hamiltonian VectorField MeasureTheory
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]

variable (P : ComplexFiberBundleOver B V X S Y)
    (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)

local instance properMeanBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance properMeanRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance properMeanModelMeasure : MeasurableSpace V := borel V
local instance properMeanFiberMeasure : MeasurableSpace Y := borel Y
local instance properMeanModelBorel : BorelSpace V := ⟨rfl⟩
local instance properMeanFiberBorel : BorelSpace Y := ⟨rfl⟩

local notation "E" => B × V

variable {Ω : Subfibrations.TwoForm (B × V) X} {ζ : Subfibrations.TwoForm B S}
    {M : FiberComoment B V P.f} {C : X → Coupling.TwoForm B}

/-- Evaluate the curvature potential on a fixed pair of tangent vectors
to the base. Its additive constant is fixed by the zero fiber mean. -/
theorem normalized_curvature_mean (hn : FiberNormalized P g H M)
    (hr : M.Represents H C) (s : S) (a b : B) :
    let F := RealFiber.slice P g H s
    Integrable (fun y => C (F.incl y) ![a,b]) F.measure ∧
      (∫ y, C (F.incl y) ![a,b] ∂F.measure) = 0 := by
  let F := RealFiber.slice P g H s
  let c := chartAt B s
  let i := D B B c s
  let A := curvatureAxis H s (i a) (i b)
  have hc := mem_chart_source B s
  have h (x : X) (hx : P.f x = s) := hr s (i a) (i b) x (by rw [hx]; exact hc)
  obtain ⟨x,hx⟩ := P.surjective s
  have hA : FiberComoment.along P.f A s ∈ M.space s := by
    have hm := (h x hx).1
    rw [hx] at hm
    exact hm
  have ha := hn.2 s A hA
  have eq : (fun y => C (F.incl y) ![a,b]) = M.value A ∘ F.incl := by
    funext y
    have e := (h _ (F.projects y)).2
    have d (v : B) : D B B (chartAt B s).symm (chartAt B s s) (i v) = v :=
      chartInverse_forward c contMDiffOn_chart contMDiffOn_chart_symm _ hc v
    rw [coefficients,eval_comp,F.projects] at e
    erw [d a,d b] at e
    exact e
  change Integrable (fun y => C (F.incl y) ![a,b]) F.measure ∧
    (∫ y, C (F.incl y) ![a,b] ∂F.measure) = 0
  rw [eq]
  exact ⟨ha.integrable,ha.zero⟩

theorem proper_correction_average [ConnectedSpace Y]
    (hp : IsProperMap P.f) (hn : FiberNormalized P g H M)
    (hr : M.Represents H C)
    (hd : Ω - couplingTwo g H C = Subfibrations.pullTwo E P.f ζ)
    (s : S) (a b : B) :
    let F := RealFiber.slice P g H s
    val ζ s ![a,b] = F.volume⁻¹ *
      ∫ y, val Ω (F.incl y) ![H.lift (F.incl y) a,H.lift (F.incl y) b] ∂F.measure := by
  let F := RealFiber.slice P g H s
  have : CompactSpace Y := RealFiber.compact P hp s
  have := F.finite
  have hm := normalized_curvature_mean P g H hn hr s a b
  have e (y : Y) : val Ω (F.incl y) ![H.lift (F.incl y) a,H.lift (F.incl y) b] =
      val ζ s ![a,b] - C (F.incl y) ![a,b] := by
    let x := F.incl y
    have e₁ := congrArg (fun η : Subfibrations.TwoForm E X =>
      val η x ![H.lift x a,H.lift x b]) hd
    change val Ω x ![H.lift x a,H.lift x b] -
      val (couplingTwo g H C) x ![H.lift x a,H.lift x b] =
      val (Subfibrations.pullTwo E P.f ζ) x ![H.lift x a,H.lift x b] at e₁
    erw [couplingTwo_horizontal,val_pull,
      show D E B P.f x (H.lift x a) = a from H.right x a,
      show D E B P.f x (H.lift x b) = b from H.right x b,
      show P.f x = s from F.projects y,sub_neg_eq_add] at e₁
    exact eq_sub_of_add_eq e₁
  change val ζ s ![a,b] = F.volume⁻¹ *
    ∫ y, val Ω (F.incl y) ![H.lift (F.incl y) a,H.lift (F.incl y) b] ∂F.measure
  have hi : Integrable (fun y => C (F.incl y) ![a,b]) F.measure := hm.1
  rw [show (fun y => val Ω (F.incl y) ![H.lift (F.incl y) a,H.lift (F.incl y) b]) =
    (fun y => val ζ s ![a,b] - C (F.incl y) ![a,b]) from funext e,
    integral_sub (integrable_const _) hi,hm.2,sub_zero,integral_const,smul_eq_mul]
  exact (inv_mul_cancel_left₀ F.volume_pos.ne' _).symm

end NonlinearBKNMorphism.Coupling.Global
