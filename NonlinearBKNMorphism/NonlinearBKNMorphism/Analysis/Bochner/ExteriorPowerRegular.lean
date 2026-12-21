import NonlinearBKNMorphism.Analysis.Bochner.ExteriorPowerCharts
import NonlinearBKNMorphism.Analysis.Bochner.ExteriorEvaluation
import NonlinearBKNMorphism.Analysis.Bochner.ExteriorEvaluationPower
import NonlinearBKNMorphism.Analysis.Bochner.ExteriorPairedFrame

/-!
# Regularity of exterior powers in smooth charts

Regularity is deduced by evaluating the original two-form on fixed
coordinate directions. No regularity of unitary frames or of the choice
of coframe is required.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Filter Coupling Coupling.Global
open scoped Manifold Topology ContDiff

section Plot

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

private theorem bilinear_alt (α : Coupling.TwoForm E) :
    (Graphs.Hamiltonian.bilinear α).IsAlt := by
  intro v
  exact α.map_eq_zero_of_eq ![v,v] (i := 0) (j := 1) rfl (by decide)

variable [FiniteDimensional ℝ E]

theorem differentiableAt_chartForm_pow {Ω : Subfibrations.TwoForm E M}
    (hΩ : Subfibrations.SmoothTwo Ω) (c : OpenPartialHomeomorph M E)
    (ci : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target)
    (U : M → ExteriorAlgebra ℝ (Module.Dual ℝ E))
    (he : ∀ s v w, wedgeEval ![v,w] (U s) = val Ω s ![v,w])
    (hU : ∀ s, ∃ (n : ℕ) (l k : Fin n → Module.Dual ℝ E),
      U s = ∑ i, ExteriorAlgebra.ι ℝ (l i) * ExteriorAlgebra.ι ℝ (k i))
    (m : ℕ) (y : E) (hy : y ∈ c.target) :
    DifferentiableAt ℝ (chartForm (2*m) (D E E c.symm)
      (fun z => U (c.symm z) ^ m)) y := by
  let R := D E E c.symm
  have h (a b : E) : DifferentiableAt ℝ
      (fun z => wedgeEval ![R z a, R z b] (U (c.symm z))) y := by
    have hp := (regularity_plot hΩ c.open_target ci).1.contDiffAt
      (c.open_target.mem_nhds hy)
    have hq := (ContinuousAlternatingMap.apply ℝ E ℝ ![a,b]).contDiff.contDiffAt.comp y hp
    apply (hq.differentiableAt (by simp)).congr_of_eventuallyEq
    filter_upwards with z
    change wedgeEval ![R z a, R z b] (U (c.symm z)) = plot Ω c.symm z ![a,b]
    rw [he, plot_eval]
  apply differentiableAt_of_exterior_eval
  intro v
  simp only [chartForm_apply]
  exact differentiableAt_wedgeEval_pow R (U ∘ c.symm) h
    (Filter.Eventually.of_forall fun z => hU (c.symm z)) m v

end Plot

section Power

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]
    {Ω : Subfibrations.TwoForm B S} (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    {n : ℕ} {fr : S → Module.Basis (Fin n) ℂ B} (hu : Unitary Ω fr)
    (b : Module.Basis (Fin (2*n)) ℝ B)

local instance regularPowerRealBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance regularPowerRealDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] in
theorem wedgeEval_exterior (a : Module.Basis (Fin n) ℂ B) (α : Coupling.TwoForm B)
    (v w : B) : wedgeEval ![v,w] (exterior a (fun x y => α ![x,y])) = α ![v,w] := by
  refine wedgeEval_pair_form a (fun i => Complex.I • a i) (dx a) (dy a) ?_
    (Graphs.Hamiltonian.bilinear α) (bilinear_alt α) v w
  intro u
  refine Eq.trans ?_ (a.sum_repr u)
  refine Finset.sum_congr rfl fun i _ => ?_
  let z := a.repr u i
  change z.re • a i + z.im • (Complex.I • a i) = z • a i
  rw [← IsScalarTower.algebraMap_smul ℂ z.re, ← IsScalarTower.algebraMap_smul ℂ z.im]
  change (z.re : ℂ) • a i + (z.im : ℂ) • (Complex.I • a i) = _
  rw [← mul_smul, ← add_smul, Complex.re_add_im]

include hu hΩ in
theorem differentiableAt_chartPenultimate (p : S) (y : B) (hy : y ∈ (chartAt B p).target) :
    DifferentiableAt ℝ (chartPenultimate Ω fr p) y := by
  refine differentiableAt_chartForm_pow hΩ.1 (chartAt B p) contMDiffOn_chart_symm
    (fun s => exterior (fr s) (fun v w => val Ω s ![v,w]))
    (fun s => wedgeEval_exterior (fr s) (val Ω s)) ?_ (n-1) y hy
  intro s
  exact ⟨n,dx (fr s),dy (fr s),exterior_fundamental hu s⟩

include hu hΩ in
/-- A vanishing exterior derivative gives every oriented component
equation in a real coordinate basis. -/
theorem closedPower_of_extDeriv (hn : 0 < n) (hd : ClosedPenultimate Ω fr) :
    ClosedPowerIn b Ω fr :=
  closedPower_of_differentiable hΩ hu b hn (differentiableAt_chartPenultimate hΩ hu) hd

end Power
end NonlinearBKNMorphism.Bochner

open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w}
  {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}

open MeasureTheory Coupling Transgression

open Sections SmoothMorphism
open Bochner (MetricTensor interleave wedgeEval)
open NzLean.DifferentialGeometry.Definition216

namespace SourcePower

open Bochner Filter Coupling.Global Hamiltonian
open NzLean.RelativelyKahlerFibrations.Definition42

variable (H : RealConnection B V P.f)
    (g₁ : FiberwiseKahlerMetric P)
    (h : (x : X) → Hermitian _ ((inducedJ P H).J x))
    {d : ℕ} (b : Module.Basis (Fin d) ℝ (B × V))
    (c : OpenPartialHomeomorph X (B × V))
    (cf : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ c c.source)
    (ci : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ c.symm c.target)

local notation "T" => B × V
local notation "N" => sourceDim B V
local notation "J₀" => TotalJ.J (inducedJ P H)
local notation "g₀" => bundleMetric H g₁ g₁ h
local notation "C₀" => SmoothMorphism.unitaryChart (identity P) g₀ (idHolomorphic P)
local notation "u₀" => SmoothMorphism.unitaryChart_isUnitaryFor (identity P) g₀ (idHolomorphic P)


variable [FiniteDimensional ℝ B]

omit [FiniteDimensional ℝ B] in
theorem wedgeEval_sourceOmega (x : X) (v w : T) :
    wedgeEval ![v,w] ((C₀).sourceOmega g₀ x) = (h x).fundamentalForm v w := by
  have ha : ((h x).fundamentalForm : LinearMap.BilinForm ℝ T).IsAlt := by
    intro a
    change ((h x).form a a).im = 0
    have ht := congrArg Complex.im ((h x).symm a a)
    simp at ht
    linarith
  exact wedgeEval_pair_form (fun i => (show T from (C₀).frame x i))
    (fun i => (show T from (J₀) x ((C₀).frame x i))) ((C₀).firstDual g₀ x)
    ((C₀).secondDual g₀ x) (real_reconstruction H g₁ h x) _ ha v w

include ci in
theorem differentiableAt_chartPenultimate (hΩ : Regular H h)
    (y : T) (hy : y ∈ c.target) : DifferentiableAt ℝ (chartPenultimate H g₁ h c) y := by
  obtain ⟨Ω,hs,he⟩ := hΩ
  refine differentiableAt_chartForm_pow hs c ci ((C₀).sourceOmega g₀)
    (fun x v w => (wedgeEval_sourceOmega H g₁ h x v w).trans (he x v w)) ?_ (N-1) y hy
  intro x
  exact ⟨N,(C₀).firstDual g₀ x,(C₀).secondDual g₀ x,(C₀).sourceOmega_eq u₀ x⟩

/-- Closedness of Ω^(N−1) gives the coefficient equations for any
real basis. The smoothness input concerns Ω alone. -/
theorem closed_of_extDeriv (hn : 0 < N) (hΩ : Regular H h)
    (hd : ClosedPenultimate H g₁ h) : Closed H g₁ h b :=
  closed_of_differentiable H g₁ h b hn hΩ
    (fun c _ ci => differentiableAt_chartPenultimate H g₁ h c ci hΩ) hd

end SourcePower
end NonlinearBKNMorphism.Graphs

