import NonlinearBKNMorphism.Analysis.Bochner.ExteriorDifferential
import NonlinearBKNMorphism.Analysis.Bochner.ExteriorCoordinatePair
import NonlinearBKNMorphism.Geometry.Correspondence.ClosedPowerSection
import NonlinearBKNMorphism.Geometry.Correspondence.SourcePower
import Batteries.Tactic.OpenPrivate

/-!
# The exterior derivative of the penultimate Hermitian power

The local representatives are continuous alternating maps obtained by
evaluating exterior powers on the inverse chart differential. Their
ordinary exterior derivative gives the component equations used by the
balanced atlas, on the base and on the real source.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Bundle Filter Matrix Set MeasureTheory TopologicalSpace Coupling Coupling.Global
open scoped Manifold Topology ContDiff

section RealCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ E) (c : OpenPartialHomeomorph M E)

/-- Constant coordinate one-forms transferred to the original tangent space. -/
def chartDual (z : E) (i : Fin d) : Module.Dual ℝ E :=
  (b.coord i).comp (D E E c (c.symm z)).toLinearMap

theorem chartDual_apply
    (cf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c c.source)
    (ci : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target)
    (y : E) (hy : y ∈ c.target) (i j : Fin d) :
    chartDual b c y i (D E E c.symm y (b j)) = if i = j then 1 else 0 := by
  have he := Graphs.Hamiltonian.chart_inverse c _ (c.map_target hy) cf ci (b j)
  rw [c.right_inv hy] at he
  change b.coord i (D E E c (c.symm y) (D E E c.symm y (b j))) = _
  rw [he]
  simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]

end RealCoordinates

section Power

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]
    {Ω : Subfibrations.TwoForm B S} (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    {n : ℕ} {fr : S → Module.Basis (Fin n) ℂ B} (hu : Unitary Ω fr)
    (b : Module.Basis (Fin (2*n)) ℝ B)

local instance exteriorRealBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance exteriorRealDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

open private back_eq invertible from NonlinearBKNMorphism.Analysis.Bochner.KahlerBalance

/-- The form Ω^(n−1) in a base chart. -/
def chartPenultimate (Ω : Subfibrations.TwoForm B S)
    (fr : S → Module.Basis (Fin n) ℂ B) (p : S) :=
  let c := chartAt B p
  chartForm (2*(n-1)) (D B B c.symm) (fun z =>
    exterior (fr (c.symm z)) (fun v w => val Ω (c.symm z) ![v,w]) ^ (n-1))

/-- Vanishing of the exterior derivative in the base charts. -/
def ClosedPenultimate (Ω : Subfibrations.TwoForm B S)
    (fr : S → Module.Basis (Fin n) ℂ B) : Prop :=
  ∀ p y, y ∈ (chartAt B p).target → extDeriv (chartPenultimate Ω fr p) y = 0

include hu hΩ in
theorem closedPower_of_differentiable (hn : 0 < n)
    (ha : ∀ p y, y ∈ (chartAt B p).target →
      DifferentiableAt ℝ (chartPenultimate Ω fr p) y)
    (hd : ClosedPenultimate Ω fr) : ClosedPowerIn b Ω fr := by
  intro p y hy j
  let c := chartAt B p
  let R := D B B c.symm
  let U := fun z => exterior (fr (c.symm z)) (fun v w => val Ω (c.symm z) ![v,w]) ^ (n-1)
  let vol := fun z => wedgeEval (chartVectors b p (c.symm z)) (omegaTop Ω fr (c.symm z))
  have hr (z : B) (hz : z ∈ c.target) : chartVectors b p (c.symm z) = R z ∘ b := by
    have he := back_eq p _ (c.map_target hz)
    rw [c.right_inv hz] at he
    exact funext fun i => DFunLike.congr_fun he (b i)
  refine chartForm_closed (k := 2*(n-1)) (by omega) b R U (chartDual b c) vol
    (powerComponent b Ω fr p) ?_ ?_ ?_ ?_ ?_ (ha p y hy) (hd p y hy) j
  · filter_upwards [c.open_target.mem_nhds hy] with z hz
    exact chartDual_apply b c contMDiffOn_chart contMDiffOn_chart_symm z hz
  · filter_upwards [c.open_target.mem_nhds hy] with z hz
    unfold vol
    rw [← abs_pos, wedge_density hΩ hu]
    exact (baseMetric Ω hΩ).density_pos b n p _ (c.map_target hz)
  · filter_upwards [c.open_target.mem_nhds hy] with z hz
    intro i k
    have he : exterior (fr (c.symm z)) (coordinatePair b p (c.symm z) i k) =
        ExteriorAlgebra.ι ℝ (chartDual b c z i) * ExteriorAlgebra.ι ℝ (chartDual b c z k) :=
      exterior_covectors _ (chartDual b c z i) (chartDual b c z k)
    unfold powerComponent
    dsimp only
    rw [he, ← hr z hz]
  · exact fun i k => (powerComponent_smooth hΩ hu b hn p y hy i k).continuousAt
  · exact power_nonzero (A := (baseMetric Ω hΩ).skewMatrix b p) (c := (n.factorial : ℝ))
      (a := (n : ℝ)) _ (by omega) (by positivity)
      (invertible (baseMetric Ω hΩ) b (fr := fr) hu p y hy)
      (weighted_eq_power hΩ hu b hn p y hy)

end Power
end NonlinearBKNMorphism.Bochner

open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs



universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}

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

/-- The form Ω^(N−1) in a smooth real chart, with Ω from the original
almost Hermitian source. -/
def chartPenultimate :=
  chartForm (2*(N-1)) (D T T c.symm) (fun z => (C₀).sourceOmega g₀ (c.symm z) ^ (N-1))

/-- Vanishing of the exterior derivative in smooth real coordinates. -/
def ClosedPenultimate : Prop :=
  ∀ c : OpenPartialHomeomorph X T,
    ContMDiffOn 𝓘(ℝ,T) 𝓘(ℝ,T) ∞ c c.source →
    ContMDiffOn 𝓘(ℝ,T) 𝓘(ℝ,T) ∞ c.symm c.target →
    ∀ y ∈ c.target, extDeriv (chartPenultimate H g₁ h c) y = 0

omit [FiniteDimensional ℝ B] in
theorem real_reconstruction (x : X) (v : T) :
    ∑ i, ((C₀).firstDual g₀ x i v • (show T from (C₀).frame x i) +
      (C₀).secondDual g₀ x i v • (show T from (J₀) x ((C₀).frame x i))) = v := by
  simpa only [Fintype.sum_sum_type, Finset.sum_add_distrib, GraphChart.realFrame,
    Sum.elim_inl, Sum.elim_inr, Function.comp_apply] using! (C₀).real_expansion u₀ x v

omit [FiniteDimensional ℝ B] in
theorem coordinate_exterior (z : T) (i j : Fin d) :
    (C₀).sourceExterior g₀ (c.symm z) (coordinatePair b c (c.symm z) i j) =
      ExteriorAlgebra.ι ℝ (chartDual b c z i) * ExteriorAlgebra.ι ℝ (chartDual b c z j) :=
  exterior_coordinate_pair (fun k => (show T from (C₀).frame (c.symm z) k))
    (fun k => (show T from (J₀) (c.symm z) ((C₀).frame (c.symm z) k)))
    ((C₀).firstDual g₀ (c.symm z)) ((C₀).secondDual g₀ (c.symm z))
    (real_reconstruction H g₁ h (c.symm z)) (chartDual b c z i) (chartDual b c z j)

theorem closed_of_differentiable (hn : 0 < N) (hΩ : Regular H h)
    (ha : ∀ c : OpenPartialHomeomorph X T,
      ContMDiffOn 𝓘(ℝ,T) 𝓘(ℝ,T) ∞ c c.source →
      ContMDiffOn 𝓘(ℝ,T) 𝓘(ℝ,T) ∞ c.symm c.target →
      ∀ y ∈ c.target, DifferentiableAt ℝ (chartPenultimate H g₁ h c) y)
    (hd : ClosedPenultimate H g₁ h) : Closed H g₁ h b := by
  intro c cf ci y hy j
  let R := D T T c.symm
  let A := fun z => (C₀).sourceOmega g₀ (c.symm z) ^ (N-1)
  let vol := fun z => wedgeEval (R z ∘ b) ((C₀).sourceTop g₀ (c.symm z))
  have hd' : d = 2 * N := by
    have eq := Module.finrank_eq_card_basis b
    rw [Fintype.card_fin] at eq
    rw [← eq, Module.finrank_prod]
    exact (C₀).real_dimension ⟨g₀,u₀⟩ (c.symm y)
  refine chartForm_closed (k := 2*(N-1)) (by omega) b R A (chartDual b c) vol
    (powerComponent H g₁ h b c) ?_ ?_ ?_ ?_ ?_ (ha c cf ci y hy) (hd c cf ci y hy) j
  · filter_upwards [c.open_target.mem_nhds hy] with z hz
    exact chartDual_apply b c cf ci z hz
  · filter_upwards [c.open_target.mem_nhds hy] with z hz
    have ht := top_density H g₁ h b c (c.symm z)
    rw [c.right_inv hz] at ht
    exact abs_pos.mp (ht.symm ▸ density_pos H g₁ h b c cf ci _ (c.map_target hz))
  · filter_upwards with z
    intro i k
    unfold powerComponent
    dsimp only
    rw [coordinate_exterior H g₁ h b c z i k]
    rfl
  · exact fun i k => (powerComponent_smooth H g₁ h b c cf ci hn hΩ i k y hy).continuousAt
  · exact power_nonzero (A := skew H h b c) (c := ((N).factorial : ℝ))
      (a := (N : ℝ)) _ (by omega) (by positivity)
      (nonsingular H g₁ h b c cf ci y hy)
      (column_eq_power H g₁ h b c cf ci hn y hy)

end SourcePower
end NonlinearBKNMorphism.Graphs

