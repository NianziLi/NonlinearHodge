import NonlinearBKNMorphism.Analysis.Bochner.ExteriorPowerRegular
import NonlinearBKNMorphism.Analysis.Bochner.ExteriorIntrinsic

/-!
# Closed exterior powers on smooth plots

Closedness is tested on smooth Euclidean plots, just as for two-forms.
The test extends to arbitrary finite-dimensional real parameter spaces
and is equivalent to testing only the inverse charts of a smooth atlas.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Filter Set Coupling Coupling.Global Graphs.Hamiltonian
open scoped Manifold Topology ContDiff

variable {E C B M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace M] [ChartedSpace E M]
    {Ω : Subfibrations.TwoForm E M} {m : ℕ}

/-- Pull the two-form back along a plot, then take the exterior power. -/
def powerPlot (Ω : Subfibrations.TwoForm E M) (m : ℕ) (p : C → M) (x : C) :
    C [⋀^Fin (2*m)]→L[ℝ] ℝ := exteriorPower m (plot Ω p x)

/-- Vanishing of d(Ω^m), using the same family of plots as for Ω. -/
def ClosedPowerOn (Ω : Subfibrations.TwoForm E M) (m : ℕ) : Prop :=
  ∀ {n : ℕ} (p : (Fin n → ℝ) → M) (U : Set (Fin n → ℝ)), IsOpen U →
    ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ,E) ∞ p U →
    ∀ x ∈ U, extDeriv (powerPlot Ω m p) x = 0

/-- Exterior powers commute with pullback by a fixed real linear map. -/
theorem exteriorPower_comp (m : ℕ) (α : Coupling.TwoForm C) (L : B →L[ℝ] C) :
    exteriorPower m (α.compContinuousLinearMap L) =
      (exteriorPower m α).compContinuousLinearMap L := by
  refine exteriorPower_eq _ L (degreeTwo α) ?_ (degreeTwo_pairs α) m
  intro v w
  rw [degreeTwo_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem differentiableAt_powerPlot (hΩ : Subfibrations.SmoothTwo Ω) (m : ℕ)
    {p : C → M} {U : Set C} (ho : IsOpen U)
    (hp : ContMDiffOn 𝓘(ℝ,C) 𝓘(ℝ,E) ∞ p U) (x : C) (hx : x ∈ U) :
    DifferentiableAt ℝ (powerPlot Ω m p) x := by
  let A := fun y => degreeTwo (plot Ω p y)
  have hs := (regularity_plot hΩ ho hp).1.contDiffAt (ho.mem_nhds hx)
  have h (a b : C) : DifferentiableAt ℝ (fun y => wedgeEval ![a,b] (A y)) x := by
    simp only [A, degreeTwo_apply]
    exact ((ContinuousAlternatingMap.apply ℝ C ℝ ![a,b]).contDiff.contDiffAt.comp x
      hs).differentiableAt (by simp)
  apply differentiableAt_of_exterior_eval
  intro v
  simp only [powerPlot, exteriorPower_apply]
  exact differentiableAt_wedgeEval_pow (fun _ => ContinuousLinearMap.id ℝ C)
    A h (Eventually.of_forall fun y => degreeTwo_pairs (plot Ω p y)) m v

/-- Euclidean tests suffice for all finite-dimensional real plots. -/
theorem ClosedPowerOn.plot (hd : ClosedPowerOn Ω m)
    (hΩ : Subfibrations.SmoothTwo Ω) {p : C → M} {U : Set C} (ho : IsOpen U)
    (hp : ContMDiffOn 𝓘(ℝ,C) 𝓘(ℝ,E) ∞ p U) (x : C) (hx : x ∈ U) :
    extDeriv (powerPlot Ω m p) x = 0 := by
  let n := Module.finrank ℝ C
  let e : C ≃L[ℝ] (Fin n → ℝ) := (Module.finBasis ℝ C).equivFun.toContinuousLinearEquiv
  let q := p ∘ e.symm
  let W := e.symm ⁻¹' U
  have hw : IsOpen W := ho.preimage e.symm.continuous
  have hq : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ,E) ∞ q W :=
    hp.comp e.symm.contDiff.contMDiff.contMDiffOn (fun _ hz => hz)
  have he : MapsTo e U W := fun z hz => by simpa [W] using hz
  have eq : EqOn (powerPlot Ω m p)
      (fun z => (powerPlot Ω m q (e z)).compContinuousLinearMap e.toContinuousLinearMap) U := by
    intro z hz
    have d := plot_comp Ω ((hq.contMDiffAt (hw.mem_nhds (he hz))).mdifferentiableAt
      (by simp)) (e.differentiable z)
    rw [show (q ∘ e) = p by funext t; simp [q], e.fderiv] at d
    unfold powerPlot
    rw [d, exteriorPower_comp]
  have g := extDeriv_pullback (differentiableAt_powerPlot hΩ m hw hq _ (he hx))
    (e.contDiff.contDiffAt (x := x)) le_rfl
  simp only [e.fderiv, hd q W hw hq _ (he hx)] at g
  rw [(eq.eventuallyEq_of_mem (ho.mem_nhds hx)).extDeriv_eq]
  exact g.trans (ContinuousAlternatingMap.ext fun _ => rfl)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ C] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem plot_in_chart {p : C → M} (c : OpenPartialHomeomorph M E)
    (cf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c c.source)
    (ci : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target)
    {z : C} (hz : p z ∈ c.source) (hp : ContMDiffAt 𝓘(ℝ,C) 𝓘(ℝ,E) ∞ p z) :
    plot Ω p z = (plot Ω c.symm (c (p z))).compContinuousLinearMap
      (fderiv ℝ (c ∘ p) z) := by
  have he : fderiv ℝ (c ∘ p) z = (D E E c (p z)).comp (D C E p z) := by
    have h := mfderiv_comp z
      ((cf.contMDiffAt (c.open_source.mem_nhds hz)).mdifferentiableAt (by simp))
      (hp.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    exact h
  have ha := anchor_at c (p z) hz cf ci
  unfold anchor at ha
  rw [he]
  unfold plot
  rw [c.left_inv hz]
  ext v
  change val Ω (p z) (D C E p z ∘ v) =
    val Ω (p z) ((D E E c.symm (c (p z))).comp (D E E c (p z)) ∘ (D C E p z ∘ v))
  rw [ha]
  rfl

/-- On a smooth manifold it suffices to check the distinguished charts. -/
theorem closedPowerOn_iff_charts (hΩ : Subfibrations.SmoothTwo Ω) (m : ℕ) :
    ClosedPowerOn Ω m ↔ ∀ s y, y ∈ (chartAt E s).target →
      extDeriv (powerPlot Ω m (chartAt E s).symm) y = 0 := by
  refine ⟨fun hd s => hd.plot hΩ (chartAt E s).open_target contMDiffOn_chart_symm, ?_⟩
  intro hd n p U ho hp x hx
  let c := chartAt E (p x)
  let q := c ∘ p
  have hc : p x ∈ c.source := mem_chart_source _ _
  have cf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c c.source := contMDiffOn_chart
  have ci : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hq : ContDiffAt ℝ ∞ q x :=
    ((cf.contMDiffAt (c.open_source.mem_nhds hc)).comp x
      (hp.contMDiffAt (ho.mem_nhds hx))).contDiffAt
  have eq : powerPlot Ω m p =ᶠ[𝓝 x] fun z =>
      (powerPlot Ω m c.symm (q z)).compContinuousLinearMap (fderiv ℝ q z) := by
    filter_upwards [ho.mem_nhds hx, (hp.contMDiffAt (ho.mem_nhds hx)).continuousAt
      (c.open_source.mem_nhds hc)] with z hz hc'
    unfold powerPlot
    rw [plot_in_chart c cf ci hc' (hp.contMDiffAt (ho.mem_nhds hz)), exteriorPower_comp]
    rfl
  have g := extDeriv_pullback
    (differentiableAt_powerPlot hΩ m c.open_target ci (q x) (c.map_source hc))
    hq (by simp)
  have hz : extDeriv (powerPlot Ω m c.symm) (q x) = 0 := hd (p x) _ (c.map_source hc)
  rw [eq.extDeriv_eq, g, hz]
  exact ContinuousAlternatingMap.ext fun _ => rfl

end NonlinearBKNMorphism.Bochner

namespace NonlinearBKNMorphism.Bochner

open Coupling Coupling.Global
open scoped Manifold Topology ContDiff

section Power

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]
    {Ω : Subfibrations.TwoForm B S} (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    {n : ℕ} {fr : S → Module.Basis (Fin n) ℂ B} (hu : Unitary Ω fr)
    (b : Module.Basis (Fin (2*n)) ℝ B)

local instance plotPowerRealBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance plotPowerRealDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B


omit [IsManifold 𝓘(ℂ,B) 1 S] in
include hu in
theorem chartPenultimate_eq_plot (p : S) :
    chartPenultimate Ω fr p = powerPlot Ω (n-1) (chartAt B p).symm := by
  funext y
  let q := (chartAt B p).symm
  symm
  refine exteriorPower_eq (plot Ω q y) (D B B q y)
    (exterior (fr (q y)) (fun v w => val Ω (q y) ![v,w])) ?_
    ⟨n,dx (fr (q y)),dy (fr (q y)),exterior_fundamental hu (q y)⟩ (n-1)
  intro v w
  rw [wedgeEval_exterior, plot_eval]

include hu hΩ in
theorem closedPenultimate_iff_plots :
    ClosedPenultimate Ω fr ↔ ClosedPowerOn Ω (n-1) := by
  rw [closedPowerOn_iff_charts hΩ.1]
  unfold ClosedPenultimate
  simp only [chartPenultimate_eq_plot hu]

include hu hΩ in
theorem closedPower_of_plots (hn : 0 < n) (hd : ClosedPowerOn Ω (n-1)) :
    ClosedPowerIn b Ω fr :=
  closedPower_of_extDeriv hΩ hu b hn ((closedPenultimate_iff_plots hΩ hu).mpr hd)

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


/-- The original fundamental two-form of the almost Hermitian source. -/
def fundamental : Subfibrations.TwoForm T X :=
  fun x => alternating («T» := T) ((h x).fundamentalForm : LinearMap.BilinForm ℝ T) (by
    intro a
    change ((h x).form a a).im = 0
    have ht := congrArg Complex.im ((h x).symm a a)
    simp at ht
    linarith)

theorem fundamental_apply (x : X) (v w : T) :
    val (fundamental H h) x ![v,w] = (h x).fundamentalForm v w := rfl

theorem regular_iff_smooth :
    Regular H h ↔ Subfibrations.SmoothTwo (fundamental H h) := by
  constructor
  · rintro ⟨Ω,hs,he⟩
    have h' : fundamental H h = Ω := by
      funext x
      exact two_ext (he x)
    rwa [h']
  · exact fun hs => ⟨_,hs,fun _ _ _ => rfl⟩

theorem chartPenultimate_eq_plot :
    chartPenultimate H g₁ h c = powerPlot (fundamental H h) (N-1) c.symm := by
  funext y
  symm
  refine exteriorPower_eq (plot (fundamental H h) c.symm y) (D T T c.symm y)
    ((C₀).sourceOmega g₀ (c.symm y)) ?_
    ⟨N,(C₀).firstDual g₀ (c.symm y),(C₀).secondDual g₀ (c.symm y),
      (C₀).sourceOmega_eq u₀ (c.symm y)⟩ (N-1)
  intro v w
  rw [wedgeEval_sourceOmega, plot_eval, fundamental_apply]

theorem closedPenultimate_iff_plots (hΩ : Regular H h) :
    ClosedPenultimate H g₁ h ↔ ClosedPowerOn (fundamental H h) (N-1) := by
  have hs : Subfibrations.SmoothTwo (fundamental H h) := (regular_iff_smooth H h).mp hΩ
  constructor
  · intro hd
    apply (closedPowerOn_iff_charts hs _).mpr
    intro s y hy
    rw [← chartPenultimate_eq_plot H g₁ h]
    exact hd _ contMDiffOn_chart contMDiffOn_chart_symm _ hy
  · intro hd c _ ci y hy
    rw [chartPenultimate_eq_plot]
    exact hd.plot hs c.open_target ci y hy

/-- The degree and closedness input involves only the source metric and
its almost complex structure. In particular the unitary frames, chart
basis, and fiber metric do not occur in the closedness hypothesis. -/
theorem closed_of_plots (hn : 0 < N) (hΩ : Regular H h)
    (hd : ClosedPowerOn (fundamental H h) (N-1)) : Closed H g₁ h b :=
  closed_of_extDeriv H g₁ h b hn hΩ ((closedPenultimate_iff_plots H g₁ h hΩ).mpr hd)

end SourcePower
end NonlinearBKNMorphism.Graphs

