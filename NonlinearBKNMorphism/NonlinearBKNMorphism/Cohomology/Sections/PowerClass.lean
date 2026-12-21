import NonlinearBKNMorphism.Cohomology.Sections.PowerPairing
import NonlinearBKNMorphism.Cohomology.Sections.TwoLeibniz
import NonlinearBKNMorphism.Cohomology.Sections.ExactDegree

/-!
# De Rham invariance for the base power

A single global primitive witnesses the difference of the two
penultimate powers. Its product with any smooth closed two-form is
a primitive for the difference of the top products. Comparing the
volume measures then yields equality of the two exterior degrees.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Filter Set MeasureTheory Coupling Coupling.Global
open scoped Manifold ContDiff Topology

section BaseClass

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]
    {Ω Ψ : Subfibrations.TwoForm B S}
    (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (hΨ : Subfibrations.Hermitian (baseComplex B S) Ψ)
    {n : ℕ} {fr : S → Module.Basis (Fin n) ℂ B} (hu : Unitary Ω fr)
    (b : Module.Basis (Fin (2*n)) ℝ B)

local instance powerClassRealBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance powerClassRealDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B


/-- An exact change of the m-th powers, tested in base coordinates.
For m = 0 both powers are the constant one. -/
def ExactPowerChange (Ω Ψ : Subfibrations.TwoForm B S) : ℕ → Prop
  | 0 => True
  | m+1 => ∃ σ : S → B [⋀^Fin (2*m+1)]→L[ℝ] ℝ,
    ∀ p y, y ∈ (chartAt B p).target → ContDiffAt ℝ ∞ (fieldIn σ p) y ∧
      extDeriv (fieldIn σ p) y =
        powerPlot Ω (m+1) (chartAt B p).symm y - powerPlot Ψ (m+1) (chartAt B p).symm y

/-- Equality of the de Rham classes of the two closed powers. -/
def SamePowerClass (Ω Ψ : Subfibrations.TwoForm B S) (m : ℕ) : Prop :=
  ClosedPowerOn Ω m ∧ ClosedPowerOn Ψ m ∧ ExactPowerChange Ω Ψ m

variable {α : Subfibrations.TwoForm B S}
    (hs : Subfibrations.SmoothTwo α) (hc : Subfibrations.ClosedTwo α)

private theorem wedge_sub {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {k : ℕ} (a : Coupling.TwoForm T) (r s : T [⋀^Fin k]→L[ℝ] ℝ) :
    twoWedge a (r - s) = twoWedge a r - twoWedge a s := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [twoWedge_apply, ContinuousAlternatingMap.sub_apply, mul_sub,
    Finset.sum_sub_distrib]

include hs hc in
/-- The product of a closed two-form and a primitive of the difference
of the powers is a primitive of the difference of the top products. -/
theorem ExactPowerChange.wedge (m : ℕ) (h : ExactPowerChange Ω Ψ m) :
    ∃ τ : S → B [⋀^Fin (2*m+1)]→L[ℝ] ℝ,
      ∀ p y, y ∈ (chartAt B p).target → ContDiffAt ℝ 1 (fieldIn τ p) y ∧
        extDeriv (fieldIn τ p) y =
          twoWedge (plot α (chartAt B p).symm y) (powerPlot Ω m (chartAt B p).symm y) -
          twoWedge (plot α (chartAt B p).symm y) (powerPlot Ψ m (chartAt B p).symm y) := by
  cases m with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    intro p y _
    have he : fieldIn (fun _ : S => (0 : B [⋀^Fin 1]→L[ℝ] ℝ)) p = fun _ => 0 := by
      funext z
      exact ContinuousAlternatingMap.ext fun _ => rfl
    have hp : powerPlot Ω 0 (chartAt B p).symm y = powerPlot Ψ 0 (chartAt B p).symm y := by
      unfold powerPlot exteriorPower
      rw [pow_zero, pow_zero]
    rw [he, hp, sub_self]
    refine ⟨contDiffAt_const, ?_⟩
    apply ContinuousAlternatingMap.ext
    intro v
    simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  | succ k =>
    obtain ⟨σ, hσ⟩ := h
    let τ := fun s => twoWedge (val α s) (σ s)
    refine ⟨τ, ?_⟩
    intro p y hy
    have he : fieldIn τ p =
        fun z => twoWedge (plot α (chartAt B p).symm z) (fieldIn σ p z) := by
      funext z
      exact (twoWedge_comp (val α _) (σ _) _).symm
    have ha := smooth_closed_plot hs hc (chartAt B p).open_target
      (p := (chartAt B p).symm) contMDiffOn_chart_symm
    have hα := ha.1.contDiffAt ((chartAt B p).open_target.mem_nhds hy)
    obtain ⟨ht,hd⟩ := hσ p y hy
    rw [he]
    refine ⟨(contDiffAt_twoWedge hα ht).of_le (by simp), ?_⟩
    rw [extDeriv_twoWedge (hα.differentiableAt (by simp))
      (ht.differentiableAt (by simp)) (ha.2 y hy), hd, wedge_sub]

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [T2Space S] [CompactSpace S]
    {fr' : S → Module.Basis (Fin n) ℂ B} (hu' : Unitary Ψ fr')

local notation "g₀" => baseMetric Ω hΩ
local notation "g₁" => baseMetric Ψ hΨ

include hΩ hΨ hu hu' hs hc in
private theorem power_trace_stokes (hn : 0 < n) (hr : Module.finrank ℂ B = n)
    (he : ExactPowerChange Ω Ψ (n-1)) :
    let ρ := fun s => degreeTrace fr α s - (g₀).ratio g₁ b n s * degreeTrace fr' α s
    Integrable ρ ((g₀).volume b n) ∧ (∫ s, ρ s ∂(g₀).volume b n) = 0 := by
  cases n with
  | zero => exact (lt_irrefl 0 hn).elim
  | succ m =>
    obtain ⟨τ,hτ⟩ := ExactPowerChange.wedge hs hc m he
    refine exact_top_integral (d := 2*m+1) g₀ b (m+1) (formPower Ω (m+1)) τ
      (formPower_density hΩ hu b) (fun p y hy => (hτ p y hy).1) _ ?_
    intro p y hy
    rw [(hτ p y hy).2, ContinuousAlternatingMap.sub_apply,
      twoWedge_power_plot hu, twoWedge_power_plot hu', formPower_ratio hΩ hΨ b hr p y hy]
    ring

include hs hc in
/-- The fixed two-form pairs equally with two powers differing by an
exact form. No prior equality of the volume measures is used. -/
theorem twoDegree_eq_of_power_change (hn : 0 < Module.finrank ℂ B)
    (he : ExactPowerChange Ω Ψ (Module.finrank ℂ B - 1)) :
    twoDegree Ω hΩ α = twoDegree Ψ hΨ α := by
  let m := Module.finrank ℂ B
  let c := realReference B
  let f := degreeTrace (unitaryFrame Ω hΩ) α
  let g := degreeTrace (unitaryFrame Ψ hΨ) α
  let r := (g₀).ratio g₁ c m
  let a := fun s => f s - r s * g s
  have h : Integrable a ((g₀).volume c m) ∧ (∫ s, a s ∂(g₀).volume c m) = 0 :=
    power_trace_stokes hΩ hΨ (unitaryFrame_spec Ω hΩ) c hs hc
      (unitaryFrame_spec Ψ hΨ) hn rfl he
  have hi : Integrable f ((g₀).volume c m) := by
    rw [MetricTensor.volume_basis _ c m (Module.finBasis ℝ B)]
    exact integrable_two_trace Ω hΩ hs
  rw [twoDegree_eq_integral Ω hΩ hn, twoDegree_eq_integral Ψ hΨ hn,
    MetricTensor.volume_basis g₀ _ _ c, MetricTensor.volume_basis g₁ _ _ c]
  change (∫ s, f s ∂(g₀).volume c m) = ∫ s, g s ∂(g₁).volume c m
  have eq : (fun s => r s * g s) = fun s => f s - a s := by
    funext s
    simp only [a, sub_sub_cancel]
  rw [MetricTensor.integral_ratio g₀ g₁ c m g, eq, integral_sub hi h.1, h.2, sub_zero]

include hs hc in
/-- Lemma 3.5 at the level of actual differential forms. Both the
two-form and the Hermitian base power may change representatives. -/
theorem twoDegree_cohomological (hn : 0 < Module.finrank ℂ B)
    {β : Subfibrations.TwoForm B S} (ht : Subfibrations.SmoothTwo β)
    (ha : ExactTwo (α - β)) (hb : SamePowerClass Ω Ψ (Module.finrank ℂ B - 1)) :
    twoDegree Ω hΩ α = twoDegree Ψ hΨ β :=
  (twoDegree_eq_of_power_change hΩ hΨ hs hc hn hb.2.2).trans
    (twoDegree_eq_of_exact_sub Ψ hΨ hn hb.2.1 hs ht ha)

end BaseClass

open Graphs.Hamiltonian
universe u v w z


open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Definition216
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Vanishing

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
  {P : ComplexFiberBundleOver B V X S Y}
  (u : SmoothSection B V P.f)
  (ωX : Subfibrations.TwoForm (B × V) X)
  [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace S] [BorelSpace S] [CompactSpace S]
  (Ω : Subfibrations.TwoForm B S)
  (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
  (hn : 0 < Module.finrank ℂ B)

open Graphs.Hamiltonian

local instance cohomologicalSectionBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance cohomologicalSectionReal : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

local notation "W" => (fun x => bilinear (Global.val ωX x))



include hn in
/-- Lemma 3.5 for sections. The two bases are the same complex
manifold with possibly different semi-Kähler metrics. The sections
and the ambient two-forms may both change. -/
theorem section_degree_same_classes (v : SmoothSection B V P.f)
    (τ : Subfibrations.TwoForm (B × V) X)
    (Ψ : Subfibrations.TwoForm B S) (hΨ : Subfibrations.Hermitian (baseComplex B S) Ψ)
    (hs : Subfibrations.SmoothTwo ωX) (hc : Subfibrations.ClosedTwo ωX)
    (ht : Subfibrations.SmoothTwo τ)
    (ha : ExactTwo (Subfibrations.pullTwo B u.map ωX - Subfibrations.pullTwo B v.map τ))
    (hb : SamePowerClass Ω Ψ (Module.finrank ℂ B - 1)) :
    wedgeDegree Ω hΩ (sectionForm u W) =
      wedgeDegree Ψ hΨ (sectionForm v (fun x => bilinear (val τ x))) := by
  rw [section_degree_eq_twoDegree (P := P) u ωX Ω hΩ,
    section_degree_eq_twoDegree (P := P) v τ Ψ hΨ]
  exact twoDegree_cohomological hΩ hΨ (hs.pull u.smooth)
    (hc.pull u.smooth) hn (ht.pull v.smooth) ha hb

end NonlinearBKNMorphism.Bochner


