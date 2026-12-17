import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedIntrinsicTensor
import Batteries.Tactic.OpenPrivate
import ComplexFiberBundle.Geometry.ChernConnections.AssociatedFiberwiseHolomorphicity
import ComplexFiberBundle.Geometry.KahlerFibrations.ScalarInCharts
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKillingPotentials
import ComplexFiberBundle.Geometry.ChernConnections.EqualityOfInducedConnections
import Mathlib

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.RelativeSymplectic (Form)
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative hiding pullAlong
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Coupling

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedDescent

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  [IsManifold 𝓘(ℝ,Coord n) ∞ Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}

local notation "E" => Coord n

open private asReal from ComplexFiberBundle.Geometry.ChernConnections.AssociatedFiberwiseHolomorphicity

open private origin_patch from ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedIntrinsicTensor

omit [IsManifold 𝓘(ℝ,Coord n) ∞ Y] in
private theorem at_chart (y : Y) :
    ∃ c : Patch n Y, let z := chartAt E y y
      z ∈ c.dom ∧ c.param z = y ∧ c.param =ᶠ[𝓝 z] (chartAt E y).symm ∧
      tangentD ℂ E E c.param z = ContinuousLinearMap.id ℂ E ∧
      tangentD ℝ E E c.param z = ContinuousLinearMap.id ℝ E := by
  let a := chartAt E y
  let z := a y
  have hy : y ∈ a.source := mem_chart_source E y
  obtain ⟨c,hc,he⟩ := origin_patch (n := n) y
  have ha : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) a y :=
    mdifferentiableAt_atlas (chart_mem_atlas E y) hy
  have hca : c.param ∘ a =ᶠ[𝓝 y] id := by
    filter_upwards [ha.continuousAt.tendsto.eventually he,a.open_source.mem_nhds hy] with t ht h
    exact ht.trans (a.left_inv h)
  have hda : tangentD ℂ E E a y = ContinuousLinearMap.id ℂ E :=
    mfderiv_extChartAt_self (I := 𝓘(ℂ,E)) (x := y)
  have hd : tangentD ℂ E E c.param z = ContinuousLinearMap.id ℂ E := by
    have hcomp : tangentD ℂ E E (c.param ∘ a) y = ContinuousLinearMap.id ℂ E := by
      have h := hca.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ,E))
      rw [mfderiv_id] at h
      exact h
    have h := mfderiv_comp y (c.hol z hc) ha
    change tangentD ℂ E E (c.param ∘ a) y =
      (tangentD ℂ E E c.param z).comp (tangentD ℂ E E a y) at h
    rw [hda,hcomp] at h
    exact h.symm
  refine ⟨c,hc,hca.eq_of_nhds,he,hd,?_⟩
  have hr : tangentD ℝ E E c.param z = (tangentD ℂ E E c.param z).restrictScalars ℝ :=
    (asReal (c.hol z hc)).mfderiv
  rw [hr,hd]
  rfl

private theorem smooth_potential {u : Y → ℝ} (h : SmoothPotential (n := n) u) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u := by
  intro y
  obtain ⟨c,hc,_,he,_⟩ := at_chart (n := n) y
  let a := chartAt E y
  have hd := (h.2 c).contDiffAt (c.openDom.mem_nhds hc)
  have ha : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ a y :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y) (mem_chart_source E y)
  apply (hd.contMDiffAt.comp y ha).congr_of_eventuallyEq
  filter_upwards [ha.continuousAt.tendsto.eventually he,a.open_source.mem_nhds
    (show y ∈ a.source from mem_chart_source E y)] with t ht hs
  exact congrArg u (ht.trans (a.left_inv hs)).symm

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  {μ : Y → Module.Dual ℝ (hamiltonians om)}

/-- Restrict the moment covector to the Lie algebra using the actual
infinitesimal action. The pairing is componentwise normalized. -/
def momentOn (μ : Y → Module.Dual ℝ (hamiltonians om))
    (Z : K →ₗ[ℝ] hamiltonians om) (y : Y) : K →L[ℝ] ℝ :=
  ((μ y).comp Z).toContinuousLinearMap

theorem smooth_moment (Z : K →ₗ[ℝ] hamiltonians om)
    (hn : NormalizedMoment om μ) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,(K →L[ℝ] ℝ)) ∞ (momentOn μ Z) := by
  let b := Module.finBasis ℝ K
  have he : momentOn μ Z = fun y =>
      ∑ j, μ y (Z (b j)) • (b.coord j).toContinuousLinearMap := by
    funext y
    ext a
    have h := congrArg (fun g : Module.Dual ℝ K => g a)
      (b.sum_dual_apply_smul_coord ((μ y).comp Z))
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply] at h
    simp only [sum_apply,smul_apply]
    exact h.symm
  rw [he]
  intro y
  apply ContMDiffAt.sum
  intro j hj
  exact (smooth_potential (hn (Z (b j))).1 y).smul contMDiffAt_const

omit [IsManifold 𝓘(ℝ,Coord n) ∞ Y] in
theorem invariant_in_charts {θ : Y → Form E} (hθ : Represents θ om)
    (k : Bihol n Y) (hk : pull k om = om) (y : Y) (u v : E) :
    θ (k.e y) (tangentD ℝ E E k.e y u) (tangentD ℝ E E k.e y v) = θ y u v := by
  obtain ⟨c,hc,hy,_,hd,_⟩ := at_chart (n := n) y
  let z := chartAt E y y
  have ht : pullAlong E c.param (pullAlong E k.e θ) z = pullAlong E c.param θ z := by
    rw [pullAlong_comp (c.hol z hc) (k.hol _) θ,hθ _ _ hc]
    exact (hθ (move k c) z hc).trans (congrFun (congrFun hk c) z)
  unfold pullAlong at ht
  rw [hd,hy] at ht
  have hr : tangentD ℝ E E k.e y = (tangentD ℂ E E k.e y).restrictScalars ℝ :=
    (asReal (k.hol y)).mfderiv
  rw [hr]
  exact congrArg (fun T : Form E => T u v) ht

variable {J : Type} [Group J] [TopologicalSpace J] [ChartedSpace K J]

theorem hamiltonian_of_chart_moment {θ : Y → Form E} (hθ : Represents θ om)
    (Z : K →ₗ[ℝ] hamiltonians om) (hn : NormalizedMoment om μ)
    (ρ : J → Bihol n Y)
    (hZ : ∀ a (c : Patch n Y) x, x ∈ c.dom →
      tangentD ℝ E E c.param x (patchField (Z a).val c x) =
        tangentD ℝ K E (fun k => (ρ k).e (c.param x)) 1 a)
    (y : Y) (a : K) (v : E) :
    tangentD ℝ E ℝ (fun t => momentOn μ Z t a) y v =
      θ y (tangentD ℝ K E (fun k => (ρ k).e y) 1 a) v := by
  obtain ⟨c,hc,hy,_,hd,hr⟩ := at_chart (n := n) y
  let z := chartAt E y y
  let F := fun t => μ t (Z a)
  have hF : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ F := smooth_potential (hn (Z a)).1
  have hf : tangentD ℝ E ℝ (F ∘ c.param) z = (tangentD ℝ E ℝ F (c.param z)).comp
      (tangentD ℝ E E c.param z) :=
    mfderiv_comp z ((hF _).mdifferentiableAt (by simp)) (asReal (c.hol z hc)).mdifferentiableAt
  have he : tangentD ℝ E ℝ (F ∘ c.param) z = om c z (patchField (Z a).val c z) := by
    unfold tangentD
    rw [mfderiv_eq_fderiv]
    exact (hn (Z a)).2.1 c z hc
  have hT := hθ c z hc
  unfold pullAlong at hT
  have hvel := hZ a c z hc
  rw [hy,hr] at hf hvel
  rw [hd,hy] at hT
  rw [hf,← hT] at he
  change tangentD ℝ E ℝ F y v = θ y (tangentD ℝ K E (fun k => (ρ k).e y) 1 a) v
  rw [← hvel]
  exact congrArg (fun T : E →L[ℝ] ℝ => T v) he

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedDescent
end
