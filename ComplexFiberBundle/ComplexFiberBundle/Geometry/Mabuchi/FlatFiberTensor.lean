import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedAssociatedForward
import ComplexFiberBundle.Geometry.KahlerFibrations.ConnectedActionPreservesKahlerClass
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.RelativeSymplectic (Form)
open NzLean.RelativelyKahlerFibrations.Lemma426 (tangentD)
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
open ComplexFiberBundle.Geometry.KahlerFibrations.Coupling
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedDescent
open private underlyingDerivative from ComplexFiberBundle.Geometry.ChernConnections.EqualityOfInducedConnections
open private derivative_pair from ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedIntrinsicTensor

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  {om : Forms n Y}

local notation "V" => Coord n
local notation "J" => 𝓘(ℂ,V)


private lemma chart_patch (a : Y) {z : V} (hz : z ∈ (chartAt V a).target) :
    ∃ c : Patch n Y, z ∈ c.dom ∧ c.param =ᶠ[𝓝 z] (chartAt V a).symm := by
  let e := chartAt V a
  apply CoordinateAt.to_patch
  refine ⟨e,?_,?_⟩
  · filter_upwards [e.open_target.mem_nhds hz] with t ht
    exact ⟨e.right_inv ht,mdifferentiableAt_atlas_symm (I := J) (chart_mem_atlas V a) ht⟩
  · filter_upwards [e.open_source.mem_nhds (e.map_target hz)] with y hy
    exact ⟨e.left_inv hy,mdifferentiableAt_atlas (I := J) (chart_mem_atlas V a) hy⟩

omit [BorelSpace Y] [IsManifold J ∞ Y] in
private lemma local_pull {θ : Y → Form V} (hθ : Represents θ om) (a : Y) (z : V)
    (c : Patch n Y) (hz : z ∈ c.dom)
    (he : c.param =ᶠ[𝓝 z] (chartAt V a).symm) :
    twoChart θ a =ᶠ[𝓝 z] om c := by
  filter_upwards [c.openDom.mem_nhds hz,he.eventuallyEq_nhds] with t ht he'
  have hd : HasFDerivWithinAt (chartAt V (c.param t) ∘ c.param)
      (tangentD ℂ V V c.param t) (range J) t := (c.hol t ht).hasMFDerivAt.2
  rw [show range J = univ from range_eq_univ.mpr fun w => ⟨w,rfl⟩,hasFDerivWithinAt_univ] at hd
  have heq : chartD a t = (tangentD ℂ V V c.param t).restrictScalars ℝ := by
    rw [← (hd.restrictScalars ℝ).fderiv]
    unfold chartD transition
    rw [← he'.eq_of_nhds]
    exact (he'.symm.fun_comp _).fderiv_eq
  rw [twoChart,heq,← he'.eq_of_nhds,← hθ c t ht]
  rfl

omit [BorelSpace Y] [IsManifold J ∞ Y] in
private lemma local_cycle (ho : Kahler om) (c : Patch n Y) {z : V} (hz : z ∈ c.dom) :
    closedAt (om c) z := by
  have h := (ho.1 c).1.contDiffAt (c.openDom.mem_nhds hz)
  have hd := h.differentiableAt (by simp)
  intro u v w
  have he : (fun t => om c t w u) =ᶠ[𝓝 z] (fun t => -om c t u w) := by
    filter_upwards [c.openDom.mem_nhds hz] with t ht
    have ha := ((ho.1 c).2.2 t ht).1
    have hb := ha (w+u)
    simp only [map_add,add_apply,ha,zero_add,add_zero] at hb
    linarith
  have hs : fderiv ℝ (om c) z v w u = -fderiv ℝ (om c) z v u w := by
    rw [← derivative_pair hd,he.fderiv_eq,fderiv_fun_neg,neg_apply,
      derivative_pair hd]
  have hc := ((ho.1 c).2.2 z hz).2.2.2 u v w
  rw [hs] at hc
  linarith

/-- The tensor prescribed by the polarized patches obeys the smoothness
and closedness conditions on the entire target of each manifold chart. -/
theorem flatFiberTensor (ho : Kahler om) :
    ∃ θ : Y → Form V, Represents θ om ∧ IsKahler θ := by
  obtain ⟨θ,hθ,h,hi,hp⟩ := intrinsicTensor ho
  refine ⟨θ,hθ,⟨?_,?_⟩,hi,hp⟩
  · intro y u v
    have hx := h.1 y (u+v)
    simp only [map_add,add_apply,h.1,zero_add,add_zero] at hx
    linarith
  · intro a z hz
    obtain ⟨c,hc,he⟩ := chart_patch a hz
    have h := local_pull hθ a z c hc he
    exact ⟨((ho.1 c).1.contDiffAt (c.openDom.mem_nhds hc)).congr_of_eventuallyEq h,
      by unfold closedAt; rw [h.fderiv_eq]; exact local_cycle ho c hc⟩


omit [MeasurableSpace Y] [BorelSpace Y] [IsManifold J ∞ Y] in
theorem bihol_pullTwo (θ : Y → Form V) (k : Bihol n Y) :
    pullTwo θ k.e = pullAlong V k.e θ := by
  funext y
  have h : HasFDerivWithinAt
      (fun z : V => chartAt V (k.e y) (k.e ((chartAt V y).symm z)))
      (tangentD ℂ V V k.e y) (range J) (chartAt V y y) := (k.hol y).hasMFDerivAt.2
  rw [show range J = univ from range_eq_univ.mpr fun w => ⟨w,rfl⟩,hasFDerivWithinAt_univ] at h
  rw [pullTwo,(h.restrictScalars ℝ).fderiv]
  rfl

omit [IsManifold J ∞ Y] in
theorem represents_pullTwo {θ : Y → Form V} (hθ : Represents θ om) (k : Bihol n Y) :
    Represents (pullTwo θ k.e) (pull k om) := by
  intro c z hz
  rw [bihol_pullTwo,pullAlong_comp (c.hol z hz) (k.hol _) θ]
  exact hθ (move k c) z hz

theorem pullTwo_eq_iff {θ : Y → Form V} (hθ : Represents θ om) (ho : Kahler om)
    (k : Bihol n Y) : pullTwo θ k.e = θ ↔ pull k om = om := by
  constructor
  · intro h
    have hp := represents_pullTwo hθ k
    rw [h] at hp
    funext c z
    by_cases hz : z ∈ c.dom
    · exact (hp c z hz).symm.trans (hθ c z hz)
    · exact ((ho.1 (move k c)).2.1 z hz).trans ((ho.1 c).2.1 z hz).symm
  · intro h
    rw [bihol_pullTwo]
    ext y u v
    have he := invariant_in_charts hθ k h y u v
    rw [underlyingDerivative (k.hol y) u,underlyingDerivative (k.hol y) v] at he
    exact he

theorem cscK_in_bihol_frame {θ : Y → Form V} (hθ : Represents θ om)
    {r : ℝ} (hc : ∀ c : Patch n Y, ∀ x ∈ c.dom, CscK.scalar (om c) x = r)
    (k : Bihol n Y) : ScalarInCharts n (pullTwo θ k.e) (fun _ => r) := by
  rw [scalarInCharts_iff_patches (represents_pullTwo hθ k)]
  exact fun c x hx => hc (move k c) x hx


end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
