import Batteries.Tactic.OpenPrivate
import ComplexFiberBundle.Geometry.KahlerFibrations.ScalarInCharts

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NonlinearHodge.PaperGeometry.RelativeSymplectic (Form)
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open private underlyingDerivative
  from ComplexFiberBundle.Geometry.ChernConnections.EqualityOfInducedConnections

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedDescent

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] {om : Forms n Y}

local notation "E" => Coord n
local notation "J" => 𝓘(ℂ,E)

/-- Represent the germ of the inverse preferred chart by a measurable patch. -/
private lemma origin_patch (x : Y) :
    ∃ c : Patch n Y, chartAt E x x ∈ c.dom ∧
      c.param =ᶠ[𝓝 (chartAt E x x)] (chartAt E x).symm := by
  apply Coupling.CoordinateAt.to_patch
  let a := chartAt E x
  have hx : x ∈ a.source := mem_chart_source _ _
  refine ⟨a,?_,?_⟩
  · filter_upwards [a.open_target.mem_nhds (a.map_source hx)] with z hz
    exact ⟨a.right_inv hz,mdifferentiableAt_atlas_symm (I := J) (chart_mem_atlas E x) hz⟩
  · rw [show (chartAt E x).symm (chartAt E x x) = x from a.left_inv hx]
    filter_upwards [a.open_source.mem_nhds hx] with y hy
    exact ⟨a.left_inv hy,mdifferentiableAt_atlas (I := J) (chart_mem_atlas E x) hy⟩

omit [BorelSpace Y] [IsManifold J ∞ Y] in
private lemma read_derivative (c : Patch n Y) {z : E} (hz : z ∈ c.dom) :
    HasFDerivAt (chartAt E (c.param z) ∘ c.param)
      (tangentD ℂ E E c.param z) z := by
  have h : HasFDerivWithinAt (chartAt E (c.param z) ∘ c.param)
      (tangentD ℂ E E c.param z) (range J) z := (c.hol z hz).hasMFDerivAt.2
  have hu : range J = univ := range_eq_univ.mpr fun w => ⟨w,rfl⟩
  rwa [hu,hasFDerivWithinAt_univ] at h

omit [BorelSpace Y] [IsManifold J ∞ Y] in
private lemma in_any_patch (ho : Kahler om)
    (c : Y → Patch n Y) (hc : ∀ x, chartAt E x x ∈ (c x).dom)
    (he : ∀ x, (c x).param =ᶠ[𝓝 (chartAt E x x)] (chartAt E x).symm) :
    Coupling.Represents (fun x => om (c x) (chartAt E x x)) om := by
  intro d z hz
  let x := d.param z
  let g := chartAt E x ∘ d.param
  have hd : HasFDerivAt g (tangentD ℂ E E d.param z) z := read_derivative d hz
  have hg : ∀ᶠ t in 𝓝 z, d.param t = (c x).param (g t) := by
    have h₁ := (d.hol z hz).continuousAt ((chartAt E x).open_source.mem_nhds
      (mem_chart_source E x))
    filter_upwards [h₁,hd.continuousAt.tendsto.eventually (he x)] with t ht ht'
    exact ((chartAt E x).left_inv ht).symm.trans ht'.symm
  ext u v
  have h := ho.2 d (c x) z g hz (hc x) hd.differentiableAt hg u v
  rw [(hd.restrictScalars ℝ).fderiv] at h
  exact h.symm

omit [BorelSpace Y] [IsManifold J ∞ Y] in
private lemma coefficient_germ {θ : Y → Form E} (hθ : Coupling.Represents θ om)
    (x : Y) (c : Patch n Y) (hc : chartAt E x x ∈ c.dom)
    (he : c.param =ᶠ[𝓝 (chartAt E x x)] (chartAt E x).symm) :
    ∀ᶠ z in 𝓝 (chartAt E x x), ∀ u v, twoCoefficient θ x z u v = om c z u v := by
  filter_upwards [c.openDom.mem_nhds hc,he.eventuallyEq_nhds] with z hz he'
  have hd (u : E) : tangentD ℝ E E (chartAt E x).symm z u = tangentD ℂ E E c.param z u := by
    have h : tangentD ℝ E E (chartAt E x).symm z = tangentD ℝ E E c.param z :=
      he'.symm.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))
    rw [h]
    exact underlyingDerivative (c.hol z hz) u
  intro u v
  rw [← hθ c z hz]
  change θ ((chartAt E x).symm z) (tangentD ℝ E E (chartAt E x).symm z u)
    (tangentD ℝ E E (chartAt E x).symm z v) = _
  rw [hd,hd,← he'.eq_of_nhds]
  rfl

private lemma derivative_pair {A : E → Bilinear n} {z : E}
    (h : DifferentiableAt ℝ A z) (u v w : E) :
    fderiv ℝ (fun t => A t v w) z u = fderiv ℝ A z u v w := by
  have hd := (h.hasFDerivAt.clm_apply (hasFDerivAt_const v z (𝕜 := ℝ))).clm_apply
    (hasFDerivAt_const w z (𝕜 := ℝ))
  exact (DFunLike.congr_fun hd.fderiv u).trans (by simp)

omit [BorelSpace Y] [IsManifold J ∞ Y] in
private lemma closed_in_chart (ho : Kahler om) {θ : Y → Form E}
    (hθ : Coupling.Represents θ om)
    (x : Y) (c : Patch n Y) (hc : chartAt E x x ∈ c.dom)
    (he : c.param =ᶠ[𝓝 (chartAt E x x)] (chartAt E x).symm) :
    (∀ u v, ContDiffAt ℝ ∞ (fun p : E × E × E => twoCoefficient θ x p.1 p.2.1 p.2.2)
      (chartAt E x x,u,v)) ∧
    ∀ u v w, fderiv ℝ (fun t => twoCoefficient θ x t v w) (chartAt E x x) u +
      fderiv ℝ (fun t => twoCoefficient θ x t w u) (chartAt E x x) v +
      fderiv ℝ (fun t => twoCoefficient θ x t u v) (chartAt E x x) w = 0 := by
  have hg := coefficient_germ hθ x c hc he
  have hs := (ho.1 c).1.contDiffAt (c.openDom.mem_nhds hc)
  constructor
  · intro u v
    have hm : ContDiffAt ℝ ∞ (fun p : E × E × E => om c p.1 p.2.1 p.2.2)
        (chartAt E x x,u,v) :=
      ((hs.comp (f := Prod.fst) (chartAt E x x,u,v) contDiffAt_fst).clm_apply
        contDiffAt_snd.fst).clm_apply contDiffAt_snd.snd
    apply hm.congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto (chartAt E x x,u,v)).eventually hg] with p hp
    exact hp _ _
  · have hd (u v w : E) : fderiv ℝ (fun t => twoCoefficient θ x t v w) (chartAt E x x) u =
        fderiv ℝ (om c) (chartAt E x x) u v w := by
      have h : (fun t => twoCoefficient θ x t v w) =ᶠ[𝓝 (chartAt E x x)]
          (fun t => om c t v w) := hg.mono fun _ h => h v w
      rw [h.fderiv_eq]
      exact derivative_pair (hs.differentiableAt (by simp)) u v w
    intro u v w
    rw [hd,hd,hd]
    exact ((ho.1 c).2.2 _ hc).2.2.2 u v w

/-- Read the form in preferred tangent coordinates. Its pullback in
every holomorphic parametrization is the prescribed local tensor. -/
theorem intrinsicTensor (ho : Kahler om) :
    ∃ θ : Y → Form E, Coupling.Represents θ om ∧ SmoothClosed θ ∧
      (∀ y u v, θ y (Complex.I • u) (Complex.I • v) = θ y u v) ∧
      ∀ y u, u ≠ 0 → 0 < θ y u (Complex.I • u) := by
  choose c hc he using fun y : Y => origin_patch (n := n) y
  let θ : Y → Form E := fun y => om (c y) (chartAt E y y)
  have ht : Coupling.Represents θ om := in_any_patch ho c hc he
  have h (x : Y) := closed_in_chart ho ht x (c x) (hc x) (he x)
  have hl (x : Y) := (ho.1 (c x)).2.2 _ (hc x)
  exact ⟨θ,ht,⟨fun x => (hl x).1,fun x => (h x).1,fun x => (h x).2⟩,
    fun x => (hl x).2.1,fun x => (hl x).2.2.1⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedDescent
end
