import ComplexFiberBundle.Geometry.Mabuchi.PotentialLichnerowicz

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {om : Forms n Y}

namespace RealGradient

private theorem trace_linear (A : EndR n) :
    rTrace A = LinearMap.trace ℝ (Coord n) A.toLinearMap := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (realFrame n), Matrix.trace]
  simp only [rTrace, Module.Basis.coord_apply, Matrix.diag_apply, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe]

private theorem trace_cycle (A B : EndR n) :
    rTrace (A.comp B) = rTrace (B.comp A) := by
  rw [trace_linear,trace_linear]
  exact LinearMap.trace_comp_comm' B.toLinearMap A.toLinearMap

theorem mixed_trace (A B : EndR n) :
    rTrace ((antiPart A).comp B) = rTrace ((antiPart B).comp A) := by
  have hj : rTrace ((((J n).comp A).comp (J n)).comp B) =
      rTrace ((((J n).comp B).comp (J n)).comp A) :=
    trace_cycle ((J n).comp A) ((J n).comp B)
  change trCLM n ((antiPart A).comp B) = trCLM n ((antiPart B).comp A)
  rw [antiPart,antiPart,ContinuousLinearMap.smul_comp,ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.add_comp,ContinuousLinearMap.add_comp,map_smul,map_smul,map_add,map_add]
  simp only [trCLM_apply]
  rw [hj,trace_cycle A B]

private theorem mixed_div {A : Coord n → Bilinear n} {x : Coord n}
    {W V : Coord n → Coord n} (ha : ContDiffAt ℝ ∞ (logDens A) x)
    (hw : ContDiffAt ℝ ∞ W x) (hv : ContDiffAt ℝ ∞ V x)
    (hzero : ∀ᶠ y in 𝓝 x, wdiv A (fun z => J n (W z)) y = 0) :
    wdiv A (fun z => antiPart (fderiv ℝ W z) (V z)) x =
      variationCovector A W x (J n (V x)) +
      rTrace ((antiPart (fderiv ℝ W x)).comp (fderiv ℝ V x)) := by
  have hac := ((anti_smooth hw).differentiableAt (by simp)).hasFDerivAt
  have ha₁ := hac.clm_apply (hv.differentiableAt (by simp)).hasFDerivAt
  have ha₂ := hac.clm_apply (hasFDerivAt_const (V x) x (𝕜 := ℝ))
  rw [← anti_divergence ha hw hzero]
  unfold wdiv
  rw [ha₁.fderiv,ha₂.fderiv,ContinuousLinearMap.comp_zero,zero_add]
  change trCLM n (_ + _) + _ = _
  rw [map_add,trCLM_apply,trCLM_apply]
  ring

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  {u v : Y → ℝ}

def cross (G : RealGradient om u) (H : RealGradient om v) (c : Patch n Y) (z : Coord n) :=
  rTrace ((antiPart (fderiv ℝ (G.W c) z)).comp (fderiv ℝ (H.W c) z))

variable (ho : Kahler om) (G : RealGradient om u) (H : RealGradient om v)

include ho in
/-- The pointwise Lichnerowicz identity with two independent smooth
potentials. No restriction on the scalar curvature is needed here. -/
theorem mixed_conservation :
    ∃ R : Patch n Y → Coord n → Coord n, PoissonFieldLaw R ∧
      (∀ c, ContDiffOn ℝ ∞ (R c) c.dom) ∧
      ∀ c, ∀ x ∈ c.dom, wdiv (om c) (R c) x =
        G.cross H c x - v (c.param x) * G.op (c.param x) := by
  obtain ⟨P,hlp,hp,he⟩ := G.op_field ho
  let R := fun c z => antiPart (fderiv ℝ (G.W c) z) (H.W c z) - (v ∘ c.param) z • P c z
  have hw' (c : Patch n Y) (x) (hx : x ∈ c.dom) :=
    (G.smooth c).contDiffAt (c.openDom.mem_nhds hx)
  have hv' (c : Patch n Y) (x) (hx : x ∈ c.dom) :=
    (H.potential.2 c).contDiffAt (c.openDom.mem_nhds hx)
  have hV (c : Patch n Y) (x) (hx : x ∈ c.dom) :=
    (H.smooth c).contDiffAt (c.openDom.mem_nhds hx)
  have hp' (c : Patch n Y) (x) (hx : x ∈ c.dom) :=
    (hp c).contDiffAt (c.openDom.mem_nhds hx)
  have ha (c : Patch n Y) (x) (hx : x ∈ c.dom) :=
    (anti_smooth (hw' c x hx)).clm_apply (hV c x hx)
  refine ⟨R,?_,?_,?_⟩
  · intro c d x g hx hy hd he'
    unfold R
    rw [map_sub,antiPart_change G.law G.smooth c d x g hx hy hd he',map_smul,
      H.law c d x g hx hy hd he',hlp c d x g hx hy hd he',Function.comp_apply,
      Function.comp_apply,he'.self_of_nhds]
  · intro c x hx
    exact ((ha c x hx).sub ((hv' c x hx).smul (hp' c x hx))).contDiffWithinAt
  · intro c x hx
    have hzero : ∀ᶠ y in 𝓝 x, wdiv (om c) (fun z => J n (G.W c z)) y = 0 := by
      filter_upwards [c.openDom.mem_nhds hx] with y hy
      exact div_rotation_gradient ho c hy (G.smooth c) (G.potential.2 c) (G.grad c)
    have hdu : fderiv ℝ (v ∘ c.param) x (P c x) =
        variationCovector (om c) (G.W c) x (J n (H.W c x)) := by
      rw [← H.grad c x hx,← (he c x hx).1,J_apply]
      have h := (ho.1 c).2.2 x hx
      have hj := h.2.1 (H.W c x) (Complex.I • P c x)
      rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg] at hj
      have hai := h.1 (P c x + Complex.I • H.W c x)
      simp only [map_add,add_apply,h.1,add_zero,zero_add] at hai
      linarith only [hj,hai]
    have h1 := (hv' c x hx).differentiableAt (by simp)
    have h2 := (hp' c x hx).differentiableAt (by simp)
    have hpr : DifferentiableAt ℝ (fun z => (v ∘ c.param) z • P c z) x := h1.smul h2
    unfold R cross
    rw [wdiv_diff ((ha c x hx).differentiableAt (by simp)) hpr,
      wdiv_mul h1 h2,mixed_div (density_log_smooth ho c hx) (hw' c x hx) (hV c x hx) hzero,
      (he c x hx).2.1,hdu,Function.comp_apply]
    ring

end RealGradient
end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
