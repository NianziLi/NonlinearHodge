import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKVariationDual
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKDivergence

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}


variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]

variable {om : Forms n Y}

theorem wdiv_mul {A : Coord n → Bilinear n} {P : Coord n → Coord n} {u : Coord n → ℝ}
    {x : Coord n} (hu : DifferentiableAt ℝ u x) (hp : DifferentiableAt ℝ P x) :
    wdiv A (fun z => u z • P z) x = u x * wdiv A P x + fderiv ℝ u x (P x) := by
  have htr : trCLM n ((fderiv ℝ u x).smulRight (P x)) = fderiv ℝ u x (P x) := by
    have h := congrArg (fderiv ℝ u x) ((realFrame n).sum_repr (P x))
    simp only [trCLM_apply,rTrace,ContinuousLinearMap.smulRight_apply,map_smul,smul_eq_mul]
    simpa only [map_sum,map_smul,smul_eq_mul,Module.Basis.coord_apply,mul_comm] using h
  have hder : fderiv ℝ (fun z => u z • P z) x = _ := fderiv_smul hu hp
  rw [wdiv,wdiv,hder,map_smul,smul_eq_mul]
  change trCLM n (_ + _) + _ = _
  rw [map_add,htr,map_smul,trCLM_apply,smul_eq_mul]
  ring

theorem wdiv_diff {A : Coord n → Bilinear n} {P Q : Coord n → Coord n} {x : Coord n}
    (hp : DifferentiableAt ℝ P x) (hq : DifferentiableAt ℝ Q x) :
    wdiv A (fun z => P z - Q z) x = wdiv A P x - wdiv A Q x := by
  rw [wdiv,wdiv,wdiv,fderiv_fun_sub hp hq,map_sub]
  change trCLM n (_ - _) + _ = _
  rw [map_sub,trCLM_apply,trCLM_apply]
  ring

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- Even when the manifold is disconnected, a locally constant
divergence must vanish. Multiply the field by its own divergence. -/
theorem wdiv_zero_of_locally_constant (ho : Kahler om)
    {P : Patch n Y → Coord n → Coord n} (hl : PoissonFieldLaw P)
    (hp : ∀ c, ContDiffOn ℝ ∞ (P c) c.dom)
    (hc : ∀ c, ∀ x ∈ c.dom, ∀ᶠ y in 𝓝 x, wdiv (om c) (P c) y = wdiv (om c) (P c) x) :
    ∀ c, ∀ x ∈ c.dom, wdiv (om c) (P c) x = 0 := by
  let Q := fun c z => wdiv (om c) (P c) z • P c z
  have hp' (c : Patch n Y) (x) (hx : x ∈ c.dom) :=
    (hp c).contDiffAt (c.openDom.mem_nhds hx)
  have hd (c : Patch n Y) (x) (hx : x ∈ c.dom) :=
    wdiv_smooth (density_log_smooth ho c hx) (hp' c x hx)
  have hlq : PoissonFieldLaw Q := by
    intro c d x g hx hy hg he
    have hn : ∀ᶠ z in 𝓝 x, g z ∈ d.dom := hg.continuousAt.tendsto (d.openDom.mem_nhds hy)
    have he' := wdiv_change ho c d x g hx hy hg he (hp' c x hx) (hp' d _ hy)
    have hv : ∀ᶠ z in 𝓝 x, fderiv ℝ g z (P c z) = P d (g z) := by
      filter_upwards [c.openDom.mem_nhds hx,hn,antiTransition_hol c d x g hx hy hg he,
        eventually_eventually_nhds.mpr he] with z hz hyz hgz hez
      exact hl c d z g hz hyz hgz hez
    unfold Q
    rw [map_smul,hl c d x g hx hy hg he,he' hv]
  have hq (c : Patch n Y) : ContDiffOn ℝ ∞ (Q c) c.dom :=
    fun x hx => ((hd c x hx).smul (hp' c x hx)).contDiffWithinAt
  have hsq (c : Patch n Y) (x) (hx : x ∈ c.dom) :
      wdiv (om c) (Q c) x = (wdiv (om c) (P c) x)^2 := by
    have he : wdiv (om c) (P c) =ᶠ[𝓝 x] fun _ => wdiv (om c) (P c) x := hc c x hx
    unfold Q
    rw [wdiv_mul ((hd c x hx).differentiableAt (by simp)) ((hp' c x hx).differentiableAt (by simp)),
      he.fderiv_eq,fderiv_const_apply,zero_apply,add_zero,sq]
  have h := wdiv_zero_of_nonneg ho hlq hq fun c x hx => (hsq c x hx).symm ▸ sq_nonneg _
  intro c x hx
  exact sq_eq_zero_iff.mp ((hsq c x hx).symm.trans (h c x hx))

/-- In the scalar-curvature kernel the energy density of the
antiholomorphic derivative itself is a global divergence. -/
theorem energy_divergence (ho : Kahler om)
    {W : Patch n Y → Coord n → Coord n} {u : Y → ℝ}
    (hl : PoissonFieldLaw W) (hw : ∀ c, ContDiffOn ℝ ∞ (W c) c.dom)
    (hu : ∀ c : Patch n Y, ContDiffOn ℝ ∞ (u ∘ c.param) c.dom)
    (hg : ∀ c : Patch n Y, ∀ z ∈ c.dom, ∀ v,
      om c z (W c z) (Complex.I • v) = fderiv ℝ (u ∘ c.param) z v)
    (hc : ∀ c, ∀ x ∈ c.dom, ∀ᶠ y in 𝓝 x,
      traceA (om c y) (localExterior (variationCovector (om c) (W c)) y) =
      traceA (om c x) (localExterior (variationCovector (om c) (W c)) x)) :
    ∃ R : Patch n Y → Coord n → Coord n, PoissonFieldLaw R ∧
      (∀ c, ContDiffOn ℝ ∞ (R c) c.dom) ∧
      ∀ c, ∀ x ∈ c.dom, wdiv (om c) (R c) x =
        rTrace ((antiPart (fderiv ℝ (W c) x)).comp (fderiv ℝ (W c) x)) := by
  obtain ⟨P,hlp,hp,he⟩ := variation_dual ho hl hw hu hg
  have hz : ∀ c, ∀ x ∈ c.dom, wdiv (om c) (P c) x = 0 := by
    apply wdiv_zero_of_locally_constant ho hlp hp
    intro c x hx
    filter_upwards [c.openDom.mem_nhds hx,hc c x hx] with y hy h
    rw [(he c x hx).2,(he c y hy).2,h]
  let R := fun c z => antiPart (fderiv ℝ (W c) z) (W c z) - (u ∘ c.param) z • P c z
  have hw' (c : Patch n Y) (x) (hx : x ∈ c.dom) :=
    (hw c).contDiffAt (c.openDom.mem_nhds hx)
  have hu' (c : Patch n Y) (x) (hx : x ∈ c.dom) :=
    (hu c).contDiffAt (c.openDom.mem_nhds hx)
  have hp' (c : Patch n Y) (x) (hx : x ∈ c.dom) :=
    (hp c).contDiffAt (c.openDom.mem_nhds hx)
  have ha (c : Patch n Y) (x) (hx : x ∈ c.dom) :=
    (anti_smooth (hw' c x hx)).clm_apply (hw' c x hx)
  refine ⟨R,?_,?_,?_⟩
  · intro c d x g hx hy hd he'
    unfold R
    rw [map_sub,antiPart_change hl hw c d x g hx hy hd he',map_smul,
      hl c d x g hx hy hd he',hlp c d x g hx hy hd he',Function.comp_apply,
      Function.comp_apply,he'.self_of_nhds]
  · intro c x hx
    exact ((ha c x hx).sub ((hu' c x hx).smul (hp' c x hx))).contDiffWithinAt
  · intro c x hx
    have hzero : ∀ᶠ y in 𝓝 x, wdiv (om c) (fun z => J n (W c z)) y = 0 := by
      filter_upwards [c.openDom.mem_nhds hx] with y hy
      exact div_rotation_gradient ho c hy (hw c) (hu c) (hg c)
    have hdu : fderiv ℝ (u ∘ c.param) x (P c x) =
        variationCovector (om c) (W c) x (J n (W c x)) := by
      rw [← hg c x hx,← (he c x hx).1,J_apply]
      have h := (ho.1 c).2.2 x hx
      have hj := h.2.1 (W c x) (Complex.I • P c x)
      rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg] at hj
      have hai := h.1 (P c x + Complex.I • W c x)
      simp only [map_add,add_apply,h.1,add_zero,zero_add] at hai
      linarith only [hj,hai]
    have h1 := (hu' c x hx).differentiableAt (by simp)
    have h2 := (hp' c x hx).differentiableAt (by simp)
    have hpr : DifferentiableAt ℝ (fun z => (u ∘ c.param) z • P c z) x := h1.smul h2
    unfold R
    rw [wdiv_diff ((ha c x hx).differentiableAt (by simp)) hpr,
      wdiv_mul h1 h2,wdiv_anti_apply (density_log_smooth ho c hx) (hw' c x hx) hzero,
      hz c x hx,hdu,mul_zero,zero_add,add_sub_cancel_left]

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
