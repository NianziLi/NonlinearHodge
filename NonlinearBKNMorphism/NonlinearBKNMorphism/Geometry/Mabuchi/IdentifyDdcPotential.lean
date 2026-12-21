import NonlinearBKNMorphism.Geometry.Mabuchi.ChartDdcTesting
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveInLowDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
namespace ComplexFiberBundle.Geometry.Mabuchi.LocalPoisson

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {A : Forms n Y}

/-- For a continuous coefficient on a patch, smooth tests with support
in the patch determine all values there. -/
private lemma eqOn_of_patch_tests (c : Patch n Y) {D L : Coord n → ℝ}
    (hD : ContinuousOn D c.dom) (hL : ContinuousOn L c.dom)
    (he : ∀ ψ : Coord n → ℝ, Test c ψ →
      (∫ z, ψ z * D z ∂chartLebesgue n) = ∫ z, ψ z * L z ∂chartLebesgue n) :
    EqOn D L c.dom := by
  have hi : LocallyIntegrableOn (fun z => D z - L z) c.dom (chartLebesgue n) :=
    (hD.sub hL).locallyIntegrableOn c.openDom.measurableSet
  have ha : ∀ᵐ z ∂chartLebesgue n, z ∈ c.dom → D z - L z = 0 := by
    apply c.openDom.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi
    intro ψ hψ hk hs
    have hm (F : Coord n → ℝ) (hF : ContinuousOn F c.dom) :
        Integrable (fun z => ψ z * F z) (chartLebesgue n) := by
      have hc : ContinuousOn (fun z => ψ z * F z) (tsupport ψ) :=
        hψ.continuous.continuousOn.mul (hF.mono hs)
      exact (hc.integrableOn_compact hk).integrable_of_forall_notMem_eq_zero
        (fun z hz => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hz) _)
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub (hm D hD) (hm L hL), he ψ ⟨hψ,hk,hs⟩, sub_self]
  have hd : D =ᵐ[(chartLebesgue n).restrict c.dom] L := by
    rw [Filter.EventuallyEq, ae_restrict_iff' c.openDom.measurableSet]
    filter_upwards [ha] with z hz
    exact fun h => sub_eq_zero.mp (hz h)
  exact Measure.eqOn_open_of_ae_eq hd c.openDom hD hL

private lemma continuousOn_lie_coeff (hA : Kahler A) (V : holomorphicFields n Y)
    (c : Patch n Y) (a b : Coord n) :
    ContinuousOn (fun z => lieTwo (A c) (V.val c) z a b) c.dom := by
  have hc : ContinuousOn (fun z => exteriorOne (insertion A V c) z a b) c.dom := by
    intro z hz
    have hd := (smoothInsertion hA V c z hz).continuousAt_fderiv (by simp)
    have he (u v : Coord n) :
        ContinuousAt (fun w => fderiv ℝ (insertion A V c) w u v) z :=
      (hd.clm_apply continuousAt_const).clm_apply continuousAt_const
    exact ((he a b).sub (he b a)).continuousWithinAt
  exact hc.congr fun z hz => lie_formula hA V c z hz a b

private lemma continuousOn_ddc_coeff (g : smoothFunctions n Y)
    (c : Patch n Y) (a b : Coord n) :
    ContinuousOn (fun z => ddc g.val c z a b) c.dom := by
  intro z hz
  have h : ContDiffAt ℝ ∞ (g.val ∘ c.param) z :=
    (g.property.2 c).contDiffAt (c.openDom.mem_nhds hz)
  have h₁ : ContDiffAt ℝ ∞ (fderiv ℝ (g.val ∘ c.param)) z := h.fderiv_right (by simp)
  have h₂ := h₁.continuousAt_fderiv (by simp)
  have he (u v : Coord n) :
      ContinuousAt (fun w => fderiv ℝ (fderiv ℝ (g.val ∘ c.param)) w u v) z :=
    (h₂.clm_apply continuousAt_const).clm_apply continuousAt_const
  exact (((he b (Complex.I • a)).sub (he a (Complex.I • b))).div_const 2).continuousWithinAt

/-- A smooth representative of the weak potential satisfies the original
two-form equation at every point of the coordinate domain. Values of
either representative outside that domain are irrelevant. -/
theorem ddc_of_weak_representative (hA : Kahler A) (V : holomorphicFields n Y)
    (c : Patch n Y) (f : Y → ℝ)
    (_hF : LocallyIntegrableOn (f ∘ c.param) c.dom (chartLebesgue n))
    (hw : ∀ ψ : Coord n → ℝ, Test c ψ → ∀ a b,
      (∫ z, (f ∘ c.param) z * ddcFlat ψ z a b ∂chartLebesgue n) =
        ∫ z, ψ z * lieTwo (A c) (V.val c) z a b ∂chartLebesgue n)
    (g : smoothFunctions n Y)
    (hg : ∀ᵐ z ∂chartLebesgue n, z ∈ c.dom → (f ∘ c.param) z = (g.val ∘ c.param) z) :
    ∀ z ∈ c.dom, ∀ a b, ddc g.val c z a b = lieTwo (A c) (V.val c) z a b := by
  intro z hz a b
  refine eqOn_of_patch_tests c (continuousOn_ddc_coeff g c a b)
    (continuousOn_lie_coeff hA V c a b) ?_ hz
  intro ψ hψ
  have hs : ∀ w ∈ tsupport ψ, ContDiffAt ℝ ∞ (g.val ∘ c.param) w :=
    fun w hw => (g.property.2 c).contDiffAt (c.openDom.mem_nhds (hψ.2.2 hw))
  calc
    _ = ∫ w, (g.val ∘ c.param) w * ddcFlat ψ w a b ∂chartLebesgue n :=
      (ddcFlat_ibp hψ.1 hψ.2.1 hs a b).2.2
    _ = ∫ w, (f ∘ c.param) w * ddcFlat ψ w a b ∂chartLebesgue n := by
      apply integral_congr_ae
      filter_upwards [hg] with w he
      by_cases h : w ∈ c.dom
      · rw [he h]
      · have h0 : w ∉ tsupport (fun y => ddcFlat ψ y a b) :=
          fun ht => h (hψ.2.2 (ddcFlat_support ψ a b ht))
        have hv := image_eq_zero_of_notMem_tsupport h0
        change ddcFlat ψ w a b = 0 at hv
        rw [hv,mul_zero,mul_zero]
    _ = _ := hw ψ hψ a b

end ComplexFiberBundle.Geometry.Mabuchi.LocalPoisson
end
