import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKVelocityDivergence
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKAntiDivergence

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

variable {om : Forms n Y} {W : Patch n Y → Coord n → Coord n} {u : Y → ℝ}

theorem density_log_smooth (ho : Kahler om) (c : Patch n Y) {x : Coord n}
    (hx : x ∈ c.dom) : ContDiffAt ℝ ∞ (logDens (om c)) x :=
  (densityContDiffAt (ho.1 c) c.openDom hx).log
    (localDensity_pos _ (((ho.1 c).2.2 x hx).2.2.1)).ne'

theorem variation_smooth (ho : Kahler om)
    (hw : ∀ c, ContDiffOn ℝ ∞ (W c) c.dom)
    (c : Patch n Y) {x : Coord n} (hx : x ∈ c.dom) :
    ContDiffAt ℝ ∞ (variationCovector (om c) (W c)) x := by
  have ha := density_log_smooth ho c hx
  have hW := (hw c).contDiffAt (c.openDom.mem_nhds hx)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (wdiv (om c) (W c))) x :=
    (wdiv_smooth ha hW).fderiv_right (by simp)
  exact ((contDiffAt_const (c := -(2:ℝ)⁻¹)).smul
    (hd.clm_comp (contDiffAt_const (c := J n)))).sub
      ((curv_smooth ha).clm_apply hW)

theorem variation_change (ho : Kahler om)
    (hl : PoissonFieldLaw W) (hw : ∀ c, ContDiffOn ℝ ∞ (W c) c.dom)
    (hu : ∀ c : Patch n Y, ContDiffOn ℝ ∞ (u ∘ c.param) c.dom)
    (hg : ∀ c : Patch n Y, ∀ z ∈ c.dom, ∀ v,
      om c z (W c z) (J n v) = fderiv ℝ (u ∘ c.param) z v)
    (c d : Patch n Y) (x : Coord n) (g : Coord n → Coord n)
    (hx : x ∈ c.dom) (hy : g x ∈ d.dom) (hd : DifferentiableAt ℂ g x)
    (he : ∀ᶠ z in 𝓝 x, c.param z = d.param (g z)) (v : Coord n) :
    variationCovector (om c) (W c) x v =
    variationCovector (om d) (W d) (g x) (fderiv ℝ g x v) := by
  have ha (a : Patch n Y) (z) (hz : z ∈ a.dom) (b : Coord n) :
      wdiv (om a) (fun y => antiPart (fderiv ℝ (W a) y) b) z =
      variationCovector (om a) (W a) z (J n b) := by
    apply anti_divergence (density_log_smooth ho a hz)
      ((hw a).contDiffAt (a.openDom.mem_nhds hz))
    filter_upwards [a.openDom.mem_nhds hz] with y hy'
    exact div_rotation_gradient ho a hy' (hw a) (hu a) (hg a)
  have h := anti_wdiv_change ho hl hw c d x g hx hy hd he (J n v)
  have hJ : fderiv ℝ g x (J n v) = J n (fderiv ℝ g x v) := antiTransition_linear hd v
  rw [ha c x hx,ha d (g x) hy,hJ,J_sq,J_sq,map_neg,map_neg] at h
  exact neg_inj.mp h

/-- Raising the index of the curvature variation produces a global
smooth field, with the stated divergence in every holomorphic chart. -/
theorem variation_dual (ho : Kahler om)
    (hl : PoissonFieldLaw W) (hw : ∀ c, ContDiffOn ℝ ∞ (W c) c.dom)
    (hu : ∀ c : Patch n Y, ContDiffOn ℝ ∞ (u ∘ c.param) c.dom)
    (hg : ∀ c : Patch n Y, ∀ z ∈ c.dom, ∀ v,
      om c z (W c z) (J n v) = fderiv ℝ (u ∘ c.param) z v) :
    ∃ P : Patch n Y → Coord n → Coord n, PoissonFieldLaw P ∧
      (∀ c, ContDiffOn ℝ ∞ (P c) c.dom) ∧
      ∀ c : Patch n Y, ∀ x ∈ c.dom,
        om c x (P c x) = variationCovector (om c) (W c) x ∧
        wdiv (om c) (P c) x =
          traceA (om c x) (localExterior (variationCovector (om c) (W c)) x) := by
  let P (c : Patch n Y) (z : Coord n) :=
    ContinuousLinearMap.inverse (om c z) (variationCovector (om c) (W c) z)
  have hi (A : Bilinear n) (h : A.IsInvertible) (p : Covector n) :
      A (ContinuousLinearMap.inverse A p) = p := by
    obtain ⟨e,rfl⟩ := h
    rw [ContinuousLinearMap.inverse_equiv]
    exact e.apply_symm_apply p
  have hp (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) :
      om c x (P c x) = variationCovector (om c) (W c) x :=
    hi _ (kahler_invertible ho c hx) _
  have hP (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) : ContDiffAt ℝ ∞ (P c) x := by
    have hv : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (om c x) :=
      (kahler_invertible ho c hx).contDiffAt_map_inverse
    exact (hv.comp x ((ho.1 c).1.contDiffAt (c.openDom.mem_nhds hx))).clm_apply
      (variation_smooth ho hw c hx)
  refine ⟨P,?_,fun c x hx => (hP c x hx).contDiffWithinAt,?_⟩
  · intro c d x g hx hy hd he
    let T := fderiv ℝ g x
    have hT (a v : Coord n) : om c x a v = om d (g x) (T a) (T v) :=
      ho.2 c d x g hx hy hd he a v
    have hinj : Function.Injective T.toLinearMap := by
      intro a v hav
      change T a = T v at hav
      by_contra hne
      have h := (((ho.1 c).2.2 x hx).2.2.1 (a-v) (sub_ne_zero.mpr hne))
      rw [hT,map_sub T,hav,sub_self,map_zero] at h
      exact (lt_irrefl (0 : ℝ)) h
    have hsurj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hinj
    have hpair (v : Coord n) : om d (g x) (T (P c x)) v = om d (g x) (P d (g x)) v := by
      obtain ⟨a,rfl⟩ := hsurj v
      rw [← hT,hp c x hx,hp d _ hy]
      exact variation_change ho hl hw hu hg c d x g hx hy hd he a
    change T (P c x) = P d (g x)
    by_contra hne
    have h := (((ho.1 d).2.2 (g x) hy).2.2.1 _ (sub_ne_zero.mpr hne))
    rw [map_sub,sub_apply,hpair,sub_self] at h
    exact (lt_irrefl (0 : ℝ)) h
  · intro c x hx
    have h : (fun z => om c z (P c z)) =ᶠ[𝓝 x] variationCovector (om c) (W c) :=
      by filter_upwards [c.openDom.mem_nhds hx] with y hy using hp c y hy
    refine ⟨hp c x hx,?_⟩
    rw [wdiv_trace ho c hx (hP c x hx),localExterior,localExterior,h.fderiv_eq]

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
