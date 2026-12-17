import ComplexFiberBundle.Geometry.HodgeVariation.PoleGerms

noncomputable section
open Filter Topology Set Metric
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open SurfaceMarking
set_option maxHeartbeats 2400000

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type*}

namespace HolLine

def OrderAt (f : ℂ → ℂ) (z : ℂ) (m : ℤ) : Prop :=
  ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ h z ≠ 0 ∧
    ∀ᶠ w in 𝓝 z, w ≠ z ∨ m = 0 → f w = (w-z)^m * h w

theorem OrderAt.isolated {f : ℂ → ℂ} {z : ℂ} {m : ℤ} (h : OrderAt f z m) :
    ∀ᶠ w in 𝓝 z, f w = 0 → w = z := by
  obtain ⟨u,hu,hn,he⟩ := h
  filter_upwards [he,hu.continuousAt.eventually_ne hn] with w hw ht
  intro hw'
  by_contra hn'
  exact mul_ne_zero (zpow_ne_zero m (sub_ne_zero.mpr hn')) ht
    ((hw (Or.inl hn')).symm.trans hw')

theorem OrderAt.not_zero {f : ℂ → ℂ} {z : ℂ} {m : ℤ} (h : OrderAt f z m) :
    ¬ ∀ᶠ w in 𝓝 z, f w = 0 := by
  intro hz
  have he : ∀ᶠ w in 𝓝[≠] z, w = z :=
    (hz.mp h.isolated).filter_mono nhdsWithin_le_nhds
  obtain ⟨w,hw,hn⟩ := (he.and (show ∀ᶠ w in 𝓝[≠] z, w ≠ z from self_mem_nhdsWithin)).exists
  exact hn hw

theorem PoleAt.order {f : ℂ → ℂ} {z : ℂ} (h : PoleAt f z) : ∃ m, OrderAt f z m := by
  obtain ⟨a,b,ha,hna,hb,hb0,he⟩ := h
  have hn : ¬ ∀ᶠ w in 𝓝 z, b w = 0 := by
    intro hzero
    have ht : ∀ᶠ w in 𝓝 z, w = z := by
      filter_upwards [he,hzero,ha.continuousAt.eventually_ne hna] with w hw hz hw'
      by_contra hne
      have hh := hw hne
      rw [hz,zero_mul] at hh
      exact hw' hh.symm
    have ht' := ht.filter_mono (nhdsWithin_le_nhds (s := {z}ᶜ))
    obtain ⟨w,hw,hw'⟩ := (ht'.and
      (show ∀ᶠ w in 𝓝[≠] z, w ≠ z from self_mem_nhdsWithin)).exists
    exact hw' hw
  obtain ⟨d,u,hu,hnu,hfac⟩ := hb.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  have hd : d ≠ 0 := by
    intro hd
    have h := hfac.self_of_nhds
    rw [hd,pow_zero,one_smul,hb0] at h
    exact hnu h.symm
  refine ⟨-(d:ℤ),fun t => a t / u t,ha.div hu hnu,div_ne_zero hna hnu,?_⟩
  filter_upwards [he,hfac,hu.continuousAt.eventually_ne hnu] with w hw hf hw'
  intro he'
  have hn' := he'.resolve_right (by simpa using hd)
  have ht : b w = (w-z)^d * u w := hf
  have hb' : b w ≠ 0 := ht ▸ mul_ne_zero (pow_ne_zero d (sub_ne_zero.mpr hn')) hw'
  calc
    f w = a w / b w := (eq_div_iff hb').mpr ((mul_comm _ _).trans (hw hn'))
    _ = _ := by
      rw [ht,zpow_neg,zpow_natCast,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
      ring

theorem regular_order {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hn : ¬ ∀ᶠ w in 𝓝 z, f w = 0) :
    ∃ m, OrderAt f z m ∧ (m ≠ 0 → f z = 0) := by
  obtain ⟨d,u,hu,hnu,hfac⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  refine ⟨(d:ℤ),⟨u,hu,hnu,?_⟩,?_⟩
  · filter_upwards [hfac] with w hw
    intro _
    rw [zpow_natCast]
    exact hw
  · intro hd
    have ht : d ≠ 0 := by exact_mod_cast hd
    have h : f z = (z-z)^d * u z := hfac.self_of_nhds
    rw [h,sub_self,zero_pow ht,zero_mul]

namespace LocalForms
variable {B : HolLine X ι} {f : ι → X → ℂ} {S : Set X}
    (h : B.LocalForms f S) {i j : ι} {x : X}

include h in
theorem zero_iff (hi : x ∈ B.U i) (hj : x ∈ B.U j) : f i x = 0 ↔ f j x = 0 := by
  rw [h.1 i j x hi hj,mul_eq_zero]
  exact or_iff_right (B.nonzero i j x hi hj)

include h in
theorem order_change {m : ℤ} (hi : x ∈ B.U i) (hj : x ∈ B.U j)
    (hm : OrderAt (f j ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) m) :
    OrderAt (f i ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) m := by
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  obtain ⟨u,hu,hnu,he⟩ := hm
  have hn : (B.g i j ∘ e.symm) (e x) ≠ 0 := by
    rw [Function.comp_apply,e.left_inv hx]
    exact B.nonzero _ _ _ hi hj
  refine ⟨_,(B.hol _ _ _ hi hj).mul hu,mul_ne_zero hn hnu,?_⟩
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hx] using (e.continuousAt_symm (e.map_source hx)).tendsto
  filter_upwards [he,ht.eventually ((B.op i).mem_nhds hi),
    ht.eventually ((B.op j).mem_nhds hj)] with w hw hwi hwj
  intro hw'
  have he' : f j (e.symm w) = (w-e x)^m * u w := hw hw'
  change f i (e.symm w) = (w-e x)^m * (B.g i j (e.symm w) * u w)
  rw [h.1 i j _ hwi hwj,he',mul_left_comm]

end LocalForms
end HolLine
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
