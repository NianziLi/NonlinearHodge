import ComplexFiberBundle.Geometry.Mabuchi.EndpointComparison
import ComplexFiberBundle.Geometry.Mabuchi.ChordHessian
import ComplexFiberBundle.Geometry.Mabuchi.WeakEnvelope

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.EndpointComparison

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
  [ChartedSpace (Coord n) Y] {Ω A B : Forms n Y}
  {u v : Y → ℝ} {μ : Measure Y}

omit [TopologicalSpace Y] in
theorem midpoint_ae [IsFiniteMeasure μ] {a b m : Y → ℝ}
    (hi : Integrable (fun x => a x + b x - 2 * m x) μ)
    (hc : ∀ x, 2 * m x ≤ a x + b x)
    (hp : ∀ ε : ℝ, 0 < ε → Nonempty (Bounds μ a b m ε)) :
    ∀ᵐ x ∂μ, 2 * m x = a x + b x := by
  have he : (∫ x, a x + b x - 2 * m x ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg (fun x => sub_nonneg.mpr (hc x)))
    by_contra! h
    let d := ∫ x, a x + b x - 2 * m x ∂μ
    let c := 1 + 4 * μ.real univ
    have hm : 0 ≤ μ.real univ := measureReal_nonneg
    have hc' : 0 < c := by dsimp [c]; linarith
    obtain ⟨H⟩ := hp (d/2/c) (div_pos (half_pos h) hc')
    have hb : d ≤ c * (d/2/c) := H.chord_estimate hi
    rw [mul_div_cancel₀ _ hc'.ne'] at hb
    exact (not_lt_of_ge hb) (half_lt_self h)
  filter_upwards [(integral_eq_zero_iff_of_nonneg
    (fun x => sub_nonneg.mpr (hc x)) hi).mp he] with x hx
  exact (sub_eq_zero.mp hx).symm

theorem dense_patch {D : Set Y} (hd : Dense D) (c : Patch n Y)
    (z : Coord n) (hz : z ∈ c.dom) :
    z ∈ closure {x | x ∈ c.dom ∧ c.param x ∈ D} := by
  obtain ⟨r,hr⟩ := c.inverse
  have ht : Tendsto r (𝓝 (c.param z)) (𝓝 z) := by
    simpa only [(hr z hz).1] using (hr z hz).2.continuousAt.tendsto
  rw [mem_closure_iff_nhds]
  intro U hU
  have hp : r ⁻¹' U ∈ 𝓝 (c.param z) := ht hU
  have hn := inter_mem hp (c.openImage.mem_nhds
    (show c.param z ∈ c.param '' c.dom from ⟨z,hz,rfl⟩))
  obtain ⟨y,⟨hy,⟨x,hx,rfl⟩⟩,hdx⟩ := mem_closure_iff_nhds.mp (hd (c.param z)) _ hn
  exact ⟨x,by simpa only [mem_preimage,(hr x hx).1] using hy,hx,hdx⟩

/-- Touching the arithmetic chord at the midpoint on a dense subset forces
equality of the endpoint forms. Only the local smooth upper test is used. -/
theorem forms_of_contact
    (hu : SmoothPotential (n := n) u) (hv : SmoothPotential (n := n) v)
    (ha : Kahler A) (hb : Kahler B)
    (hA : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      A c z a b = Ω c z a b + ddc u c z a b)
    (hB : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      B c z a b = Ω c z a b + ddc v c z a b)
    {F : ℝ → Y → ℝ}
    (upper : ∀ t ∈ Ioo (0:ℝ) 1, ∀ y, F t y ≤ (1-t)*u y + t*v y)
    (test : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ f : ℝ × Coord n → ℝ,
      ContDiffAt ℝ ∞ f (1/2,z) →
      IsLocalMax (WeakGeodesic.localPath c F - f) (1/2,z) →
      WeakGeodesic.Mixed Ω c f (1/2,z))
    (touch : Dense {y | 2 * F (1/2) y = u y + v y}) : A = B := by
  have hder (c : Patch n Y) (z) (hz : z ∈ c.dom) :
      fderiv ℝ (v ∘ c.param) z = fderiv ℝ (u ∘ c.param) z := by
    let D := {x | x ∈ c.dom ∧ (2 * F (1/2) (c.param x) = u (c.param x) + v (c.param x))}
    have hzD : z ∈ closure D := dense_patch touch c z hz
    have : NeBot (𝓝[D] z) := mem_closure_iff_nhdsWithin_neBot.mp hzD
    have diff (q : Y → ℝ) (hq : SmoothPotential (n := n) q) :
        ContinuousAt (fderiv ℝ (q ∘ c.param)) z :=
      (((hq.2 c).contDiffAt (c.openDom.mem_nhds hz)).fderiv_right
        (m := 1) (by simp)).continuousAt
    refine tendsto_nhds_unique_of_eventuallyEq ((diff v hv).continuousWithinAt (s := D))
      ((diff u hu).continuousWithinAt (s := D)) ?_
    filter_upwards [self_mem_nhdsWithin] with x h
    obtain ⟨hx,he⟩ := h
    let p : ℝ × Coord n := (1/2,x)
    let f := chord (u ∘ c.param) (v ∘ c.param)
    have h1 := (hu.2 c).contDiffAt (c.openDom.mem_nhds hx)
    have h2 := (hv.2 c).contDiffAt (c.openDom.mem_nhds hx)
    have hf : ContDiffAt ℝ ∞ f p :=
      (contDiffAt_const.sub contDiffAt_fst |>.mul (h1.comp p contDiffAt_snd)).add
        (contDiffAt_fst.mul (h2.comp p contDiffAt_snd))
    have hm : IsLocalMax (WeakGeodesic.localPath c F - f) p := by
      have hpi : p.1 ∈ Ioo (0:ℝ) 1 := by norm_num [p]
      have hl : ∀ᶠ q : ℝ × Coord n in 𝓝 p, q.1 ∈ Ioo (0:ℝ) 1 :=
        continuousAt_fst (isOpen_Ioo.mem_nhds hpi)
      filter_upwards [hl] with q hq
      change F q.1 (c.param q.2) - ((1 - q.1) * u (c.param q.2) + q.1 * v (c.param q.2)) ≤
        F (1/2) (c.param x) - ((1 - 1/2) * u (c.param x) + 1/2 * v (c.param x))
      linarith only [he,upper q.1 hq (c.param q.2)]
    have H : WeakGeodesic.Mixed Ω c f p := test c x hx f hf hm
    apply no_mixed_term (q := p) h1 h2
    intro w
    refine ⟨2 * Ω c x w (Complex.I • w) +
      fderiv ℝ (fderiv ℝ f) p (0,Complex.I • w) (0,Complex.I • w),fun r => ?_⟩
    rw [add_right_comm]
    exact H r 0 w
  funext c z
  by_cases hz : z ∈ c.dom
  · have he : fderiv ℝ (v ∘ c.param) =ᶠ[𝓝 z] fderiv ℝ (u ∘ c.param) := by
      filter_upwards [c.openDom.mem_nhds hz] with x hx using hder c x hx
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    rw [hA c z hz,hB c z hz]
    simp only [ddc,he.fderiv_eq]
  · rw [(ha.1 c).2.1 z hz,(hb.1 c).2.1 z hz]

end ComplexFiberBundle.Geometry.Mabuchi.EndpointComparison
end
