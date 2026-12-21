import NonlinearBKNMorphism.Geometry.Correspondence.GroupLogarithm
import NonlinearBKNMorphism.Geometry.Correspondence.TotallyReal

/-!
# Uniqueness from a real form in exponential coordinates

The tangent hypothesis on a real form passes through a local
logarithm. Entire functions of the exponential parameter are therefore
determined by their values on the real form.
-/

noncomputable section
namespace NonlinearBKNMorphism.GroupAtlas

open NonlinearHodge.PaperGeometry Filter Set
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem map_tangent {A : Set E} {B : Set F} {x v : E} {f : E → F}
    (h : v ∈ TotallyReal.tangent A x) (hf : DifferentiableAt ℂ f x)
    (hm : ∀ᶠ y in 𝓝 x, y ∈ A → f y ∈ B) :
    fderiv ℂ f x v ∈ TotallyReal.tangent B (f x) := by
  classical
  obtain ⟨γ,rfl,hγ,hd⟩ := h
  let c (t : ℝ) := if f (γ t) ∈ B then f (γ t) else f (γ 0)
  have h₀ := hm.self_of_nhds (hγ 0)
  refine ⟨c,by simp [c],fun t => by unfold c; split <;> assumption,?_⟩
  apply ((hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hd).congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually hm] with t ht
  exact ite_eq_left (ht (hγ t))

theorem tangent_univ (x v : E) : v ∈ TotallyReal.tangent univ x := by
  refine ⟨fun t : ℝ => x + t • v,by simp,fun _ => mem_univ _,?_⟩
  simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)

namespace Law

variable [FiniteDimensional ℂ E] [CompleteSpace E]
    (G : Law E) (b : G.LocalLog) {A : Set E}

local notation "T" => tangent G.S G.e

def RealSpan (A : Set E) : Prop :=
  ∀ x ∈ A, ∀ v ∈ TotallyReal.tangent G.S x,
    ∃ a ∈ TotallyReal.tangent A x, ∃ d ∈ TotallyReal.tangent A x,
      v = a + Complex.I • d

include b in
theorem local_span (haS : A ⊆ G.S) (h : G.RealSpan A) :
    ∀ᶠ x in 𝓝 (0 : T), G.exponential x ∈ A → ∀ v : T,
      ∃ a ∈ TotallyReal.tangent (G.exponential ⁻¹' A) x,
        ∃ d ∈ TotallyReal.tangent (G.exponential ⁻¹' A) x, v = a + Complex.I • d := by
  have hd : ∀ᶠ y in 𝓝 G.e, DifferentiableAt ℂ b.log y := by
    filter_upwards [b.diff.eventually (by simp)] with y hy using hy.differentiableAt one_ne_zero
  have he : Tendsto G.exponential (𝓝 0) (𝓝 G.e) := by
    simpa only [G.exp_zero] using (G.exp_diff 0).continuousAt.tendsto
  have hr : ∀ᶠ y in 𝓝 G.e, y ∈ A → G.exponential (b.log y) ∈ A := by
    filter_upwards [b.right] with y hy ha
    rw [hy (haS ha)]
    exact ha
  filter_upwards [eventually_eventually_nhds.mpr b.left,he.eventually hd,
    he.eventually (eventually_eventually_nhds.mpr hr)] with x hx hd' hr' hA v
  have ht := map_tangent (B := G.S) (tangent_univ x v) (G.exp_diff x)
    (Eventually.of_forall fun z _ => G.exp_mem z)
  obtain ⟨a,ha,d,hd₁,eq⟩ := h _ hA _ ht
  have l : b.log ∘ G.exponential =ᶠ[𝓝 x] id := hx
  have dl := l.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ (show DifferentiableAt ℂ b.log (G.exponential x) from by assumption)
    (G.exp_diff x), fderiv_id] at dl
  have m (w : E) (hw : w ∈ TotallyReal.tangent A (G.exponential x)) :
      fderiv ℂ b.log (G.exponential x) w ∈ TotallyReal.tangent (G.exponential ⁻¹' A) x := by
    have e := map_tangent (B := G.exponential ⁻¹' A) hw
      (show DifferentiableAt ℂ b.log (G.exponential x) from by assumption) hr'
    rwa [hx.self_of_nhds] at e
  refine ⟨_,m a ha,_,m d hd₁,?_⟩
  have h₀ := DFunLike.congr_fun dl v
  rw [ContinuousLinearMap.comp_apply,eq,map_add,map_smul] at h₀
  exact h₀.symm

/-- Local vanishing on a real form determines the entire map in
exponential coordinates. -/
theorem real_unique (haS : A ⊆ G.S) (he : G.e ∈ A) (h : G.RealSpan A)
    {f : T → ℂ} (hf : Differentiable ℂ f)
    (hz : ∀ v, G.exponential v ∈ A → f v = 0) : ∀ v, f v = 0 := by
  obtain ⟨c⟩ := G.exists_log
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (G.local_span c haS h)
  have hu := TotallyReal.eq_zero (A := G.exponential ⁻¹' A) Metric.isOpen_ball
    (convex_ball (0 : T) r).isPreconnected
    ⟨0,by simp [he], Metric.mem_ball_self hr⟩ hf.differentiableOn
    (fun x hx => hz x hx.1) (fun x hx => hr' hx.2 hx.1)
  have ha := MultiComplexRegularity.differentiableOn_analyticOnNhd isOpen_univ
    hf.differentiableOn
  have h0 : f =ᶠ[𝓝 0] 0 :=
    (Metric.eventually_nhds_iff.mpr ⟨r,hr,fun x hx => hu x hx⟩)
  exact fun v => ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ _) h0 (mem_univ v)

def chart (x : E) (v : T) := G.M x (G.exponential v)

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
theorem chart_zero (x : E) : G.chart x 0 = x := by rw [chart,G.exp_zero,G.right]

theorem chart_mem {x : E} (hx : x ∈ G.S) (v : T) : G.chart x v ∈ G.S :=
  G.closed x hx _ (G.exp_mem v)

omit [FiniteDimensional ℂ E] in
theorem chart_continuous (x : E) : Continuous (G.chart x) :=
  (G.M x).continuous.comp G.exp_diff.continuous

variable (inv : ∀ x ∈ G.S, ∃ y ∈ G.S, G.M y x = G.e ∧ ∀ z, G.M x (G.M y z) = z)

include inv in
theorem chart_nhds {x : E} (hx : x ∈ G.S) :
    ∀ᶠ y in 𝓝 x, y ∈ G.S → y ∈ range (G.chart x) := by
  obtain ⟨l,hl,he,hi⟩ := inv x hx
  obtain ⟨c⟩ := G.exists_log
  have h : Tendsto (G.M l) (𝓝 x) (𝓝 G.e) := by
    rw [← he]
    exact (G.M l).continuous.continuousAt
  filter_upwards [h.eventually c.right] with y hy hS
  exact ⟨c.log (G.M l y),by rw [chart,hy (G.closed _ hl _ hS),hi]⟩

include inv in
theorem identity (hS : IsPreconnected G.S)
    (haS : A ⊆ G.S) (he : G.e ∈ A) (h : G.RealSpan A)
    {f : E → ℂ} (hf : ∀ x ∈ G.S, Differentiable ℂ (f ∘ G.chart x))
    (hz : ∀ a ∈ A, f a = 0) :
    ∀ x ∈ G.S, f x = 0 := by
  let V := {x | ∀ᶠ y in 𝓝 x, y ∈ G.S → f y = 0}
  have op : IsOpen V := isOpen_iff_mem_nhds.mpr fun _ hx => eventually_eventually_nhds.mpr hx
  have zchart (x : E) (hx : x ∈ G.S) (h0 : ∀ v, f (G.chart x v) = 0) : x ∈ V := by
    show ∀ᶠ y in 𝓝 x, y ∈ G.S → f y = 0
    filter_upwards [G.chart_nhds inv hx] with y hy hS'
    obtain ⟨v,rfl⟩ := hy hS'
    exact h0 v
  have h₀ : G.e ∈ V := by
    apply zchart _ G.unit
    apply G.real_unique haS he h (hf G.e G.unit)
    intro v hv
    apply hz
    rwa [chart,G.left]
  have stay (x : E) (hx : x ∈ G.S) (hxv : x ∉ V) :
      ∀ᶠ y in 𝓝 x, y ∈ G.S → y ∉ V := by
    filter_upwards [G.chart_nhds inv hx] with y hy hy' hv
    obtain ⟨v,rfl⟩ := hy hy'
    have ha := MultiComplexRegularity.differentiableOn_analyticOnNhd isOpen_univ
      (hf x hx).differentiableOn
    have e : f ∘ G.chart x =ᶠ[𝓝 v] 0 := by
      filter_upwards [(G.chart_continuous x).continuousAt.eventually
        (show ∀ᶠ z in 𝓝 (G.chart x v), z ∈ G.S → f z = 0 from hv)] with w hw
      exact hw (G.chart_mem hx w)
    exact hxv (zchart x hx (fun w => ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ _) e (mem_univ w)))
  let U := {x | ∀ᶠ y in 𝓝 x, y ∈ G.S → y ∉ V}
  have ou : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ hx => eventually_eventually_nhds.mpr hx
  have cover : G.S ⊆ V ∪ U := fun x hx => or_iff_not_imp_left.mpr (stay x hx)
  intro x hx
  by_cases h' : x ∈ V
  · exact (show ∀ᶠ y in 𝓝 x, y ∈ G.S → f y = 0 from h').self_of_nhds hx
  obtain ⟨y,hy,hv,hu⟩ := hS V U op ou cover ⟨_,G.unit,h₀⟩ ⟨x,hx,stay x hx h'⟩
  exact False.elim ((show ∀ᶠ z in 𝓝 y, z ∈ G.S → z ∉ V from hu).self_of_nhds hy hv)

end Law
end NonlinearBKNMorphism.GroupAtlas
