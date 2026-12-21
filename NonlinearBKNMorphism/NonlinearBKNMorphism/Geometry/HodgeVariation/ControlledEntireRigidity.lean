import NonlinearBKNMorphism.Geometry.HodgeVariation.HausdorffSmoothMarkedClasses
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContinuousMap unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

namespace Brody

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {f : ℂ → X} {ω : X → X → ℂ}

/-- Local bounds over neighborhoods of points of the target. -/
def Controlled (f : ℂ → X) : Prop :=
  ∀ x, ∃ (e : OpenPartialHomeomorph X ℂ) (M : ℝ), ∀ᶠ y in 𝓝 x,
    Adapted e y ∧ ∀ z, f z = y → AnalyticAt ℂ (e ∘ f) z ∧ ‖deriv (e ∘ f) z‖ ≤ M

def pull (ω : X → X → ℂ) (f : ℂ → X) (z : ℂ) :=
  ω (f z) (f z) * deriv ((chartAt ℂ (f z)) ∘ f) z

theorem control_chart (hc : Continuous f) (h : Controlled f) (x : X) :
    let a := chartAt ℂ x
    ∃ M : ℝ, ∀ᶠ y in 𝓝 x, y ∈ a.source ∧
      ∀ z, f z = y → AnalyticAt ℂ (a ∘ f) z ∧ ‖deriv (a ∘ f) z‖ ≤ M := by
  let a := chartAt ℂ x
  obtain ⟨e,M,he⟩ := h x
  let g := a ∘ e.symm
  have hg : AnalyticAt ℂ g (e x) := he.self_of_nhds.1.2.1
  have ht := (e.continuousAt he.self_of_nhds.1.1).tendsto
  have hb := hg.deriv.continuousAt.norm.tendsto.eventually_lt_const
    (lt_add_one ‖deriv g (e x)‖)
  refine ⟨(‖deriv g (e x)‖+1) * M,?_⟩
  filter_upwards [he,ht.eventually hb,ht.eventually hg.eventually_analyticAt,
    a.open_source.mem_nhds (mem_chart_source ℂ x)] with y hy hb' hg' ha
  refine ⟨ha,?_⟩
  rintro z rfl
  obtain ⟨h₁,h₂⟩ := hy.2 z rfl
  have h₃ : g ∘ (e ∘ f) =ᶠ[𝓝 z] a ∘ f := by
    filter_upwards [hc.continuousAt (e.open_source.mem_nhds hy.1.1)] with u hu
    exact congrArg a (e.left_inv hu)
  refine ⟨(hg'.comp (f := e ∘ f) h₁).congr h₃,?_⟩
  rw [← h₃.deriv_eq,deriv_comp z hg'.differentiableAt h₁.differentiableAt,norm_mul]
  exact mul_le_mul hb'.le h₂ (norm_nonneg _) (by positivity)

theorem change_pull (hc : Continuous f) (hω : IsHolomorphicDifferential ω)
    (hX : ComplexAtlas X) {x : X} {z : ℂ} (hx : f z ∈ (chartAt ℂ x).source)
    (ha : AnalyticAt ℂ ((chartAt ℂ x) ∘ f) z) :
    pull ω f z = ω x (f z) * deriv ((chartAt ℂ x) ∘ f) z := by
  let a := chartAt ℂ x
  let b := chartAt ℂ (f z)
  have hb := mem_chart_source ℂ (f z)
  have h₁ : b ∘ f =ᶠ[𝓝 z] (b ∘ a.symm) ∘ (a ∘ f) := by
    filter_upwards [hc.continuousAt (a.open_source.mem_nhds hx)] with u hu
    exact congrArg b (a.left_inv hu).symm
  have h₂ := hX x (f z) (f z) hx hb
  change ω (f z) (f z) * deriv (b ∘ f) z = _
  rw [h₁.deriv_eq,deriv_comp z h₂.differentiableAt ha.differentiableAt,← mul_assoc]
  exact congrArg (· * deriv (a ∘ f) z) (hω.2 x (f z) (f z) hx hb)

theorem pull_analytic (hc : Continuous f) (h : Controlled f)
    (hX : ComplexAtlas X) (hω : IsHolomorphicDifferential ω) (z : ℂ) :
    AnalyticAt ℂ (pull ω f) z := by
  let a := chartAt ℂ (f z)
  obtain ⟨M,hM⟩ := control_chart hc h (f z)
  have ha : AnalyticAt ℂ (a ∘ f) z := (hM.self_of_nhds.2 z rfl).1
  have hb := hω.1 (f z) (f z) (mem_chart_source ℂ (f z))
  apply ((hb.comp (f := a ∘ f) ha).mul ha.deriv).congr
  filter_upwards [hc.continuousAt.eventually hM] with w hw
  rw [change_pull hc hω hX hw.1 (hw.2 w rfl).1]
  exact congrArg (fun y => ω (f z) y * deriv (a ∘ f) w) (a.left_inv hw.1)

theorem pull_bounded [CompactSpace X] (hc : Continuous f) (h : Controlled f)
    (hX : ComplexAtlas X) (hω : IsHolomorphicDifferential ω) :
    Bornology.IsBounded (range (pull ω f)) := by
  let p := fun K : Set X => ∃ M : ℝ, ∀ z, f z ∈ K → ‖pull ω f z‖ ≤ M
  have hp : p univ := by
    refine isCompact_univ.induction_on (p := p) ?_ ?_ ?_ ?_
    · exact ⟨0,fun _ h => h.elim⟩
    · rintro s t hs ⟨M,hM⟩
      exact ⟨M,fun z hz => hM z (hs hz)⟩
    · rintro s t ⟨M,hM⟩ ⟨N,hN⟩
      exact ⟨max M N,fun z hz => hz.elim
        (fun h => le_max_of_le_left (hM z h)) (fun h => le_max_of_le_right (hN z h))⟩
    · intro x _
      obtain ⟨M,hM⟩ := control_chart hc h x
      let a := chartAt ℂ x
      let u := ω x ∘ a.symm
      have hu : AnalyticAt ℂ u (a x) := hω.1 x x (mem_chart_source ℂ x)
      let B := ‖u (a x)‖+1
      have hb := (a.continuousAt (mem_chart_source ℂ x)).eventually
        (hu.continuousAt.norm.tendsto.eventually_lt_const (lt_add_one _))
      refine ⟨{y | ∀ z, f z = y → ‖pull ω f z‖ ≤ B*M},mem_nhdsWithin_of_mem_nhds ?_,
        B*M,fun z hz => hz z rfl⟩
      filter_upwards [hM,hb] with y hy hh
      rintro z rfl
      obtain ⟨ha,hd⟩ := hy.2 z rfl
      have hs : ‖ω x (f z)‖ < B := by
        change ‖ω x (a.symm (a (f z)))‖ < B at hh
        rw [a.left_inv hy.1] at hh
        exact hh
      rw [change_pull hc hω hX hy.1 ha,norm_mul]
      exact mul_le_mul hs.le hd (norm_nonneg _) ((norm_nonneg _).trans hs.le)
  obtain ⟨M,hM⟩ := hp
  exact isBounded_iff_forall_norm_le.mpr ⟨M,fun _ ⟨z,hz⟩ => hz ▸ hM z (mem_univ _)⟩

end Brody
end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
end





open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContinuousMap unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas


namespace Brody

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {f : ℂ → X} {ω : X → X → ℂ}

variable [CompactSpace X] [PreconnectedSpace X]

omit [PreconnectedSpace X] in
theorem annihilator (hc : Continuous f) (h : Controlled f)
    (hX : ComplexAtlas X) (hg : GeometricGenusAtLeastTwo X) :
    ∃ ω : X → X → ℂ, IsHolomorphicDifferential ω ∧ (∃ y, ω y y ≠ 0) ∧
      ∀ z, pull ω f z = 0 := by
  obtain ⟨α,β,hα,hβ,hind⟩ := hg
  let a := pull α f 0
  let b := pull β f 0
  obtain ⟨c,d,hcd,hab⟩ : ∃ c d : ℂ, (c ≠ 0 ∨ d ≠ 0) ∧ c*a+d*b = 0 := by
    by_cases ha : a = 0
    · exact ⟨1,0,Or.inl one_ne_zero,by simp [ha]⟩
    · exact ⟨b,-a,Or.inr (neg_ne_zero.mpr ha),by ring⟩
  let ω := fun i x => c * α i x + d * β i x
  have hω : IsHolomorphicDifferential ω := differentialLinearCombination hα hβ c d
  have hd : Differentiable ℂ (pull ω f) :=
    fun z => (pull_analytic hc h hX hω z).differentiableAt
  refine ⟨ω,hω,hind c d hcd,fun z => ?_⟩
  rw [hd.apply_eq_apply_of_bounded (pull_bounded hc h hX hω) z 0]
  simpa only [pull,ω,add_mul,mul_assoc,a,b] using hab

omit [CompactSpace X] [PreconnectedSpace X] in
theorem map_nhds (hc : Continuous f) {x : X} {z : ℂ}
    (hx : f z ∈ (chartAt ℂ x).source) (ha : AnalyticAt ℂ ((chartAt ℂ x) ∘ f) z)
    (hd : deriv ((chartAt ℂ x) ∘ f) z ≠ 0) :
    Filter.map f (𝓝 z) = 𝓝 (f z) := by
  let e := chartAt ℂ x
  have he : f =ᶠ[𝓝 z] e.symm ∘ (e ∘ f) := by
    filter_upwards [hc.continuousAt (e.open_source.mem_nhds hx)] with w hw
    exact (e.left_inv hw).symm
  rw [Filter.map_congr he,Filter.map_map.symm,ha.hasStrictDerivAt.map_nhds_eq hd]
  change Filter.map e.symm (𝓝 (e (f z))) = _
  rw [e.symm.map_nhds_eq (e.map_source hx),e.left_inv hx]

theorem zero_derivative (hc : Continuous f) (hX : ComplexAtlas X)
    (hω : IsHolomorphicDifferential ω) (hn : ∃ y, ω y y ≠ 0)
    (hp : ∀ z, pull ω f z = 0) {x : X} {z : ℂ}
    (hx : f z ∈ (chartAt ℂ x).source) (ha : AnalyticAt ℂ ((chartAt ℂ x) ∘ f) z) :
    deriv ((chartAt ℂ x) ∘ f) z = 0 := by
  by_contra hd
  apply (differentialFiniteZeros hω hn).2 (f z)
  rw [← map_nhds hc hx ha hd,eventually_map]
  filter_upwards [ha.deriv.continuousAt.eventually_ne hd,ha.eventually_analyticAt,
    hc.continuousAt ((chartAt ℂ x).open_source.mem_nhds hx)] with w hw he hs
  have hz := hp w
  rw [change_pull hc hω hX hs he] at hz
  have hh := (mul_eq_zero.mp hz).resolve_right hw
  rw [← hω.2 (f w) x (f w) (mem_chart_source ℂ (f w)) hs,hh,zero_mul]

/-- A compact curve with two independent holomorphic differentials
admits no nonconstant entire curve with bounded coordinate derivatives. -/
theorem controlledConstant (hX : ComplexAtlas X) (hg : GeometricGenusAtLeastTwo X)
    (hc : Continuous f) (h : Controlled f) (z w : ℂ) : f z = f w := by
  obtain ⟨ω,hω,hn,hp⟩ := annihilator hc h hX hg
  suffices hloc : IsLocallyConstant f from hloc.apply_eq_of_preconnectedSpace z w
  refine (IsLocallyConstant.iff_eventually_eq f).mpr ?_
  intro x
  let e := chartAt ℂ (f x)
  obtain ⟨M,hM⟩ := control_chart hc h (f x)
  have he : ∀ᶠ y in 𝓝 x, f y ∈ e.source ∧ AnalyticAt ℂ (e ∘ f) y ∧
      deriv (e ∘ f) y = 0 := by
    filter_upwards [hc.continuousAt.eventually hM] with y hy
    have ha := (hy.2 y rfl).1
    exact ⟨hy.1,ha,zero_derivative hc hX hω hn hp hy.1 ha⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp he
  have h₁ : DifferentiableOn ℂ (e ∘ f) (Metric.ball x r) :=
    fun _ hy => (hs hy).2.1.differentiableAt.differentiableWithinAt
  have h₂ : EqOn (deriv (e ∘ f)) 0 (Metric.ball x r) := fun _ hy => (hs hy).2.2
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  exact e.injOn (hs hy).1 (mem_chart_source ℂ _) (Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball x r).isPreconnected h₁ h₂ hy (Metric.mem_ball_self hr))

end Brody
end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
end
