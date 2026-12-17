import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith

noncomputable section
open Set Metric Filter
open scoped Manifold Topology
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ,ℂ) ⊤ S]

lemma change_chart_analytic (a b : S) {x : S} (ha : x ∈ (chartAt ℂ a).source)
    (hb : x ∈ (chartAt ℂ b).source) :
    AnalyticAt ℂ (chartAt ℂ b ∘ (chartAt ℂ a).symm) (chartAt ℂ a x) := by
  have hh : (chartAt ℂ a).symm (chartAt ℂ a x) ∈ (chartAt ℂ b).source :=
    by rw [(chartAt ℂ a).left_inv ha]; exact hb
  have h : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ⊤
      (chartAt ℂ b ∘ (chartAt ℂ a).symm) (chartAt ℂ a x) :=
    ((contMDiffOn_chart (I := 𝓘(ℂ,ℂ)) (n := ⊤) (x := b)).contMDiffAt
      ((chartAt ℂ b).open_source.mem_nhds hh)).comp _
      ((contMDiffOn_chart_symm (I := 𝓘(ℂ,ℂ)) (n := ⊤) (x := a)).contMDiffAt
        ((chartAt ℂ a).open_target.mem_nhds ((chartAt ℂ a).map_source ha)))
  exact (contMDiffAt_iff_contDiffAt.mp h).analyticAt

lemma change_chart_deriv (a b : S) {x : S} (ha : x ∈ (chartAt ℂ a).source)
    (hb : x ∈ (chartAt ℂ b).source) :
    deriv (chartAt ℂ b ∘ (chartAt ℂ a).symm) (chartAt ℂ a x) ≠ 0 := by
  let e := chartAt ℂ a
  let d := chartAt ℂ b
  let f := d ∘ e.symm
  let g := e ∘ d.symm
  have hx : f (e x) = d x := congrArg d (e.left_inv ha)
  have hg : DifferentiableAt ℂ g (f (e x)) := by
    rw [hx]
    exact (change_chart_analytic b a hb ha).differentiableAt
  have hf : DifferentiableAt ℂ f (e x) := (change_chart_analytic a b ha hb).differentiableAt
  have ht : e.symm (e x) ∈ d.source := by rw [e.left_inv ha]; exact hb
  have hid : (g ∘ f) =ᶠ[𝓝 (e x)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source ha),
      (e.continuousAt_symm (e.map_source ha)) (d.open_source.mem_nhds ht)] with z hz hz'
    change e (d.symm (d (e.symm z))) = z
    rw [d.left_inv hz',e.right_inv hz]
  have he := (hg.hasDerivAt.comp (e x) hf.hasDerivAt).congr_of_eventuallyEq hid.symm
  have eq := he.unique (hasDerivAt_id (e x))
  intro h
  change deriv f (e x) = 0 at h
  simp [h] at eq

/-- Uniform estimates on *secants* near the center, not just radial
difference quotients with one endpoint fixed. -/
lemma strict_secants {f : ℂ → ℂ} {z d : ℂ} (hf : HasStrictDerivAt f d z) (hd : d ≠ 0) :
    ∃ U ∈ 𝓝 z, ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      ‖(f u - f v) - d * (u - v)‖ < ‖d * (u - v)‖ := by
  have hd' : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have h := hf.hasStrictFDerivAt.isLittleO.def (half_pos hd')
  rw [nhds_prod_eq] at h
  obtain ⟨A,hA,B,hB,h'⟩ := Filter.mem_prod_iff.mp h
  refine ⟨A ∩ B,inter_mem hA hB,?_⟩
  intro u hu v hv hn
  have h₁ : ‖(f u - f v) - d * (u-v)‖ ≤ ‖d‖/2 * ‖u-v‖ := by
    have hk := h' (show (u,v) ∈ A ×ˢ B from ⟨hu.1,hv.2⟩)
    simpa only [Set.mem_ofPred_eq,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,mul_comm (u-v)] using hk
  rw [norm_mul d (u-v)]
  exact h₁.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hd')
    (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))

theorem chart_secants (a b : S) {x : S} (ha : x ∈ (chartAt ℂ a).source)
    (hb : x ∈ (chartAt ℂ b).source) :
    ∃ (d : ℂ) (U : Set S), d ≠ 0 ∧ U ∈ 𝓝 x ∧
      ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      ‖(chartAt ℂ b u - chartAt ℂ b v) - d * (chartAt ℂ a u - chartAt ℂ a v)‖ <
        ‖d * (chartAt ℂ a u - chartAt ℂ a v)‖ := by
  let e := chartAt ℂ a
  let g := chartAt ℂ b
  let d := deriv (g ∘ e.symm) (e x)
  have hd : d ≠ 0 := change_chart_deriv a b ha hb
  obtain ⟨A,hA,h⟩ := strict_secants (change_chart_analytic a b ha hb).hasStrictDerivAt hd
  refine ⟨d,e.source ∩ e ⁻¹' A,hd,inter_mem (e.open_source.mem_nhds ha)
    (e.continuousAt ha hA),?_⟩
  intro u hu v hv hn
  have h₁ := h (e u) hu.2 (e v) hv.2 (fun eq => hn (e.injOn hu.1 hv.1 eq))
  change ‖(g (e.symm (e u)) - g (e.symm (e v))) - d * (e u - e v)‖ < ‖d * (e u - e v)‖ at h₁
  rw [e.left_inv hu.1,e.left_inv hv.1] at h₁
  exact h₁

open scoped unitInterval

/-- A compact family of nonzero secants stays close to the initial
secant, uniformly in the direction parameter. -/
theorem uniform_secant {X : Type*} [TopologicalSpace X]
    (a : X → I → ℂ) (x : X) (h : Continuous (Function.uncurry a))
    (hx : ∀ s, a x s ≠ 0) : ∀ᶠ y in 𝓝 x, ∀ t, ‖a y t - a x t‖ < ‖a x t‖ := by
  let U := {p : X × I | ‖a p.1 p.2 - a x p.2‖ < ‖a x p.2‖}
  have hc : Continuous (fun p : X × I => a x p.2) :=
    h.comp (continuous_const.prodMk continuous_snd)
  have ho : IsOpen U := isOpen_lt (h.sub hc).norm hc.norm
  have hs : ({x} : Set X) ×ˢ (univ : Set I) ⊆ U := by
    rintro ⟨y,t⟩ ⟨(he : y = x),_⟩
    subst y
    change ‖a x t - a x t‖ < ‖a x t‖
    rw [sub_self,norm_zero]
    exact norm_pos_iff.mpr (hx t)
  obtain ⟨A,B,hA,hB,h₁,h₂,h₃⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ ho hs
  filter_upwards [hA.mem_nhds (h₁ rfl)] with y hy
  exact fun t => h₃ (show (y,t) ∈ A ×ˢ B from ⟨hy,h₂ (mem_univ t)⟩)

/-- The comparison properties of angular displacement along a nonvanishing
path from a vector to its negative. -/
structure SecantLaw where
  angle : (I → ℂ) → ℝ
  nz : ∀ {a : I → ℂ}, Continuous a → (∀ t, a t ≠ 0) → a 1 = -a 0 → angle a ≠ 0
  flip : ∀ {a : I → ℂ}, Continuous a → (∀ t, a t ≠ 0) → a 1 = -a 0 →
    angle (fun t => -a (σ t)) = -angle a
  eq : ∀ {a b : I → ℂ}, Continuous a → (∀ t, a t ≠ 0) → a 1 = -a 0 →
    Continuous b → (∀ t, b t ≠ 0) → b 1 = -b 0 →
    ∀ {d : ℂ}, d ≠ 0 → (∀ t, ‖b t - d * a t‖ < ‖d * a t‖) → angle b = angle a

variable (L : SecantLaw)

theorem loc_const_of_eventually {X : Type*} [TopologicalSpace X] {Y : Type*}
    (g : X → Y) (he : ∀ x, ∀ᶠ y in 𝓝 x, g y = g x) : IsLocallyConstant g := by
  intro V
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  filter_upwards [he x] with y hy
  exact (show g y ∈ V from hy ▸ (show g x ∈ V from hx))

theorem SecantLaw.family {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (a : X → I → ℂ) (h : Continuous (Function.uncurry a)) (hn : ∀ x t, a x t ≠ 0)
    (he : ∀ x, a x 1 = -a x 0) (x y : X) : L.angle (a x) = L.angle (a y) := by
  have ha (z : X) : Continuous (a z) := h.comp (continuous_const.prodMk continuous_id)
  have hc : IsLocallyConstant (fun x => L.angle (a x)) := by
    apply loc_const_of_eventually
    intro z
    filter_upwards [uniform_secant a z h (hn z)] with w hw
    exact L.eq (ha z) (hn z) (he z) (ha w) (hn w) (he w) (d := 1)
      one_ne_zero (fun t => by simpa only [one_mul] using hw t)
  exact hc.apply_eq_of_preconnectedSpace x y

def halfVector (t : I) : ℂ := Complex.exp ((↑(Real.pi * t.val) : ℂ) * Complex.I)

lemma halfVector_start : halfVector 0 = 1 := by simp [halfVector]
lemma halfVector_end : halfVector 1 = -1 := by simp [halfVector,Complex.exp_pi_mul_I]

lemma halfVector_norm (t : I) : ‖halfVector t‖ = 1 := by
  simp [halfVector,Complex.norm_exp]

lemma halfVector_continuous : Continuous halfVector := by unfold halfVector; fun_prop

def nearEnd (x : ℂ) (r : ℝ) (t : I) := x + r * halfVector t
def farEnd (x : ℂ) (r : ℝ) (t : I) := x - r * halfVector t

lemma near_far (x : ℂ) {r : ℝ} (hr : 0 < r) (t : I) : nearEnd x r t ≠ farEnd x r t := by
  have h : (r : ℂ) * halfVector t ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')
    (Complex.exp_ne_zero _)
  intro he
  apply h
  unfold nearEnd farEnd at he
  linear_combination he / 2

lemma near_dist (x : ℂ) {r : ℝ} (hr : 0 < r) (t : I) : dist (nearEnd x r t) x = r := by
  simp [nearEnd,dist_eq_norm,halfVector_norm,abs_of_pos hr]

lemma far_dist (x : ℂ) {r : ℝ} (hr : 0 < r) (t : I) : dist (farEnd x r t) x = r := by
  simp [farEnd,halfVector_norm,abs_of_pos hr]

def secants (g : ℂ → ℂ) (x : ℂ) (r : ℝ) (t : I) := g (nearEnd x r t) - g (farEnd x r t)

lemma secants_ends (g : ℂ → ℂ) (x : ℂ) (r : ℝ) :
    secants g x r 1 = -secants g x r 0 := by
  simp [secants,nearEnd,farEnd,halfVector_start,halfVector_end,sub_eq_add_neg]

lemma secants_cont {U : Set ℂ} {g : ℂ → ℂ} (hg : ContinuousOn g U)
    {x : ℂ} {r : ℝ} (hn : ∀ t, nearEnd x r t ∈ U) (hf : ∀ t, farEnd x r t ∈ U) :
    Continuous (secants g x r) := by
  have ha : Continuous (nearEnd x r) := continuous_const.add
    (continuous_const.mul halfVector_continuous)
  have hb : Continuous (farEnd x r) := continuous_const.sub
    (continuous_const.mul halfVector_continuous)
  exact (hg.comp_continuous ha hn).sub (hg.comp_continuous hb hf)

lemma SecantLaw.parameter {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {g : ℂ → ℂ} {U : Set ℂ} (hc : ContinuousOn g U) (hi : InjOn g U)
    (x : Y → ℂ) (r : Y → ℝ) (h₁ : Continuous x) (h₂ : Continuous r)
    (hp : ∀ y, 0 < r y) (ha : ∀ y t, nearEnd (x y) (r y) t ∈ U)
    (hb : ∀ y t, farEnd (x y) (r y) t ∈ U) (y z : Y) :
    L.angle (secants g (x y) (r y)) = L.angle (secants g (x z) (r z)) := by
  have cv : Continuous (fun p : Y × I => (r p.1 : ℂ) * halfVector p.2) :=
    (Complex.continuous_ofReal.comp (h₂.comp continuous_fst)).mul (halfVector_continuous.comp continuous_snd)
  have ca : Continuous (fun p : Y × I => nearEnd (x p.1) (r p.1) p.2) :=
    (h₁.comp continuous_fst).add cv
  have cb : Continuous (fun p : Y × I => farEnd (x p.1) (r p.1) p.2) :=
    (h₁.comp continuous_fst).sub cv
  let d : Y → I → ℂ := fun p => secants g (x p) (r p)
  have hd : Continuous (Function.uncurry d) :=
    (hc.comp_continuous ca (fun p => ha p.1 p.2)).sub
      (hc.comp_continuous cb (fun p => hb p.1 p.2))
  have hn (p : Y) (t : I) : d p t ≠ 0 := sub_ne_zero.mpr
    (fun e => near_far _ (hp p) t (hi (ha p t) (hb p t) e))
  exact L.family d hd hn (fun _ => secants_ends _ _ _) y z

lemma half_ball_end {x z w : ℂ} {R r : ℝ} (hz : z ∈ ball x (R/2))
    (hr : r ∈ Ioo 0 (R/2)) (he : dist w z = r) : w ∈ ball x R :=
  mem_ball.mpr ((dist_triangle w z x).trans_lt (by
    rw [he,← add_halves R]
    exact add_lt_add hr.2 (mem_ball.mp hz)))

theorem SecantLaw.ball_constant {g : ℂ → ℂ} {x : ℂ} {R : ℝ}
    (hc : ContinuousOn g (ball x R)) (hi : InjOn g (ball x R)) (hR : 0 < R) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ z ∈ ball x (R/2), ∀ r ∈ Ioo 0 (R/2),
      L.angle (secants g z r) = c := by
  have := isPreconnected_iff_preconnectedSpace.mp (isPreconnected_ball (x := x) (r := R/2))
  have := isPreconnected_iff_preconnectedSpace.mp (isPreconnected_Ioo (a := 0) (b := R/2))
  have hx := mem_ball_self (x := x) (half_pos hR)
  obtain ⟨s,hs⟩ := nonempty_Ioo.mpr (half_pos hR)
  have hn (t : I) := half_ball_end hx hs (near_dist x hs.1 t)
  have hf (t : I) := half_ball_end hx hs (far_dist x hs.1 t)
  refine ⟨L.angle (secants g x s),L.nz (secants_cont hc hn hf)
    (fun t => sub_ne_zero.mpr (fun he => near_far x hs.1 t (hi (hn t) (hf t) he)))
    (secants_ends _ _ _),?_⟩
  intro z hz r hr
  exact L.parameter (Y := ↥(ball x (R/2)) × ↥(Ioo 0 (R/2))) hc hi
    (fun p => p.1.val) (fun p => p.2.val)
    (continuous_subtype_val.comp continuous_fst) (continuous_subtype_val.comp continuous_snd)
    (fun p => p.2.property.1)
    (fun p t => half_ball_end p.1.property p.2.property (near_dist _ p.2.property.1 t))
    (fun p t => half_ball_end p.1.property p.2.property (far_dist _ p.2.property.1 t))
    (⟨z,hz⟩,⟨r,hr⟩) (⟨x,hx⟩,⟨s,hs⟩)

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
