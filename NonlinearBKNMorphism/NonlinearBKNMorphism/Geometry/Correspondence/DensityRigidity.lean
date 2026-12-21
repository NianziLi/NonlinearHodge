import NonlinearBKNMorphism.Geometry.Correspondence.PositiveDensity

/-!
# Boundedness of the log volume along imaginary time

An imaginary return preserving the metric need not initially be known
to preserve the chosen anticanonical density. At integer times the log
volume ratios are nevertheless bounded below. Concavity then forces
the first variation to vanish at every point of the orbit.
-/

noncomputable section
open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open Filter Set
open scoped Manifold ContDiff Topology
universe u

namespace NonlinearBKNMorphism.RicciGenerator
open Graphs.Suspension.PathCover ProjectiveMonodromy

theorem discrete_lower_bound {F f : ℝ → ℝ} (hd : ∀ t, HasDerivAt F (f t) t)
    (hm : Antitone f) (C : ℝ)
    (hb : ∀ n : ℕ, C ≤ F n ∧ C ≤ F (-(n : ℝ))) : f 0 = 0 := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have bound (r : ℝ) (hr : 0 < r) : ∃ n : ℕ, 0 < (n : ℝ) ∧ F 0 - C < (n : ℝ) * r := by
    obtain ⟨n,hn⟩ := exists_nat_gt (max 0 ((F 0-C)/r))
    exact ⟨n,(le_max_left _ _).trans_lt hn,(div_lt_iff₀ hr).mp ((le_max_right _ _).trans_lt hn)⟩
  rcases lt_trichotomy (f 0) 0 with h|h|h
  · obtain ⟨n,hn,he⟩ := bound _ (neg_pos.mpr h)
    obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope F f hn hc.continuousOn (fun t _ => hd t)
    have hk := hm ht.1.le
    rw [ht',sub_zero,div_le_iff₀ hn] at hk
    nlinarith [(hb n).1]
  · exact h
  · obtain ⟨n,hn,he⟩ := bound _ h
    obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope F f (neg_lt_zero.mpr hn)
      hc.continuousOn (fun t _ => hd t)
    have hk := hm ht.2.le
    rw [ht',zero_sub,neg_neg,le_div_iff₀ hn] at hk
    nlinarith [(hb n).2]

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K) (v : L.G.Lie)
  (k : L.Y.carrier → ℝ)

attribute [local instance] structureAction realModel realTower realManifold
set_option maxHeartbeats 900000

theorem ratio_time_deriv (hk : ∀ (p : L.Y.carrier) (x : L.Y.model),
    x ∈ (chartAt L.Y.model p).target → ContDiffAt ℝ ∞ (localDensity L k p) x)
    (p : L.Y.carrier) (s : ℝ) :
    HasDerivAt (fun t : ℝ => ratio L v k (t • Complex.I) p)
      (potential L v k (flow L v (s • Complex.I) p)) s := by
  let y := flow L v (s • Complex.I) p
  let e := chartAt L.Y.model y
  have hy : y ∈ e.source := mem_chart_source _ _
  have h : DifferentiableAt ℝ (fun t : ℝ => ratio L v k (t • Complex.I) y) 0 := by
    have h₀ := (ratio_deriv L v k y (e.map_source hy) (hk y _ (e.map_source hy)) Complex.I).differentiableAt
    rwa [e.left_inv hy] at h₀
  have hd : HasDerivAt (fun t : ℝ => ratio L v k (t • Complex.I) y)
      (potential L v k y) 0 := h.hasDerivAt
  have h' := HasDerivAt.comp_sub_const (f := fun t : ℝ => ratio L v k (t • Complex.I) y)
    (f' := potential L v k y) s s (by rw [sub_self]; exact hd)
  apply (h'.add_const (ratio L v k (s • Complex.I) p)).congr_of_eventuallyEq
  filter_upwards with t
  change ratio L v k (t • Complex.I) p =
    ratio L v k ((t-s) • Complex.I) (flow L v (s • Complex.I) p) + _
  rw [← ratio_add,← add_smul,sub_add_cancel]

theorem ratio_nat (hi : ∀ y, ratio L v k Complex.I y = 0) (y : L.Y.carrier) (n : ℕ) :
    ratio L v k ((n : ℝ) • Complex.I) y = 0 ∧
      ratio L v k ((-(n : ℝ)) • Complex.I) y = 0 := by
  have h0 (x : L.Y.carrier) : ratio L v k 0 x = 0 := by
    have h := ratio_add L v k Complex.I 0 x
    rw [add_zero,hi,hi,zero_add] at h
    exact h.symm
  have hp (z : L.Y.carrier) : ratio L v k ((n : ℝ) • Complex.I) z = 0 := by
    induction n with
    | zero => rw [Nat.cast_zero,zero_smul,h0]
    | succ n ih => rw [Nat.cast_succ,add_smul,one_smul,add_comm,ratio_add,hi,ih,add_zero]
  refine ⟨hp y,?_⟩
  have h := ratio_add L v k ((n : ℝ) • Complex.I) ((-(n : ℝ)) • Complex.I) y
  rw [← add_smul,add_neg_cancel,zero_smul,h0] at h
  rw [hp,zero_add] at h
  exact h.symm

end NonlinearBKNMorphism.RicciGenerator

namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover.RicciVolume

open ProjectiveMonodromy RicciGenerator HarmonicMetric.DetMetric Coupling.Global Subfibrations
open private back_center from NonlinearBKNMorphism.Geometry.Correspondence.MomentChart

attribute [local instance] structureAction tensorAction realModel realTower realManifold
set_option maxHeartbeats 1300000

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
  (g : SuspendedMetric.Tensor L.Y) (m : SuspendedMetric.Kahler L.Y g)
  (w : L.Y.carrier → ℝ)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (b : E ≃ₗ[ℂ] L.Y.model)
  (hw : ContMDiff 𝓘(ℝ,L.Y.model) 𝓘(ℝ,ℝ) ∞ w)
  (v : L.G.Lie)

local notation "Y" => L.Y.carrier
local notation "V" => L.Y.model
local notation "J" => 𝓘(ℂ,V)
local notation "U" => potential L v (density L g w b)

variable {l : ℝ} (hl : 0 < l) (ke : PositiveDensity L g w b l)
  (ht : ∀ (t : ℝ) (y : L.Y.carrier), ratio L v (density L g w b) (t : ℂ) y = 0)

include m hw hl ke ht

theorem density_decreasing (p : Y) (s : ℝ) :
    let f := fun t : ℝ => U (flow L v (t • Complex.I) p)
    let y := flow L v (s • Complex.I) p
    DifferentiableAt ℝ f s ∧ deriv f s ≤ 0 ∧
      (deriv f s = 0 → field L v y (chartAt V y y) = 0) := by
  let f := fun t : ℝ => U (flow L v (t • Complex.I) p)
  let y := flow L v (s • Complex.I) p
  let e := chartAt V y
  let Z := field L v y (e y)
  have hy : y ∈ e.source := mem_chart_source V y
  have hx := e.map_source hy
  obtain ⟨hu,hu'⟩ := potential_chart L v (density L g w b) y hx
    (fun _ hz => density_smooth L g m w b hw y hz) ht
  have hline : HasDerivAt (fun t : ℝ => t • Complex.I) Complex.I s := by
    simpa using (hasDerivAt_id' s).smul_const Complex.I
  have hflow : HasDerivAt (fun t : ℝ => e (flow L v (t • Complex.I) p)) (Complex.I • Z) s := by
    have he := (flow_chart_deriv L v y p (s • Complex.I) hy).hasFDerivAt.restrictScalars ℝ
    have hh := he.comp_hasDerivAt_of_eq s hline rfl
    exact hh
  have hd : HasDerivAt f (fderiv ℝ (U ∘ e.symm) (e y) (Complex.I • Z)) s := by
    apply (((hu.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt s hflow).congr_of_eventuallyEq
    have hc := (flow_holomorphic L v p (s • Complex.I)).continuousAt.comp
      (f := fun t : ℝ => t • Complex.I) hline.continuousAt
    filter_upwards [hc.eventually (e.open_source.eventually_mem hy)] with t h
      using congrArg U (e.left_inv h).symm
  have he (u : V) : D V V e.symm (e y) u = u := back_center L y u
  have hm : ∀ᶠ z in 𝓝 (e y), MDifferentiableAt J J e.symm z := by
    filter_upwards [e.open_target.mem_nhds hx] with z hz
      using (mdifferentiable_chart (I := J) y).symm.mdifferentiableAt hz
  have hi : Function.Injective (D V V e.symm (e y)) := by
    intro a c h
    rwa [he,he] at h
  have hq := ke e.symm (e y) hm hi Z (Complex.I • Z)
  rw [he,he,e.left_inv hy,m.smul,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_add] at hq
  have hgerm : localDensity L (density L g w b) y =ᶠ[𝓝 (e y)] fun x =>
      Real.log (weight (fun a c => g.eval (e.symm x,
        D V V e.symm x (b a),D V V e.symm x (b c)))) + w (e.symm x) := by
    filter_upwards [e.open_target.mem_nhds hx] with z hz using density_chart L g m w b y hz
  have heq : -(4 * Real.pi)⁻¹ * deriv f s = l * (g.eval (y,Z,Z)).re := by
    rw [hd.deriv,hu',levi_congr hgerm]
    exact hq
  refine ⟨hd.differentiableAt,?_⟩
  change deriv f s ≤ 0 ∧ (deriv f s = 0 → Z = 0)
  by_cases hz : Z = 0
  · refine ⟨?_,fun _ => hz⟩
    rw [hd.deriv,hz,smul_zero,map_zero]
  have hp := mul_pos hl (m.positive y Z hz)
  have hn : deriv f s < 0 := by
    apply lt_of_not_ge
    intro h
    rw [← heq] at hp
    exact hp.not_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) h)
  exact ⟨hn.le,fun h => False.elim (hn.ne h)⟩

theorem density_fixed [CompactSpace L.Y.carrier]
    (hi : ∀ y, ratio L v (logVolume L g b) Complex.I y = 0) (y : Y) (z : ℂ) :
    flow L v z y = y := by
  have hp (p : Y) : U p = 0 := by
    let f := fun t : ℝ => U (flow L v (t • Complex.I) p)
    let F := fun t : ℝ => ratio L v (density L g w b) (t • Complex.I) p
    have hd : ∀ t, HasDerivAt F (f t) t :=
      ratio_time_deriv L v (density L g w b) (fun q _ hx => density_smooth L g m w b hw q hx) p
    have he := density_decreasing L g m w b hw v hl ke ht p
    have hm : Antitone f :=
      antitone_of_deriv_nonpos (fun t => (he t).1) (fun t => (he t).2.1)
    obtain ⟨C,hC⟩ := (isCompact_univ.image hw.continuous).bddBelow
    have hb (t : ℝ) (ht : ratio L v (logVolume L g b) (t • Complex.I) p = 0) :
        C - w p ≤ F t := by
      have h : C ≤ w (flow L v (t • Complex.I) p) := hC (mem_image_of_mem _ (mem_univ _))
      unfold F ratio density
      rw [Pi.add_apply,Pi.add_apply]
      unfold ratio at ht
      linarith
    have hf := discrete_lower_bound hd hm (C - w p) fun n =>
      ⟨hb _ (ratio_nat L v _ hi p n).1,hb _ (ratio_nat L v _ hi p n).2⟩
    simpa only [f,zero_smul,flow_zero] using hf
  have hd := density_decreasing L g m w b hw v hl ke ht y 0
  have hz := hd.2.2 (by simp only [hp,deriv_const])
  apply flow_fixed L v y y (mem_chart_source V y) _ z
  simpa only [zero_smul,flow_zero] using hz

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.RicciVolume
