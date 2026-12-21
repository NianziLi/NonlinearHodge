import NonlinearBKNMorphism.Examples.Subfibrations.HiggsGradient
import NonlinearBKNMorphism.Examples.Subfibrations.HiggsCurve
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Compactness for almost harmonic functions on a compact curve

The local gradient bound provides equicontinuity in each chart. A
uniform limit obeys the circle mean value formula, so its maximum
set is open and closed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle

open Filter Set InnerProductSpace Laplacian _root_.Metric
open scoped Topology ContDiff ContinuousMap

variable {S ι : Type*} [TopologicalSpace S] [CompactSpace S]

private theorem ascoli (u : ℕ → C(S,ℝ)) (hb : ∀ n, ‖u n‖ ≤ 1)
    (h : Equicontinuous (fun n => ⇑(u n))) :
    ∃ (v : C(S,ℝ)) (s : ℕ → ℕ), StrictMono s ∧ Tendsto (u ∘ s) atTop (𝓝 v) := by
  let e : C(S,ℝ) ≃ᵢ (BoundedContinuousFunction S ℝ) := ContinuousMap.isometryEquivBoundedOfCompact S ℝ
  let U := e ∘ u
  have hs : IsCompact (closure (range U)) := by
    apply BoundedContinuousFunction.arzela_ascoli (Icc (-1) 1) isCompact_Icc
    · rintro _ x ⟨n,rfl⟩
      apply abs_le.mp
      exact (ContinuousMap.norm_coe_le_norm (u n) x).trans (hb n)
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [Metric.equicontinuousAt_iff_right.mp (h x) ε hε] with y hy
    rintro ⟨_,n,rfl⟩
    exact hy n
  obtain ⟨v,_,s,hsm,hv⟩ := hs.tendsto_subseq (x := U) (fun n => subset_closure (mem_range_self n))
  refine ⟨e.symm v,s,hsm,?_⟩
  simpa [Function.comp_def,U] using e.symm.continuous.continuousAt.tendsto.comp hv

private theorem local_bound {z : ℂ} {D : Set ℂ} (hz : z ∈ D) (hD : IsOpen D)
    {F : ℂ → ℝ} (h : ContinuousAt F z) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ w ∈ ball z r, w ∈ D ∧ |F w| ≤ M := by
  let M := |F z| + 1
  have hM : |F z| < M := lt_add_one _
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (hD.mem_nhds hz)
    (h.abs.preimage_mem_nhds (gt_mem_nhds hM)))
  exact ⟨r,M,hr,(abs_nonneg _).trans_lt hM,fun _ hw => ⟨(hs hw).1,le_of_lt (hs hw).2⟩⟩

private theorem rhs_bound (Q M : ℝ) (hQ : |Q| ≤ M) (f : C(S,ℝ)) (x : S) :
    |2 * (Q * f x)| ≤ 2 * (M * ‖f‖) := by
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  gcongr
  · exact (abs_nonneg _).trans hQ
  · exact f.norm_coe_le_norm x

/-- A bounded right hand side suffices for uniform subsequential convergence. -/
theorem compact_of_bounds
    (E : Bundle S ι) (Q : ι → ℂ → ℝ)
    (hQ : ∀ i z, z ∈ (E.e i).target → ContinuousAt (Q i) z)
    (u f : ℕ → C(S,ℝ))
    (hu : ∀ n i z, z ∈ (E.e i).target → ContDiffAt ℝ ∞ (u n ∘ (E.e i).symm) z)
    (hb : ∀ n, ‖u n‖ ≤ 1)
    (he : ∀ n i z, z ∈ (E.e i).target →
      Δ (u n ∘ (E.e i).symm) z = 2 * (Q i z * f n ((E.e i).symm z)))
    {N : ℝ} (hf : ∀ n, ‖f n‖ ≤ N) :
    ∃ (v : C(S,ℝ)) (s : ℕ → ℕ), StrictMono s ∧ Tendsto (u ∘ s) atTop (𝓝 v) := by
  apply ascoli u hb
  intro x
  obtain ⟨i,hi⟩ := E.cover x
  let e := E.e i
  have hz := e.map_source hi
  obtain ⟨r,M,hr,hM,hl⟩ := local_bound hz e.open_target (hQ i _ hz)
  let R := r/2
  have hR : 0 < R := half_pos hr
  let B := 1 + 2 * (M*N)
  have hN : 0 ≤ N := (norm_nonneg _).trans (hf 0)
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  let K := (8/R + 2*R)*B
  let F := fun n => u n ∘ e.symm
  have hG (n : ℕ) (z : ℂ) (hz : z ∈ ball (e x) R) : ‖fderiv ℝ (F n) z‖ ≤ K := by
    have sub (w : ℂ) (hw : w ∈ ball z R) : w ∈ ball (e x) r := by
      apply mem_ball.mpr
      exact (dist_triangle w z _).trans_lt ((add_lt_add (mem_ball.mp hw) (mem_ball.mp hz)).trans_eq
        (add_halves r))
    apply gradient_estimate hR (zero_le_one.trans hB)
    · exact fun w hw => hu n i w (hl w (sub w hw)).1
    intro w hw
    obtain ⟨h₁,h₂⟩ := hl w (sub w hw)
    constructor
    · exact ((u n).norm_coe_le_norm (e.symm w)).trans ((hb n).trans hB)
    · rw [show F n = u n ∘ (E.e i).symm by rfl,he n i w h₁]
      exact (rhs_bound _ _ h₂ (f n) _).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf n) hM.le)
          (by norm_num : (0:ℝ) ≤ 2)).trans (le_add_of_nonneg_left zero_le_one))
  have ht : Tendsto (fun y => K * ‖e y - e x‖) (𝓝 x) (𝓝 0) := by
    simpa using (((e.continuousAt hi).tendsto.sub_const (e x)).norm.const_mul K)
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  filter_upwards [e.open_source.mem_nhds hi,
    (e.continuousAt hi).preimage_mem_nhds (ball_mem_nhds _ hR),
    ht.eventually (gt_mem_nhds hε)] with y hy hy' htol
  intro n
  have hd (z) (h : z ∈ ball (e x) R) : DifferentiableAt ℝ (F n) z :=
    (hu n i z (hl z (ball_subset_ball (half_le_self hr.le) h)).1).differentiableAt (by simp)
  have h₀ := (convex_ball (e x) R).norm_image_sub_le_of_norm_fderiv_le hd
    (hG n) (mem_ball_self hR) hy'
  have h₁ := h₀.trans_lt htol
  rw [dist_comm,dist_eq_norm]
  simpa only [F,Function.comp_apply,e.left_inv hy,e.left_inv hi] using h₁

local notation "τ" => (2 * Real.pi)

private theorem interval_limit {u : ℕ → C(S,ℝ)} {v : C(S,ℝ)}
    (hu : Tendsto u atTop (𝓝 v)) {p : ℝ → S} (hp : Continuous p) :
    Tendsto (fun n => ∫ t in (0:ℝ)..τ, u n (p t)) atTop (𝓝 (∫ t in (0:ℝ)..τ, v (p t))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto (fun n => dist (u n) v * |τ - 0|) atTop (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.mp hu).mul_const |τ - 0|
  apply squeeze_zero (fun _ => dist_nonneg) _ ht
  intro n
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (f := fun t => u n (p t))
    (g := fun t => v (p t)) (((u n).continuous.comp hp).intervalIntegrable _ _)
    ((v.continuous.comp hp).intervalIntegrable _ _)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t _
  rw [← dist_eq_norm]
  exact ContinuousMap.dist_apply_le_dist _

private theorem limit_average {u : ℕ → C(S,ℝ)} {v : C(S,ℝ)}
    (hu : Tendsto u atTop (𝓝 v)) {p : ℝ → S} (hp : Continuous p)
    (x : S) {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (he : ∀ n, |(∫ t in (0:ℝ)..τ, u n (p t)) - τ * u n x| ≤ b n) :
    (∫ t in (0:ℝ)..τ, v (p t)) = τ * v x := by
  have hx : Tendsto (fun n => u n x) atTop (𝓝 (v x)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun _ => ContinuousMap.dist_apply_le_dist x) (tendsto_iff_dist_tendsto_zero.mp hu))
  have h := ((interval_limit hu hp).sub (hx.const_mul τ)).abs
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto h hb (Eventually.of_forall he)) (abs_nonneg _)))

omit [CompactSpace S] in
private theorem maximum_circle {v : C(S,ℝ)} {x : S} (hx : ∀ y, v y ≤ v x)
    {p : ℝ → S} (hp : Continuous p) (he : (∫ t in (0:ℝ)..τ, v (p t)) = τ * v x)
    (θ : ℝ) (hθ : θ ∈ Ioc (0:ℝ) τ) : v (p θ) = v x := by
  by_contra h
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by positivity : (0:ℝ) < τ) (v.continuous.comp hp).continuousOn
    (continuousOn_const (c := v x)) (fun t _ => hx (p t))
    ⟨θ,Ioc_subset_Icc_self hθ,lt_of_le_of_ne (hx _) h⟩
  simp only [Function.comp_apply,intervalIntegral.integral_const,sub_zero,smul_eq_mul,he,
    lt_self_iff_false] at hi

/-- Uniform convergence of the forcing term to zero implies the
mean-value property of any uniformly convergent subsequence. -/
private theorem maximum_neighborhood
    (E : Bundle S ι) (Q : ι → ℂ → ℝ)
    (hQ : ∀ i z, z ∈ (E.e i).target → ContinuousAt (Q i) z)
    (u f : ℕ → C(S,ℝ))
    (hu : ∀ n i z, z ∈ (E.e i).target → ContDiffAt ℝ ∞ (u n ∘ (E.e i).symm) z)
    (he : ∀ n i z, z ∈ (E.e i).target →
      Δ (u n ∘ (E.e i).symm) z = 2 * (Q i z * f n ((E.e i).symm z)))
    (hf : Tendsto f atTop (𝓝 0)) {v : C(S,ℝ)} (hv : Tendsto u atTop (𝓝 v))
    (x : S) (hx : ∀ y, v y ≤ v x) : ∀ᶠ y in 𝓝 x, v y = v x := by
  obtain ⟨i,hi⟩ := E.cover x
  let e := E.e i
  let z := e x
  have hz : z ∈ e.target := e.map_source hi
  obtain ⟨r,M,hr,hM,hl⟩ := local_bound hz e.open_target (hQ i _ hz)
  filter_upwards [e.open_source.mem_nhds hi,
    (e.continuousAt hi).preimage_mem_nhds (ball_mem_nhds _ hr)] with y hy hy'
  by_cases h : e y = z
  · exact congrArg v (e.injOn hy hi h)
  let R := dist (e y) z
  have hR : 0 < R := dist_pos.mpr h
  have hRr : R < r := mem_ball.mp hy'
  have subset : closedBall z R ⊆ ball z r := closedBall_subset_ball hRr
  let p := e.symm ∘ circleMap z R
  have hp : Continuous p := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (e.continuousAt_symm (hl _ (subset <| sphere_subset_closedBall
      (circleMap_mem_sphere z hR.le t))).1).comp (continuous_circleMap z R).continuousAt
  have hb : Tendsto (fun n => τ * R^2 * (2 * (M * ‖f n‖))) atTop (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using
      (((hf.norm.const_mul M).const_mul 2).const_mul (τ * R^2))
  have ha : (∫ t in (0:ℝ)..τ, v (p t)) = τ * v x := by
    apply limit_average hv hp x hb
    intro n
    have h0 := circle_error (u := u n ∘ e.symm) (x := z) hR (M := 2 * (M * ‖f n‖)) (by positivity)
      ⟨r,hRr,fun w hw => hu n i w (hl w hw).1⟩ (fun w hw => by
        obtain ⟨hw₁,hw₂⟩ := hl w (subset hw)
        rw [he n i w hw₁]
        exact rhs_bound _ _ hw₂ _ _)
    simpa only [p,Function.comp_apply,z,e.left_inv hi] using h0
  have hex : e y ∈ circleMap z R '' Ioc 0 τ := by
    rw [image_circleMap_Ioc,abs_of_pos hR]
    exact mem_sphere.mpr rfl
  obtain ⟨t,ht,heq⟩ := hex
  have hm := maximum_circle hx hp ha t ht
  rwa [show p t = y from (congrArg e.symm heq).trans (e.left_inv hy)] at hm

/-- Arzelà–Ascoli compactness and rigidity of the limiting harmonic
function on a connected compact curve. -/
theorem compact_limit [ConnectedSpace S]
    (E : Bundle S ι) (Q : ι → ℂ → ℝ)
    (hQ : ∀ i z, z ∈ (E.e i).target → ContinuousAt (Q i) z)
    (u f : ℕ → C(S,ℝ))
    (hu : ∀ n i z, z ∈ (E.e i).target → ContDiffAt ℝ ∞ (u n ∘ (E.e i).symm) z)
    (hb : ∀ n, ‖u n‖ ≤ 1)
    (he : ∀ n i z, z ∈ (E.e i).target →
      Δ (u n ∘ (E.e i).symm) z = 2 * (Q i z * f n ((E.e i).symm z)))
    (hf : Tendsto f atTop (𝓝 0)) :
    ∃ (v : C(S,ℝ)) (s : ℕ → ℕ), StrictMono s ∧ Tendsto (u ∘ s) atTop (𝓝 v) ∧
    ∀ x y, v x = v y := by
  obtain ⟨N,hN⟩ := hf.norm.bddAbove_range
  obtain ⟨v,s,hs,hv⟩ := compact_of_bounds E Q hQ u f hu hb he
    (N := N) (fun n => hN (mem_range_self n))
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty v.continuous.continuousOn
  let D := {y | v y = v x}
  have ho : IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have hmax (z : S) : v z ≤ v y := (hx (mem_univ z)).trans_eq (show v y = v x from hy).symm
    filter_upwards [maximum_neighborhood E Q hQ (u ∘ s) (f ∘ s) (fun n => hu (s n))
      (fun n => he (s n)) (hf.comp hs.tendsto_atTop) hv y hmax] with z hz
    exact hz.trans hy
  have hcl : IsClopen D := ⟨isClosed_eq v.continuous continuous_const,ho⟩
  have hD := hcl.eq_univ ⟨x,rfl⟩
  have hconstant (y : S) : v y = v x := show y ∈ D from hD.symm ▸ mem_univ y
  exact ⟨v,s,hs,hv,fun y z => (hconstant y).trans (hconstant z).symm⟩

end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle
