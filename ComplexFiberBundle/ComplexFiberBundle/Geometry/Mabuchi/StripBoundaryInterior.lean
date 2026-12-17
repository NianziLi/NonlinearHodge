import ComplexFiberBundle.Geometry.Mabuchi.StripQuadraticBarrier

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}

namespace Boundary

def NoTouch (Ω : Forms n Y) (c : Patch n Y) (F : ℝ × Coord n → ℝ) : Prop :=
  ∀ p ∈ Ioo (0:ℝ) 1 ×ˢ c.dom, ∀ G : ℝ × Coord n → ℝ,
    (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ G q) → IsLocalMax (G - F) p → ¬ StrictMixed Ω c G p

def Slope (U : ℝ × Coord n → ℝ) (f : Coord n → ℝ) (K : Set (Coord n)) (L : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ K, ∀ w ∈ K,
    |(U (t,z) - f z) - (U (t,w) - f w)| ≤ L * t * ‖z - w‖

private theorem young {L A t r : ℝ} (hA : 0 < A) :
    L*t*r ≤ A*r^2 + (L^2/A)*t^2 := by
  apply le_of_mul_le_mul_left _ hA
  have e : A * (L^2/A) = L^2 := by field_simp
  rw [mul_add,← mul_assoc A (L^2/A),e]
  nlinarith [sq_nonneg (A*r-L*t),sq_nonneg (A*r),sq_nonneg (L*t)]

/-- On a short strip compare with a quadratic function of time plus a
fixed spatial penalty. A side maximum is excluded by comparison with
the center of the ball at the same time. -/
theorem half_estimate {c : Patch n Y} {F : ℝ × Coord n → ℝ}
    (hl : LowerSemicontinuousOn F (Icc (0:ℝ) 1 ×ˢ c.dom)) (htest : NoTouch Ω c F)
    {f u : Coord n → ℝ} {y : Coord n} {r L A τ : ℝ}
    (hr : 0 < r) (hL : 0 ≤ L) (hA : 0 < A)
    (hτ : 0 < τ) (ht : τ ≤ 1) (hsmall : L*τ < A*r)
    (hi : closedBall y r ⊆ c.dom)
    (hf : ContDiffOn ℝ ∞ f c.dom) (hs : ∀ z ∈ closedBall y r, LocalRoof.Strict (Ω c) f z)
    (hy : f y = u y) (hu : ∀ z, f z ≤ u z - A * ‖z-y‖^2)
    (h₀ : ∀ z, F (0,z) = u z) (h : Slope F u (closedBall y r) L) :
    F (τ,y) + u y - 2 * F (τ/2,y) ≤ (2+8*(L^2/A)) * (τ/2)^2 := by
  let B := L^2/A
  let m := (F (τ,y) - u y)/τ - τ
  let b := -B*τ^2
  let G := barrier f m b
  let D := Icc 0 τ ×ˢ closedBall y r
  have hc : IsCompact D := isCompact_Icc.prod (isCompact_closedBall _ _)
  have i : D ⊆ Icc (0:ℝ) 1 ×ˢ c.dom := fun p hp =>
    ⟨⟨hp.1.1,hp.1.2.trans ht⟩,hi hp.2⟩
  have hcen : y ∈ closedBall y r := mem_closedBall_self hr.le
  have hG (p : ℝ × Coord n) (hz : p.2 ∈ c.dom) : ContDiffAt ℝ ∞ G p :=
    barrier_smooth m b (hf.contDiffAt (c.openDom.mem_nhds hz))
  have hcd : ContinuousOn G D := fun p hp => (hG p (hi hp.2)).continuousAt.continuousWithinAt
  have hneg : UpperSemicontinuousOn (fun x => -F x) D := by
    intro p hp a ha
    exact (hl.mono i p hp (-a) (by linarith)).mono fun z hz => by linarith
  have husc : UpperSemicontinuousOn (G-F) D := by
    change UpperSemicontinuousOn (fun z => G z - F z) D
    simpa only [sub_eq_add_neg] using hcd.upperSemicontinuousOn.add hneg
  have hh : (τ/2,y) ∈ D := ⟨⟨by linarith,by linarith⟩,hcen⟩
  have em : m * τ = F (τ,y) - u y - τ^2 := by unfold m; field_simp
  suffices hcomp : G (τ/2,y) ≤ F (τ/2,y) by
    change f y + (τ/2)^2 + (m*(τ/2) + -B*τ^2) ≤ _ at hcomp
    rw [hy] at hcomp
    change _ ≤ (2+8*B) * (τ/2)^2
    linarith
  obtain ⟨⟨t,z⟩,⟨ht',hz⟩,hm⟩ := husc.exists_isMaxOn ⟨_,hh⟩ hc
  by_contra! hn
  have hp : 0 < G (t,z) - F (t,z) := lt_of_lt_of_le (sub_pos.mpr hn) (hm hh)
  have htz : t ∈ Icc 0 τ := ht'
  have hp' : 0 < f z + t^2 + (m*t + -B*τ^2) - F (t,z) := hp
  have hbot : 0 < t := by
    rcases htz.1.eq_or_lt with h'|h'
    · subst t
      rw [h₀] at hp'
      have hB : 0 ≤ B := by unfold B; positivity
      nlinarith [hu z,mul_nonneg hA.le (sq_nonneg ‖z-y‖),mul_nonneg hB (sq_nonneg τ)]
    · exact h'
  have htop : t < τ := by
    rcases htz.2.eq_or_lt with h'|h'
    · subst t
      have hgap := (abs_le.mp (h τ ⟨hτ.le,ht⟩ z hz y hcen)).1
      have hq : L*τ*‖z-y‖ ≤ A*‖z-y‖^2 + B*τ^2 := young hA
      linarith [hu z]
    · exact h'
  have hside : z ∈ ball y r := by
    rw [mem_ball,dist_eq_norm]
    have hrz := mem_closedBall.mp hz
    rw [dist_eq_norm] at hrz
    rcases hrz.eq_or_lt with e | e
    · have ht₁ := htop.le.trans ht
      have ht₂ := (mul_le_mul_of_nonneg_left htop.le hL).trans_lt hsmall
      have ht₃ := mul_lt_mul_of_pos_right ht₂ hr
      have hgap := (abs_le.mp (h t ⟨hbot.le,ht₁⟩ z hz y hcen)).1
      have hz' := hu z
      rw [e] at hgap hz'
      have hmax : G (t,y) - F (t,y) ≤ G (t,z) - F (t,z) := hm ⟨htz,hcen⟩
      change f y + t^2 + (m*t+b) - F (t,y) ≤ f z + t^2 + (m*t+b) - F (t,z) at hmax
      linarith
    · exact e
  have hn' : D ∈ 𝓝 (t,z) :=
    mem_of_superset ((isOpen_Ioo.prod isOpen_ball).mem_nhds
      (show (t,z) ∈ Ioo (0:ℝ) τ ×ˢ ball y r from ⟨⟨hbot,htop⟩,hside⟩))
      (prod_mono Ioo_subset_Icc_self ball_subset_closedBall)
  apply htest (t,z) ⟨⟨hbot,htop.trans_le ht⟩,hi hz⟩ G
    ((eventually_mem_set.mpr hn').mono fun q hq => hG q (hi hq.2)) (hm.isLocalMax hn')
  exact barrier_strict (hf.contDiffAt (c.openDom.mem_nhds (hi hz))) (hs z hz) m b

private theorem absorb {a b s : ℝ} (hb : 0 ≤ b) (ha : 0 < a) (hs : a ≤ s) :
    b ≤ b/a^2*s^2 := by
  calc
    b = b/a^2*a^2 := by field_simp
    _ ≤ b/a^2*s^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hs 2) (by positivity)

private theorem all_spatial (hu : Endpoint Ω u) (c : Patch n Y) (x : Coord n)
    {r : ℝ} (hr : 0 < r) (hi : closedBall x (4*r) ⊆ c.dom) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ closedBall x (2*r), ∀ h : Coord n,
      z+h ∈ closedBall x (2*r) → z-h ∈ closedBall x (2*r) →
      u (c.param (z+h)) + u (c.param (z-h)) - 2*u (c.param z) ≤ C*‖h‖^2 := by
  have hs := hu.smooth.2 c
  obtain ⟨A,hA,ha⟩ := LocalRoof.second_bound hr (hs.mono (ball_subset_closedBall.trans hi))
  obtain ⟨M,hM⟩ := (isCompact_closedBall x (2*r)).exists_bound_of_continuousOn
    (hs.continuousOn.mono ((closedBall_subset_closedBall (by linarith : 2*r ≤ 4*r)).trans hi))
  have h₀ : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_closedBall_self (by positivity)))
  have h₁ (z) (hz : z ∈ closedBall x (2*r)) := abs_le.mp (show |u (c.param z)| ≤ M by
    simpa only [Real.norm_eq_abs,Function.comp_apply] using hM z hz)
  refine ⟨max A (4*M/(r/4)^2),hA.trans (le_max_left _ _),fun z hz h hp hm => ?_⟩
  rcases lt_or_ge ‖h‖ (r/4) with h'|h'
  · have hz' : z ∈ ball x (13*r/4) := mem_ball.mpr (by linarith [mem_closedBall.mp hz])
    have hh := ha z hz' h h'
    simp only [Function.comp_apply,Real.norm_eq_abs] at hh
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left A _) (sq_nonneg ‖h‖))
    linarith [(abs_le.mp hh).2]
  · have hb := absorb (show 0 ≤ 4*M by positivity) (by positivity) h'
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖h‖))
    linarith [(h₁ _ hz).1,(h₁ _ hp).2,(h₁ _ hm).2]

variable [CompactSpace Y]

private theorem all_time (hu : Endpoint Ω u) (hv : Endpoint Ω v) (c : Patch n Y)
    (x : Coord n) {r L : ℝ} (hr : 0 < r) (hi : closedBall x (4*r) ⊆ c.dom)
    (hL : 0 ≤ L)
    (h : Slope (localPath c (envelope Ω u v)) (u ∘ c.param) (closedBall x (3*r)) L)
    (hl : LowerSemicontinuousOn (localPath c (envelope Ω u v)) (Icc (0:ℝ) 1 ×ˢ c.dom))
    (htest : NoTouch Ω c (localPath c (envelope Ω u v))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ closedBall x (2*r), ∀ τ ∈ Icc (0:ℝ) 1,
      envelope Ω u v τ (c.param y) + u (c.param y) -
        2*envelope Ω u v (τ/2) (c.param y) ≤ C*(τ/2)^2 := by
  obtain ⟨A,hA,hf⟩ := penalty hu c (isCompact_closedBall _ _) hi
  obtain ⟨M,hM,hm⟩ := endpoint_bound hu hv
  have el : ∀ᶠ t : ℝ in 𝓝[>] 0, L*t < A*r := by
    have hc : ContinuousAt (fun t : ℝ => L*t) 0 := continuousAt_const.mul continuousAt_id
    exact (hc.eventually (gt_mem_nhds
      (show L*0 < A*r by rw [mul_zero]; positivity))).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,hδ,he⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and el).exists
  refine ⟨max (2+8*(L^2/A)) (3*M/(δ/2)^2),le_max_of_le_left (by positivity),fun y hy τ ht => ?_⟩
  rcases ht.1.eq_or_lt with h₀|h₀
  · subst τ
    simp [envelope_start hu hv]
    linarith
  rcases le_total τ δ with hτ|hτ
  · have hy' : closedBall y r ⊆ closedBall x (3*r) := by
      intro z hz
      exact mem_closedBall.mpr (by linarith [mem_closedBall.mp hy,mem_closedBall.mp hz,dist_triangle z y x])
    have hy'' : closedBall y r ⊆ closedBall x (4*r) :=
      hy'.trans (closedBall_subset_closedBall (by linarith))
    obtain ⟨f,hs,hs',hf₀,hf₁⟩ := hf y
    have h' : Slope (localPath c (envelope Ω u v)) (u ∘ c.param) (closedBall y r) L :=
      fun t ht z hz w hw => h t ht z (hy' hz) w (hy' hw)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    exact half_estimate hl htest hr hL hA h₀ ht.2
      ((mul_le_mul_of_nonneg_left hτ hL).trans_lt he) (hy''.trans hi) hs
      (fun z hz => hs' z (hy'' hz)) hf₀ hf₁ (fun z => envelope_start hu hv _) h'
  · have hy₁ := envelope_le_chord hu hv ht (c.param y)
    unfold chord at hy₁
    have hy₂ := (left_barrier hu hm).le_envelope
      (show τ/2 ∈ Icc (0:ℝ) 1 from ⟨by linarith,by linarith [ht.2]⟩) (c.param y)
    have hb := absorb (show 0 ≤ 3*M by positivity) (show 0 < δ/2 by positivity)
      (show δ/2 ≤ τ/2 by linarith)
    have ht' := mul_le_mul_of_nonneg_left (abs_le.mp (hm (c.param y))).1 ht.1
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    linarith [mul_le_of_le_one_left hM ht.2]

/-- All space-time differences with one endpoint on the initial face. -/
theorem initial_estimate (hu : Endpoint Ω u) (hv : Endpoint Ω v) (c : Patch n Y)
    (x : Coord n) {r L : ℝ} (hr : 0 < r) (hi : closedBall x (4*r) ⊆ c.dom)
    (hL : 0 ≤ L)
    (h : Slope (localPath c (envelope Ω u v)) (u ∘ c.param) (closedBall x (3*r)) L)
    (hl : LowerSemicontinuousOn (localPath c (envelope Ω u v)) (Icc (0:ℝ) 1 ×ˢ c.dom))
    (htest : NoTouch Ω c (localPath c (envelope Ω u v))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ closedBall x (2*r), ∀ d : Coord n,
      y+d ∈ closedBall x (2*r) → y-d ∈ closedBall x (2*r) → ∀ τ ∈ Icc (0:ℝ) 1,
      envelope Ω u v τ (c.param (y+d)) + envelope Ω u v 0 (c.param (y-d)) -
        2*envelope Ω u v (τ/2) (c.param y) ≤ C*((τ/2)^2 + ‖d‖^2) := by
  obtain ⟨A,hA,ha⟩ := all_time hu hv c x hr hi hL h hl htest
  obtain ⟨B,hB,hb⟩ := all_spatial hu c x hr hi
  refine ⟨A+B+L,by positivity,fun y hy d hp hm τ ht => ?_⟩
  have i : closedBall x (2*r) ⊆ closedBall x (3*r) := closedBall_subset_closedBall (by linarith)
  have hs := (abs_le.mp (h τ ht _ (i hp) _ (i hy))).2
  simp only [localPath,Function.comp_apply,add_sub_cancel_left] at hs
  rw [envelope_start hu hv]
  linarith [hb y hy d hp hm,ha y hy τ ht,mul_nonneg hL (sq_nonneg (τ/2-‖d‖)),
    mul_nonneg hA (sq_nonneg ‖d‖),mul_nonneg hB (sq_nonneg (τ/2))]

end Boundary

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}

open ComplexFiberBundle.Geometry.Mabuchi.MongeAmpere
open private secondChain from ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry

theorem Subgeodesic.reverse {a : ℝ → Y → ℝ} (ha : Subgeodesic Ω u v a) :
    Subgeodesic Ω v u (fun t => a (1-t)) := by
  let E := ℝ × Coord n
  let L : E →L[ℝ] E := (-ContinuousLinearMap.fst ℝ ℝ (Coord n)).prod
    (ContinuousLinearMap.snd ℝ ℝ (Coord n))
  let R (p : E) := (1-p.1,p.2)
  have hR : ContDiff ℝ ∞ R := (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have hd : fderiv ℝ R = fun _ => L := by
    funext p
    exact ((hasFDerivAt_fst.const_sub (1:ℝ)).prodMk hasFDerivAt_snd).fderiv
  have hp (c : Patch n Y) (p : E) (hz : p ∈ Ioo (0:ℝ) 1 ×ˢ c.dom) :
      ContDiffAt ℝ ∞ (localPath c a) (R p) :=
    (ha.smooth c).contDiffAt ((isOpen_Ioo.prod c.openDom).mem_nhds
      ⟨⟨sub_pos.mpr hz.1.2,sub_lt_self _ hz.1.1⟩,hz.2⟩)
  refine ⟨fun y => by simpa using ha.finish y,fun y => by simpa using ha.start y,?_,?_,?_⟩
  · intro y
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx z hz α β hα hβ h
    have i : MapsTo (fun t => 1 - t) (Icc (0:ℝ) 1) (Icc (0:ℝ) 1) := by
      intro t ht
      exact ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    have e : 1 - (α • x + β • z) = α • (1-x) + β • (1-z) := by
      simp only [smul_eq_mul]
      linarith
    dsimp only
    rw [e]
    exact (ha.convex y).2 (i hx) (i hz) hα hβ h
  · intro c p hz
    exact ((hp c p hz).comp p hR.contDiffAt).contDiffWithinAt
  · intro c p hz r s w
    have he (d : E) :
        fderiv ℝ (fderiv ℝ ((localPath c a) ∘ R)) p d d =
        fderiv ℝ (fderiv ℝ (localPath c a)) (R p) (L d) (L d) := by
      rw [secondChain _ _ p (hp c p hz) hR.contDiffAt,hd,fderiv_fun_const]
      change fderiv ℝ (localPath c a) (R p) 0 + _ = _
      rw [map_zero,zero_add]
    change 0 ≤ 2 * Ω c p.2 w (Complex.I • w) +
      fderiv ℝ (fderiv ℝ ((localPath c a) ∘ R)) p (r,w) (r,w) +
      fderiv ℝ (fderiv ℝ ((localPath c a) ∘ R)) p (s,Complex.I • w) (s,Complex.I • w)
    rw [he,he]
    exact ha.mixed c (R p)
      ⟨⟨sub_pos.mpr hz.1.2,sub_lt_self _ hz.1.1⟩,hz.2⟩ (-r) (-s) w

theorem envelope_reverse (Ω : Forms n Y) (u v : Y → ℝ) (t : ℝ) (y : Y) :
    envelope Ω v u (1-t) y = envelope Ω u v t y := by
  suffices h : values Ω v u (1-t) y = values Ω u v t y by unfold envelope; rw [h]
  ext r
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,ha.reverse,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,ha.reverse,by simp⟩

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
