import ComplexFiberBundle.Geometry.Mabuchi.ShiftLevi
import ComplexFiberBundle.Geometry.Mabuchi.StripFirstLevi
import ComplexFiberBundle.Geometry.Mabuchi.StripTwoBound
import ComplexFiberBundle.Geometry.Mabuchi.StripLowerTest
import ComplexFiberBundle.Geometry.Mabuchi.AngularMaximum
import ComplexFiberBundle.Geometry.Mabuchi.StripExponentValue
import ComplexFiberBundle.Geometry.Mabuchi.StripDomain
import ComplexFiberBundle.Geometry.Mabuchi.StripWeight
import ComplexFiberBundle.Geometry.Mabuchi.StripChartMaximum

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}


open Metric Real

variable {x d : SpaceTime n} {c : Patch n Y} {f g U : SpaceTime n → ℝ}
    {a b K p L M : ℝ} {β : Coord n → ℝ}

variable [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

/-- The first term dominates the error for a one-sided shift, and the
second term dominates the quadratic error for a symmetric pair. -/
def growthThreshold (M K : ℝ) : ℝ :=
  100*M^3*(6*K*M)^2 + 10*M*(6*K*((1+K*M)*M+M^2))^2

theorem growthThreshold_pos (hM : 0 < M) (hK : 0 < K) : 0 < growthThreshold M K := by
  unfold growthThreshold
  positivity

theorem shift_contradiction
    {A D : ℝ → Y → ℝ} {B : SpaceTime n → ℝ} {N : ℝ}
    (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (ha : Controlled Ω u v N A) (hb : Controlled Ω u v N D)
    (hx : x ∈ Ioo (0:ℝ) 1 ×ˢ c.dom)
    (hplus : x+d ∈ Ioo (0:ℝ) 1 ×ˢ c.dom)
    (hminus : x-d ∈ Ioo (0:ℝ) 1 ×ˢ c.dom)
    (hne : d ≠ 0) (hh : ‖d‖ ≤ 1)
    (hp : p=1 ∨ p=2) (ht : p=1 → d.1=0)
    (hM : 1 ≤ M) (hN : N ≤ M) (hK : 10*M^2 ≤ K)
    (hB : ContDiffAt ℝ ∞ B x) (hB' : ‖fderiv ℝ B x‖ ≤ M)
    (hbnd : ∀ (r s : ℝ) (w : Coord n),
      fderiv ℝ (fderiv ℝ B) x (r,w) (r,w) +
        fderiv ℝ (fderiv ℝ B) x (s,Complex.I • w) (s,Complex.I • w) ≤
        M*‖w‖^2 - 2*(r^2+s^2))
    (hnorm : ‖Ω c x.2‖ ≤ M)
    (hl : ∀ w, M⁻¹*‖w‖^2 ≤ Ω c x.2 w (Complex.I • w))
    (hr : ∀ w, Ω c x.2 w (Complex.I • w) ≤ M*‖w‖^2)
    (hpos : ∀ w, ‖w‖^2 ≤ M*Ω c x.2 w (Complex.I • w))
    (hA : ∀ w k, Ω c (x.2+d.2) (w+k) (Complex.I • (w+k)) +
      Ω c (x.2-d.2) (w-k) (Complex.I • (w-k)) ≤
      2*Ω c x.2 w (Complex.I • w) + M*(‖d.2‖^2*‖w‖^2+‖k‖^2))
    (hD : ∀ w, Ω c (x.2+d.2) w (Complex.I • w) ≤
      Ω c x.2 w (Complex.I • w) + M*‖d.2‖*‖w‖^2)
    (hLip : p=2 → ∀ᶠ q in 𝓝 x, localPath c (envelope Ω u v) q -
      localPath c (envelope Ω u v) x ≤ M*‖q-x‖)
    (hm : IsLocalMax (weightedSpin (1/p) (1-1/p) K p (localPath c A)
      (localPath c D) B (localPath c (envelope Ω u v)) d) (x,0))
    (hc : IsLocalMax (fun q => weightRoot K (exp (B q))
        (pairedValue (1/p) (1-1/p) (localPath c A) (localPath c D) q d)
        - localPath c (envelope Ω u v) q) x)
    {P : ℝ}
    (he : P = exp (B x + K * weightRoot K (exp (B x))
      (pairedValue (1/p) (1-1/p) (localPath c A) (localPath c D) x d)))
    (hP : growthThreshold M K * ‖d‖^p ≤ P) (hPM : P ≤ M)
    (hstation : p=1 → ∃ R : ℝ,
      IsLocalMax (fun h : Coord n => localPath c A (x+(0,h)) -
        R * Real.sqrt (stripMetric Ω c x.2 0 h)) d.2 ∧
      P = R * Real.sqrt (stripMetric Ω c x.2 0 d.2)) : False := by
  have hM₀ := zero_lt_one.trans_le hM
  have hK₀ : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hpp : 0 < p := by rcases hp with rfl|rfl <;> norm_num
  have h₁ : 0 ≤ 1/p := by positivity
  have h₂ : 0 ≤ 1-1/p := by rcases hp with rfl|rfl <;> norm_num
  have hf := (ha.subgeodesic.smooth c).contDiffAt ((isOpen_Ioo.prod c.openDom).mem_nhds hplus)
  have hg := (hb.subgeodesic.smooth c).contDiffAt ((isOpen_Ioo.prod c.openDom).mem_nhds hminus)
  have hs := strip_shift_test hpp hK₀ hf hg (ha.subgeodesic.mixed c _ hplus)
    (hb.subgeodesic.mixed c _ hminus) h₁ h₂ hB hbnd hm
  suffices h : ∃ G : SpaceTime n → ℝ, ContDiffAt ℝ ∞ G x ∧
      IsLocalMax (G - localPath c (envelope Ω u v)) x ∧ StrictMixed Ω c G x by
    obtain ⟨G,hG,hg',he'⟩ := h
    exact envelope_lower_jet hu hv c hx
      (((hG.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
        (fun _ h => h.differentiableAt (by simp)))
      ((hG.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt (by simp)) hg' he'
  apply hs
  intro r s w hw
  rw [← he]
  have h₂d : ‖d.2‖ ≤ ‖d‖ := norm_snd_le d
  rcases hp with rfl|rfl
  · obtain ⟨R,hst,hp'⟩ := hstation rfl
    have hd : d = (0,d.2) := Prod.ext (ht rfl) rfl
    have hh' : d.2 ≠ 0 := fun hz => hne (Prod.ext (ht rfl) hz)
    have ht' := (slopePair_time c ha hplus (localPath c D)).trans hN
    have hP' : (100*M^3*(6*K*M)^2)*‖d.2‖ ≤ P := by
      rw [Real.rpow_one] at hP
      exact (mul_le_mul (le_add_of_nonneg_right (by positivity :
        0 ≤ 10*M*(6*K*((1+K*M)*M+M^2))^2)) h₂d (norm_nonneg _)
        (growthThreshold_pos hM₀ hK₀).le).trans hP
    rw [hd] at ht' hf
    have hh₀ := strip_first_levi hu.base hx.2 hh' (hf.differentiableAt (by simp)) hst hp' hM hK hB' ht' hP'
      (h₂d.trans hh) hnorm hl hr hD r s w hw
    rw [hd]
    simpa only [one_div,inv_one,sub_self,mul_one,mul_zero,zero_mul,add_zero] using hh₀
  · have hP' : 10*M*(6*K*((1+K*M)*M+M^2))^2 * ‖d.2‖^2 ≤ P := by
      rw [Real.rpow_two] at hP
      exact (mul_le_mul (le_add_of_nonneg_left (by positivity :
        0 ≤ 100*M^3*(6*K*M)^2)) (pow_le_pow_left₀ (norm_nonneg _) h₂d 2)
        (sq_nonneg _) (growthThreshold_pos hM₀ hK₀).le).trans hP
    have eq : 1-(1:ℝ)/2 = 1/2 := by norm_num
    rw [eq] at hc
    have hq := strip_two_bound (A := Ω c) hM hK hf hg hB hB' hc (hLip rfl)
      (by rw [he,eq]) hPM hP' hA hpos r s w hw
    simpa only [eq,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul] using hq

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}


open Metric Real

variable {x d : SpaceTime n} {c : Patch n Y} {f g U : SpaceTime n → ℝ}
    {a b K p L M : ℝ} {β : Coord n → ℝ}


/-- The displacement may move in all spatial directions. The first-order
test uses purely spatial shifts. -/
def SlideMax (Ω : Forms n Y) (c : Patch n Y) (β : Coord n → ℝ)
    (a b K p L : ℝ) (f g U : SpaceTime n → ℝ) (x d : SpaceTime n) : Prop :=
  ∀ᶠ q : SpaceTime n × SpaceTime n in 𝓝 (x,d), (p=1 → q.2.1=0) →
    weightRoot K (stripFactor Ω c β p L q.1 q.2) (pairedValue a b f g q.1 q.2) - U q.1 ≤
      weightRoot K (stripFactor Ω c β p L x d) (pairedValue a b f g x d) - U x

theorem SlideMax.spin (hm : SlideMax Ω c β a b K p L f g U x d)
    (hΩ : Kahler Ω) (hx : x.2 ∈ c.dom) (hd : d ≠ 0)
    (hp : 0 < p) (hL : 0 < L) (hK : 0 < K) (ht : p=1 → d.1=0) :
    IsLocalMax (weightedSpin a b K p f g (fun y => stripExponent Ω c β p L y d) U d) (x,0) := by
  let A := fun q : SpaceTime n × ℂ => (q.1,shiftBy d (1+q.2))
  have ho : Continuous A := continuous_fst.prodMk (by unfold shiftBy; fun_prop)
  have hh : Tendsto A (𝓝 (x,0)) (𝓝 (x,d)) := by
    simpa [A] using (ho.tendsto (x,0))
  have hy : ∀ᶠ q : SpaceTime n × ℂ in 𝓝 (x,0), q.1.2 ∈ c.dom :=
    continuousAt_fst.snd.eventually (c.openDom.mem_nhds hx)
  have hn : ∀ᶠ q : SpaceTime n × ℂ in 𝓝 (x,0), 1+q.2 ≠ 0 :=
    (show ContinuousAt (fun q : SpaceTime n × ℂ => 1+q.2) (x,0) by fun_prop).eventually_ne (by simp)
  unfold IsLocalMax IsMaxFilter
  filter_upwards [hh.eventually hm,hy,hn] with q hq hq' ha
  have hs := hq (fun e => by simp [A,shiftBy,ht e])
  have hc := stripFactor_complex_smul_le hΩ c β hp hL hq' hd ha
  have h₀ : 0 ≤ stripFactor Ω c β p L q.1 (shiftBy d (1+q.2)) := by
    unfold stripFactor
    positivity
  have le := weightRoot_antitone hK (pairedValue a b f g q.1 (shiftBy d (1+q.2))) h₀
    (exp_pos _).le hc
  simp only [weightedSpin,add_zero,norm_one,log_one,mul_zero,shiftBy_one,
    exp_stripExponent hΩ c β p hL hx hd]
  exact le_trans (sub_le_sub_iff_right _ |>.mpr le) hs

theorem SlideMax.center (hm : SlideMax Ω c β a b K p L f g U x d)
    (hΩ : Kahler Ω) (hx : x.2 ∈ c.dom) (hd : d ≠ 0)
    (hL : 0 < L) (ht : p=1 → d.1=0) :
    IsLocalMax (fun y => weightRoot K (exp (stripExponent Ω c β p L y d))
      (pairedValue a b f g y d) - U y) x := by
  have hp : Tendsto (fun y : SpaceTime n => (y,d)) (𝓝 x) (𝓝 (x,d)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  unfold IsLocalMax IsMaxFilter
  filter_upwards [hp.eventually hm, continuousAt_snd.eventually (c.openDom.mem_nhds hx)]
    with y hy hy'
  rw [exp_stripExponent hΩ c β p hL hy' hd,exp_stripExponent hΩ c β p hL hx hd]
  exact hy ht

theorem SlideMax.spatial {h : Coord n}
    (hm : SlideMax Ω c β 1 0 K 1 L f g U x (0,h)) (hK : 0 < K) (hL : 0 < L) :
    let R := L * exp (β x.2 - x.1^2) * exp (K *
      weightRoot K (stripFactor Ω c β 1 L x (0,h)) (pairedValue 1 0 f g x (0,h)))
    IsLocalMax (fun k : Coord n => f (x+(0,k)) -
      R * Real.sqrt (stripMetric Ω c x.2 0 k)) h := by
  let G := weightRoot K (stripFactor Ω c β 1 L x (0,h)) (pairedValue 1 0 f g x (0,h))
  have ht : Tendsto (fun k : Coord n => (x,((0:ℝ),k))) (𝓝 h) (𝓝 (x,(0,h))) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  intro R
  unfold IsLocalMax IsMaxFilter
  filter_upwards [ht.eventually hm] with k hk
  have hn (v : Coord n) : 0 ≤ stripFactor Ω c β 1 L x (0,v) := by
    unfold stripFactor
    positivity
  have hle := (weightRoot_le_iff hK (hn k) (pairedValue 1 0 f g x (0,k)) G).mp
    (sub_le_sub_iff_right (U x) |>.mp (hk (fun _ => rfl)))
  have he : G + stripFactor Ω c β 1 L x (0,h) * exp (K*G) = pairedValue 1 0 f g x (0,h) :=
    weightRoot_eq hK (hn h) _
  change f (x+(0,k)) - (L*exp (β x.2 - x.1^2)*exp (K*G)) * _ ≤
    f (x+(0,h)) - (L*exp (β x.2 - x.1^2)*exp (K*G)) * _
  simp only [pairedValue,one_mul,zero_mul,add_zero,stripFactor,Real.rpow_one] at hle he
  linarith only [hle,he]

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}


open Metric Real

variable {x d : SpaceTime n} {c : Patch n Y} {f g U : SpaceTime n → ℝ}
    {a b K p L M : ℝ} {β : Coord n → ℝ}

variable [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

/-- The real shift maximum is also a maximum for complex dilations of
the displacement. The strict local test thus excludes interior maxima. -/
theorem SlideMax.excludes
    {A D : ℝ → Y → ℝ} {N : ℝ}
    (hm : SlideMax Ω c β (1/p) (1-1/p) K p L (localPath c A) (localPath c D)
      (localPath c (envelope Ω u v)) x d)
    (hL : 0 < L)
    (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (ha : Controlled Ω u v N A) (hb : Controlled Ω u v N D)
    (hx : x ∈ Ioo (0:ℝ) 1 ×ˢ c.dom)
    (hplus : x+d ∈ Ioo (0:ℝ) 1 ×ˢ c.dom)
    (hminus : x-d ∈ Ioo (0:ℝ) 1 ×ˢ c.dom)
    (hne : d ≠ 0) (hh : ‖d‖ ≤ 1)
    (hp : p=1 ∨ p=2) (ht : p=1 → d.1=0)
    (hM : 1 ≤ M) (hN : N ≤ M) (hK : 10*M^2 ≤ K)
    (hBs : let B := fun y => stripExponent Ω c β p L y d
      ContDiffAt ℝ ∞ B x ∧ ‖fderiv ℝ B x‖ ≤ M ∧
      ∀ (r s : ℝ) (w : Coord n), fderiv ℝ (fderiv ℝ B) x (r,w) (r,w) +
        fderiv ℝ (fderiv ℝ B) x (s,Complex.I • w) (s,Complex.I • w) ≤
        M*‖w‖^2 - 2*(r^2+s^2))
    (hnorm : ‖Ω c x.2‖ ≤ M)
    (hl : ∀ w, M⁻¹*‖w‖^2 ≤ Ω c x.2 w (Complex.I • w))
    (hr : ∀ w, Ω c x.2 w (Complex.I • w) ≤ M*‖w‖^2)
    (hpos : ∀ w, ‖w‖^2 ≤ M*Ω c x.2 w (Complex.I • w))
    (hA : ∀ w k, Ω c (x.2+d.2) (w+k) (Complex.I • (w+k)) +
      Ω c (x.2-d.2) (w-k) (Complex.I • (w-k)) ≤
      2*Ω c x.2 w (Complex.I • w) + M*(‖d.2‖^2*‖w‖^2+‖k‖^2))
    (hD : ∀ w, Ω c (x.2+d.2) w (Complex.I • w) ≤
      Ω c x.2 w (Complex.I • w) + M*‖d.2‖*‖w‖^2)
    (hLip : p=2 → ∀ᶠ q in 𝓝 x, localPath c (envelope Ω u v) q -
      localPath c (envelope Ω u v) x ≤ M*‖q-x‖)
    (hG : let A' := stripFactor Ω c β p L x d
      let F := pairedValue (1/p) (1-1/p) (localPath c A) (localPath c D) x d
      let P := A' * exp (K * weightRoot K A' F)
      growthThreshold M K * ‖d‖^p ≤ P ∧ P ≤ M) : False := by
  obtain ⟨hB,hB',hbnd⟩ := hBs
  have hK₀ : 0 < K := by nlinarith [sq_nonneg (M-1)]
  have hp₀ : 0 < p := by rcases hp with rfl | rfl <;> norm_num
  let F := pairedValue (1/p) (1-1/p) (localPath c A) (localPath c D) x d
  let q := weightRoot K (stripFactor Ω c β p L x d) F
  let P := stripFactor Ω c β p L x d * exp (K*q)
  refine shift_contradiction hu hv ha hb hx hplus hminus hne hh hp ht hM hN hK hB hB'
    hbnd hnorm hl hr hpos hA hD hLip (hm.spin hu.base hx.2 hne hp₀ hL hK₀ ht)
    (hm.center hu.base hx.2 hne hL ht) (P := P) ?_ hG.1 hG.2 ?_
  · rw [exp_add,exp_stripExponent hu.base c β p hL hx.2 hne]
  · intro e
    subst p
    have ed : d = (0,d.2) := Prod.ext (ht rfl) rfl
    norm_num only [div_one,sub_self] at hm
    rw [ed] at hm
    refine ⟨_,hm.spatial hK₀ hL,?_⟩
    unfold P q F
    rw [ed]
    simp only [div_one,sub_self,stripFactor,rpow_one]
    ring

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}


open Metric Real

variable [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]


omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
/-- Extract the consequences of the size of the displacement penalty.
The positive maximum is away from both time boundaries and its value
forces the coefficient needed in the local Hessian estimate. -/
theorem growth_window
    {c : Patch n Y} {z : Coord n} {r p S K M W ε C L T R : ℝ}
    {x d : SpaceTime n} {f g : ℝ → Y → ℝ}
    (hp : p=1 ∨ p=2) (hK : 0 < K) (hC : 1 ≤ C) (hL : 0 < L)
    (hF : Subgeodesic Ω u v f) (hG : Subgeodesic Ω u v g)
    (hS : ∀ t ∈ Icc (0:ℝ) 1, ∀ y, |envelope Ω u v t y| ≤ S)
    (hM : 2*S ≤ M) (hW : growthThreshold M K ≤ W)
    (hx : (x,d) ∈ stripDomain z r p)
    (hb : L * ‖d‖^p / C ≤ R)
    (hv : localPath c (envelope Ω u v) x + R*exp (K*localPath c (envelope Ω u v) x) <
      pairedValue (1/p) (1-1/p) (localPath c f) (localPath c g) x d)
    (ht : x.1+d.1=0 ∨ x.1+d.1=1 ∨ x.1-d.1=0 ∨ x.1-d.1=1 →
      pairedValue (1/p) (1-1/p) (localPath c f) (localPath c g) x d -
        localPath c (envelope Ω u v) x ≤ W*‖d‖^p)
    (hscale : ∀ d F U A : ℝ, 0 < d → F ≤ S → -S ≤ U →
        L*d^p/C ≤ A → U + A*exp (K*U) < F →
        let P := A*exp (K*weightRoot K A F)
        W*d^p < P ∧ P ≤ 2*S ∧ d < ε ∧ d ≤ 1 ∧ K*T*d^2 ≤ 1) :
    0 < ‖d‖ ∧ ‖d‖ < ε ∧ ‖d‖ ≤ 1 ∧ K*T*‖d‖^2 ≤ 1 ∧
      x.1+d.1 ∈ Ioo (0:ℝ) 1 ∧ x.1-d.1 ∈ Ioo (0:ℝ) 1 ∧ x.1 ∈ Ioo (0:ℝ) 1 ∧
      let F := pairedValue (1/p) (1-1/p) (localPath c f) (localPath c g) x d
      let P := R*exp (K*weightRoot K R F)
      growthThreshold M K * ‖d‖^p ≤ P ∧ P ≤ M := by
  let U := localPath c (envelope Ω u v)
  let F := pairedValue (1/p) (1-1/p) (localPath c f) (localPath c g) x d
  have hu : -S ≤ U x := (abs_le.mp (hS _ (stripDomain_time hx) _)).1
  have hfn : localPath c f (x+d) ≤ U (x+d) := hF.le_envelope hx.2.2.2.1 _
  have hgn : localPath c g (x-d) ≤ U (x-d) := hG.le_envelope hx.2.2.2.2.1 _
  have hR : 0 ≤ R := (show 0 ≤ L * ‖d‖^p / C by positivity).trans hb
  have hf : F ≤ S := by
    have a : localPath c f (x+d) ≤ S := hfn.trans (abs_le.mp (hS _ hx.2.2.2.1 _)).2
    have b : localPath c g (x-d) ≤ S := hgn.trans (abs_le.mp (hS _ hx.2.2.2.2.1 _)).2
    unfold F pairedValue
    rcases hp with rfl | rfl <;> norm_num <;> linarith
  have hne : 0 < ‖d‖ := by
    apply norm_pos_iff.mpr
    intro e
    have he : U x < F := lt_of_le_of_lt
      (le_add_of_nonneg_right (mul_nonneg hR (exp_pos _).le)) hv
    simp only [e,add_zero,sub_zero,F,pairedValue] at hfn hgn he
    rcases hp with rfl|rfl <;> norm_num at he <;> linarith only [hfn,hgn,he]
  obtain ⟨hw,hu',hε,hd,hT⟩ := hscale _ F _ _ hne hf hu hb hv
  have hroot : U x < weightRoot K R F := lt_of_not_ge fun h =>
    (not_le_of_gt hv) ((weightRoot_le_iff hK hR F _).mp h)
  have hbound : W*‖d‖^p < F-U x := by
    have eq := weightRoot_eq hK hR F
    linarith only [eq,hroot,hw]
  have hp₁ : x.1+d.1 ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne hx.2.2.2.1.1 fun h => hbound.not_ge (ht (.inl h.symm)),
     lt_of_le_of_ne hx.2.2.2.1.2 fun h => hbound.not_ge (ht (.inr (.inl h)))⟩
  have hp₂ : x.1-d.1 ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne hx.2.2.2.2.1.1 fun h => hbound.not_ge (ht (.inr (.inr (.inl h.symm)))),
     lt_of_le_of_ne hx.2.2.2.2.1.2 fun h => hbound.not_ge (ht (.inr (.inr (.inr h))))⟩
  exact ⟨hne,hε,hd,hT,hp₁,hp₂,⟨by linarith [hp₁.1,hp₂.1],by linarith [hp₁.2,hp₂.2]⟩,
    (mul_le_mul_of_nonneg_right hW (by positivity)).trans hw.le,hu'.trans hM⟩

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
