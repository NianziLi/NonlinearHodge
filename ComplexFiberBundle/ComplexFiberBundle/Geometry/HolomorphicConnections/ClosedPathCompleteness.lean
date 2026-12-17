import ComplexFiberBundle.Geometry.HolomorphicConnections.CompactFiberContinuation
import ComplexFiberBundle.Geometry.ParallelTransport.HolomorphicParallelTransport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Li–Sheng, arXiv:2602.13838v3, proof of Proposition 2.24 and Lemma 3.15.
The continuation theorem uses paths admitting local extensions across the
endpoints. The completeness condition in the transport theorem uses iterated
one-sided derivatives. A change of time with stationary endpoints connects
these conventions. The primitive argument below recovers the original ODE
at both endpoints without differentiating the inverse change of time there.
-/

open Set Filter TopologicalSpace MeasureTheory
open scoped Topology ContDiff Manifold
open NzLean.HolomorphicConnections.RealBundleTransport
open NzLean.HolomorphicConnections.Definition310 (timeInterval velocity SmoothInChart)
open ComplexFiberBundle.Geometry.ParallelTransport

namespace ComplexFiberBundle.Geometry.HolomorphicConnections.Radial
noncomputable section
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u

lemma zeroTime : (0 : ℝ) ∈ timeInterval := ⟨le_rfl,zero_le_one⟩
lemma oneTime : (1 : ℝ) ∈ timeInterval := ⟨zero_le_one,le_rfl⟩

lemma timeDiff : UniqueDiffOn ℝ timeInterval := uniqueDiffOn_Icc zero_lt_one

lemma here {t : ℝ} {D : Set ℝ} (ht : t ∈ timeInterval)
    (h : D ∈ 𝓝[timeInterval] t) : t ∈ D := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhdsWithin_iff.mp h
  exact he ⟨Metric.mem_ball_self hε,ht⟩

private lemma closedWindow {t : ℝ} (ht : t ∈ timeInterval)
    {D : Set ℝ} (hD : D ∈ 𝓝[timeInterval] t) :
    ∃ a b : ℝ, a < b ∧ Icc a b ⊆ timeInterval ∧ Icc a b ⊆ D ∧
      Icc a b ∈ 𝓝[timeInterval] t := by
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhdsWithin_iff.mp hD
  have h0 : 0 ≤ t := ht.1
  have h1 : t ≤ 1 := ht.2
  refine ⟨max 0 (t - ε/2),min 1 (t + ε/2),?_,?_,?_,?_⟩
  · simp only [max_lt_iff,lt_min_iff]
    constructor <;> constructor <;> linarith
  · intro r hr
    exact ⟨(max_le_iff.mp hr.1).1,(le_min_iff.mp hr.2).1⟩
  · intro r hr
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hr.1
    obtain ⟨h₃,h₄⟩ := le_min_iff.mp hr.2
    apply h
    refine ⟨?_,h₁,h₃⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds t (half_pos hε))] with r hr hb
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hb
    exact ⟨max_le hr.1 (by linarith),le_min hr.2 (by linarith)⟩

section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma changeDerivative {p q : ℝ → E} {t : ℝ} {v : E}
    (ht : t ∈ timeInterval) (hd : HasDerivWithinAt p v timeInterval t)
    (he : q =ᶠ[𝓝[timeInterval] t] p) : HasDerivWithinAt q v timeInterval t := by
  let D := {s | q s = p s}
  have hD : D ∈ 𝓝[timeInterval] t := he
  have h : HasDerivWithinAt q v (D ∩ timeInterval) t :=
    (hd.mono inter_subset_right).congr (fun _ hs => hs.1) (here ht hD)
  exact h.mono_of_mem_nhdsWithin (inter_mem hD self_mem_nhdsWithin)

lemma velocityDerivative {p : ℝ → E} {t : ℝ} (hp : SmoothInChart p t) :
    HasDerivWithinAt p (velocity p t) timeInterval t := by
  have h : DifferentiableWithinAt ℝ p timeInterval t := hp 0
  exact h.hasDerivWithinAt

lemma velocityChange {p q : ℝ → E} {t : ℝ} {k : ℝ → ℝ}
    (ht : t ∈ timeInterval) (hk : ContDiff ℝ ∞ k)
    (hm : MapsTo k timeInterval timeInterval) (hp : SmoothInChart p (k t))
    (he : q =ᶠ[𝓝[timeInterval] t] fun s => p (k s)) :
    velocity q t = deriv k t • velocity p (k t) := by
  have hd := (hk.differentiable (by simp) t).hasDerivAt
  have h := (velocityDerivative hp).scomp t hd.hasDerivWithinAt hm
  exact (changeDerivative ht h he).derivWithin (timeDiff t ht)

private lemma regularStep {D : Set ℝ} (hu : UniqueDiffOn ℝ D)
    {p v : ℝ → E} {k : ℕ} (hd : ∀ t ∈ D, HasDerivWithinAt p (v t) D t)
    (hv : ContDiffOn ℝ k v D) : ContDiffOn ℝ (k+1 : ℕ) p D := by
  have hp : DifferentiableOn ℝ p D := fun t ht => (hd t ht).differentiableWithinAt
  have hder : ContDiffOn ℝ k (derivWithin p D) D :=
    hv.congr (fun t ht => (hd t ht).derivWithin (hu t ht))
  rw [Nat.cast_succ]
  apply (contDiffOn_succ_iff_derivWithin hu).mpr
  first
  | exact ⟨hp,by simp,hder⟩
  | exact ⟨hp,hder⟩

private lemma regularDerivative {D : Set ℝ} (hu : UniqueDiffOn ℝ D)
    {p : ℝ → E} (hp : ContDiffOn ℝ ∞ p D) :
    ContDiffOn ℝ ∞ (derivWithin p D) D := by
  apply contDiffOn_infty.mpr
  intro k
  have h : ContDiffOn ℝ (k+1 : ℕ) p D := hp.of_le (by simp)
  rw [Nat.cast_succ] at h
  have hd := (contDiffOn_succ_iff_derivWithin hu).mp h
  first | exact hd.2.2 | exact hd.2

private lemma shiftedTest {p : ℝ → E} {t : ℝ} (hp : SmoothInChart p t) :
    SmoothInChart (velocity p) t := by
  intro k
  simpa only [Function.iterate_succ_apply] using hp (k+1)

private lemma regularOn {D : Set ℝ} (hu : UniqueDiffOn ℝ D)
    (hs : D ⊆ timeInterval) {p : ℝ → E}
    (hp : ∀ t ∈ D, SmoothInChart p t) : ContDiffOn ℝ ∞ p D := by
  apply contDiffOn_infty.mpr
  intro k
  induction k generalizing p with
  | zero =>
    have h : ContinuousOn p D := fun t ht =>
      ((velocityDerivative (hp t ht)).mono hs).continuousWithinAt
    simpa only [Nat.cast_zero] using (contDiffOn_zero.mpr h)
  | succ k ih =>
    exact regularStep hu (fun t ht => (velocityDerivative (hp t ht)).mono hs)
      (ih (p := velocity p) (fun t ht => shiftedTest (hp t ht)))

private lemma testOn {D : Set ℝ} (hu : UniqueDiffOn ℝ D)
    (hs : D ⊆ timeInterval) (ho : ∀ t ∈ D, D ∈ 𝓝[timeInterval] t)
    {p : ℝ → E} (hp : ContDiffOn ℝ ∞ p D) {t : ℝ} (ht : t ∈ D) :
    SmoothInChart p t := by
  intro k
  have h : ContDiffOn ℝ ∞ ((velocity (F := E))^[k] p) D := by
    induction k with
    | zero => exact hp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine (regularDerivative hu ih).congr ?_
      intro r hr
      have hd := (ih.differentiableOn (by simp) r hr).hasDerivWithinAt
      exact (hd.mono_of_mem_nhdsWithin (ho r hr)).derivWithin (timeDiff r (hs hr))
  exact ((h.differentiableOn (by simp) t ht).hasDerivWithinAt.mono_of_mem_nhdsWithin
    (ho t ht)).differentiableWithinAt

end Calculus

private def bend (r : ℝ) := r^2 / (r^2 + (1-r)^2)
private def undo (r : ℝ) := Real.sqrt r / (Real.sqrt r + Real.sqrt (1-r))

private lemma bendDen (r : ℝ) : 0 < r^2 + (1-r)^2 := by
  nlinarith [sq_nonneg (2*r-1)]

private lemma undoDen (r : ℝ) : 0 < Real.sqrt r + Real.sqrt (1-r) := by
  rcases lt_or_ge 0 r with h | h
  · exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr h) (Real.sqrt_nonneg _)
  · exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
      (Real.sqrt_pos.mpr (by linarith))

private lemma bendSmooth : ContDiff ℝ ∞ bend := by
  unfold bend
  exact (contDiff_id.pow 2).div
    ((contDiff_id.pow 2).add ((contDiff_const.sub contDiff_id).pow 2))
    (fun r => (bendDen r).ne')

private lemma undoContinuous : Continuous undo := by
  have h : Continuous (fun r : ℝ => Real.sqrt (1-r)) :=
    Real.continuous_sqrt.comp (continuous_const.sub continuous_id)
  exact Real.continuous_sqrt.div (Real.continuous_sqrt.add h)
    (fun r => (undoDen r).ne')

private lemma bendMem (r : ℝ) : bend r ∈ timeInterval :=
  ⟨div_nonneg (sq_nonneg _) (bendDen r).le,
    (div_le_one (bendDen r)).mpr (le_add_of_nonneg_right (sq_nonneg _))⟩

private lemma undoMem (r : ℝ) : undo r ∈ timeInterval :=
  ⟨div_nonneg (Real.sqrt_nonneg _) (undoDen r).le,
    (div_le_one (undoDen r)).mpr (le_add_of_nonneg_right (Real.sqrt_nonneg _))⟩

private lemma bendTendsto (r : ℝ) :
    Tendsto bend (𝓝 r) (𝓝[timeInterval] (bend r)) :=
  tendsto_nhdsWithin_iff.mpr ⟨bendSmooth.continuous.continuousAt,
    Eventually.of_forall bendMem⟩

private lemma bendUndo {r : ℝ} (hr : r ∈ timeInterval) : bend (undo r) = r := by
  let x := Real.sqrt r
  let y := Real.sqrt (1-r)
  have hx : x^2 = r := Real.sq_sqrt hr.1
  have hy : y^2 = 1-r := Real.sq_sqrt (sub_nonneg.mpr hr.2)
  have hxy : x+y ≠ 0 := (undoDen r).ne'
  have hsub : 1 - x/(x+y) = y/(x+y) := by
    field_simp <;> ring
  unfold bend
  rw [div_eq_iff (bendDen (undo r)).ne']
  change (x/(x+y))^2 = r * ((x/(x+y))^2 + (1-x/(x+y))^2)
  rw [hsub]
  simp only [div_pow,hx,hy]
  ring

private lemma undoBend {r : ℝ} (hr : r ∈ timeInterval) : undo (bend r) = r := by
  let d := r^2 + (1-r)^2
  have hd : d ≠ 0 := (bendDen r).ne'
  have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr (bendDen r)).ne'
  have h : 1 - bend r = (1-r)^2/d := by
    change 1 - r^2/d = (1-r)^2/d
    rw [sub_eq_iff_eq_add,← add_div,add_comm ((1-r)^2) (r^2)]
    exact (div_self hd).symm
  unfold undo
  rw [h,show bend r = r^2/d from rfl,Real.sqrt_div (sq_nonneg r),
    Real.sqrt_div (sq_nonneg (1-r)),Real.sqrt_sq hr.1,
    Real.sqrt_sq (sub_nonneg.mpr hr.2)]
  rw [show r / Real.sqrt d + (1-r) / Real.sqrt d = 1 / Real.sqrt d by ring]
  field_simp

/-- A primitive in the original clock removes the singular inverse speed. -/
private lemma undoDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (w g : ℝ → E) {t a b : ℝ} (ht : t ∈ timeInterval)
    (hab : a < b) (hn : Icc a b ∈ 𝓝[timeInterval] t)
    (hg : ContinuousOn g (Icc a b))
    (hd : ∀ r ∈ timeInterval, bend r ∈ Icc a b →
      HasDerivWithinAt w (deriv bend r • g (bend r)) timeInterval r) :
    HasDerivWithinAt (fun r => w (undo r)) (g t) timeInterval t := by
  let clamp (r : ℝ) := max a (min b r)
  have hc : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hm (r : ℝ) : clamp r ∈ Icc a b :=
    ⟨le_max_left _ _,max_le hab.le (min_le_left _ _)⟩
  have he (r : ℝ) (hr : r ∈ Icc a b) : clamp r = r := by
    dsimp only [clamp]
    rw [min_eq_right hr.2,max_eq_right hr.1]
  let H := g ∘ clamp
  have hH : Continuous H := by
    apply continuous_iff_continuousAt.mpr
    intro r
    have h₁ : Tendsto clamp (𝓝 r) (𝓝[Icc a b] (clamp r)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt,Eventually.of_forall hm⟩
    have h₂ : Tendsto g (𝓝[Icc a b] (clamp r)) (𝓝 (g (clamp r))) := hg _ (hm r)
    exact h₂.comp h₁
  let G (s : ℝ) := ∫ r in t..s, H r
  have dG (s : ℝ) (hs : s ∈ Icc a b) : HasDerivAt G (g s) s := by
    have h : HasDerivAt G (H s) s :=
      intervalIntegral.integral_hasDerivAt_right (hH.intervalIntegrable _ _)
        (hH.stronglyMeasurableAtFilter _ _) hH.continuousAt
    rw [show H s = g s from congrArg g (he s hs)] at h
    exact h
  have hb : bend ⁻¹' Icc a b ∈ 𝓝[timeInterval] (undo t) := by
    apply mem_nhdsWithin_of_mem_nhds
    apply bendTendsto (undo t)
    rw [bendUndo ht]
    exact hn
  obtain ⟨l,r,_,hsub,hb',hnear⟩ := closedWindow (undoMem t) hb
  let K (s : ℝ) := w s - G (bend s)
  have constancy (p q : ℝ) (hp : p ∈ Icc l r) (hq : q ∈ Icc l r)
      (hpq : p ≤ q) : K p = K q := by
    let z (s : ℝ) := K s - K p
    have dz (s : ℝ) (hs : s ∈ Icc p q) :
        HasDerivWithinAt z ((0 : E →L[ℝ] E) (z s)) (Icc p q) s := by
      have hinc : Icc p q ⊆ Icc l r := Icc_subset_Icc hp.1 hq.2
      have h₁ := hd s (hsub (hinc hs)) (hb' (hinc hs))
      have h₂ := (dG (bend s) (hb' (hinc hs))).scomp s
        (bendSmooth.differentiable (by simp) s).hasDerivAt
      have h₃ : HasDerivWithinAt (fun _ : ℝ => K p) 0 timeInterval s :=
        hasDerivWithinAt_const _ _ _
      have h₄ := ((h₁.sub h₂.hasDerivWithinAt).sub h₃).mono (hinc.trans hsub)
      change HasDerivWithinAt (w - (G ∘ bend) - (fun _ : ℝ => K p)) 0 (Icc p q) s
      simpa only [sub_self,sub_zero] using h₄
    have hz := (Intrinsic.zeroIff (B := fun _ => 0) (w := z) hpq
      continuousOn_const dz).mp (show z p = 0 from sub_self _)
    exact (sub_eq_zero.mp hz).symm
  have hu : Tendsto undo (𝓝[timeInterval] t) (𝓝[timeInterval] (undo t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨undoContinuous.continuousWithinAt,
      Eventually.of_forall undoMem⟩
  have h₀ := here (undoMem t) hnear
  have eq : (fun s => w (undo s)) =ᶠ[𝓝[timeInterval] t]
      fun s => G s + (w (undo t) - G t) := by
    filter_upwards [self_mem_nhdsWithin,hu hnear] with s hs hs'
    have h : K (undo s) = K (undo t) := by
      rcases le_total (undo s) (undo t) with h | h
      · exact constancy _ _ hs' h₀ h
      · exact (constancy _ _ h₀ hs' h).symm
    dsimp only [K] at h
    rw [bendUndo hs,bendUndo ht] at h
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp h
  exact changeDerivative ht ((dG t (here ht hn)).add_const _).hasDerivWithinAt eq

variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S} {P : ComplexBundle n m Y f}

/-- The closed-interval tests in each real base coordinate system. -/
def BaseTests (n : ℕ) {S : Type u} [TopologicalSpace S] [ChartedSpace (Coord n) S]
    (γ : ℝ → S) : Prop :=
  ContinuousOn γ timeInterval ∧ ∀ a : S, ∀ t ∈ timeInterval,
    γ t ∈ (chartAt (Coord n) a).source →
    SmoothInChart (fun r => chartAt (Coord n) a (γ r)) t

lemma pathTests {γ : ℝ → S} (hg : SmoothBundlePath n γ) : BaseTests n γ := by
  have h := hg.smoothBase
  refine ⟨h.1,?_⟩
  intro a t ht ha
  first | exact h.2 t ht a ha | exact h.2 a t ht ha

lemma inBaseChart (P : ComplexBundle n m Y f) (i : S × Y) (x : X)
    (hx : x ∈ (P.chart i).source) : f x ∈ (chartAt (Coord n) i.1).source := by
  first | exact P.inBase i x hx | exact P.inBase i hx

lemma liftRegular (A : OneZeroConnection P) (i : S × Y) :
    ContDiffOn ℝ ∞ (A.toReal.lift i) (P.chart i).target := by
  letI : FiniteDimensional ℝ (LiftMatrix n m) := FiniteDimensional.trans ℝ ℂ _
  let L : LiftMatrix n m →ₗ[ℝ] (Coord n →L[ℝ] TotalModel n m) :=
    { toFun := realBlock
      map_add' := by
        intro a b
        apply ContinuousLinearMap.ext
        intro v
        rfl
      map_smul' := by
        intro a b
        apply ContinuousLinearMap.ext
        intro v
        rfl }
  intro x hx
  have hd := A.smooth i ((P.chart i).symm x) ((P.chart i).map_target hx)
  rw [(P.chart i).right_inv hx] at hd
  exact (L.toContinuousLinearMap.contDiff.contDiffAt.comp x hd).contDiffWithinAt

private lemma slowedPath {γ : ℝ → S} (hg : BaseTests n γ) :
    SmoothBundlePath n (fun t => γ (bend t)) := by
  refine ⟨hg.1.comp bendSmooth.continuous.continuousOn (fun r _ => bendMem r),?_⟩
  intro a t ht ha
  let u (r : ℝ) := chartAt (Coord n) a (γ r)
  have hv : Tendsto γ (𝓝[timeInterval] (bend t)) (𝓝 (γ (bend t))) :=
    hg.1 _ (bendMem t)
  have hsrc : γ ⁻¹' (chartAt (Coord n) a).source ∈ 𝓝[timeInterval] (bend t) :=
    hv ((chartAt (Coord n) a).open_source.mem_nhds ha)
  obtain ⟨l,r,hlr,hs,hm,hn⟩ := closedWindow (bendMem t) hsrc
  have hreg : ContDiffOn ℝ ∞ u (Icc l r) :=
    regularOn (uniqueDiffOn_Icc hlr) hs (fun s h => hg.2 a s (hs h) (hm h))
  have hn' : bend ⁻¹' Icc l r ∈ 𝓝 t := bendTendsto t hn
  obtain ⟨D,hD,ho,htD⟩ := mem_nhds_iff.mp hn'
  exact ⟨D,u ∘ bend,ho,htD,hreg.comp bendSmooth.contDiffOn
    (fun s h => hD h),fun _ _ => rfl⟩

private lemma restoreEquation (A : OneZeroConnection P) {γ : ℝ → S}
    (hg : BaseTests n γ) {d : ℝ → X}
    (hd : HorizontalOn A.toReal (fun t => γ (bend t)) timeInterval d) :
    HorizontalOn A.toReal γ timeInterval (fun t => d (undo t)) := by
  let c (t : ℝ) := d (undo t)
  have hc : ContinuousOn c timeInterval :=
    hd.1.comp undoContinuous.continuousOn (fun r _ => undoMem r)
  have proj (t : ℝ) (ht : t ∈ timeInterval) : f (c t) = γ t := by
    exact ((hd.2 (undo t) (undoMem t)).1).trans (congrArg γ (bendUndo ht))
  refine ⟨hc,fun t ht => ⟨proj t ht,?_⟩⟩
  intro i hi
  have hct : Tendsto c (𝓝[timeInterval] t) (𝓝 (c t)) := hc t ht
  have hn : c ⁻¹' (P.chart i).source ∈ 𝓝[timeInterval] t :=
    hct ((P.chart i).open_source.mem_nhds hi)
  obtain ⟨a,b,hab,hs,hm,hnear⟩ := closedWindow ht hn
  let u (r : ℝ) := chartAt (Coord n) i.1 (γ r)
  let g (r : ℝ) := A.toReal.lift i (P.chart i (c r)) (velocity u r)
  have hu (r : ℝ) (hr : r ∈ Icc a b) : SmoothInChart u r := by
    apply hg.2 i.1 r (hs hr)
    rw [← proj r (hs hr)]
    exact inBaseChart P i _ (hm hr)
  have hv : ContDiffOn ℝ ∞ (velocity u) (Icc a b) :=
    regularOn (uniqueDiffOn_Icc hab) hs (fun r hr => shiftedTest (hu r hr))
  have hq : ContinuousOn (fun r => P.chart i (c r)) (Icc a b) :=
    (P.chart i).continuousOn.comp (hc.mono hs) (fun r hr => hm hr)
  have hgc : ContinuousOn g (Icc a b) :=
    ((liftRegular A i).continuousOn.comp hq
      (fun r hr => (P.chart i).map_source (hm hr))).clm_apply hv.continuousOn
  refine undoDerivative (fun r => P.chart i (d r)) g ht hab hnear hgc ?_
  intro r hr hbr
  have he : c (bend r) = d r := congrArg d (undoBend hr)
  have hsrc : d r ∈ (P.chart i).source := by
    rw [← he]
    exact hm hbr
  have h := (hd.2 r hr).2 i hsrc
  have heq : velocity (fun s => chartAt (Coord n) i.1 (γ (bend s))) r =
      deriv bend r • velocity u (bend r) :=
    velocityChange hr bendSmooth (fun s _ => bendMem s) (hu _ hbr)
      (Eventually.of_forall fun _ => rfl)
  rw [heq] at h
  dsimp only [g]
  rw [he,← map_smul]
  exact h

private lemma smoothSolution (A : OneZeroConnection P) {γ : ℝ → S}
    (hg : BaseTests n γ) {c : ℝ → X} (hc : HorizontalOn A.toReal γ timeInterval c) :
    SmoothTotal P c := by
  refine ⟨hc.1,?_⟩
  intro t ht i hi
  have hct : Tendsto c (𝓝[timeInterval] t) (𝓝 (c t)) := hc.1 t ht
  have hn : c ⁻¹' (P.chart i).source ∈ 𝓝[timeInterval] t :=
    hct ((P.chart i).open_source.mem_nhds hi)
  obtain ⟨ε,hε,hsrc⟩ := Metric.mem_nhdsWithin_iff.mp hn
  let D := Metric.ball t ε ∩ timeInterval
  have hs : D ⊆ timeInterval := inter_subset_right
  have ho (r : ℝ) (hr : r ∈ D) : D ∈ 𝓝[timeInterval] r :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hr.1))
      self_mem_nhdsWithin
  have hu : UniqueDiffOn ℝ D := by
    intro r hr
    obtain ⟨a,b,hab,_,hsub,hm⟩ := closedWindow (hs hr) (ho r hr)
    exact (uniqueDiffOn_Icc hab r (here (hs hr) hm)).mono hsub
  let u (r : ℝ) := chartAt (Coord n) i.1 (γ r)
  let w (r : ℝ) := P.chart i (c r)
  let v (r : ℝ) := A.toReal.lift i (w r) (velocity u r)
  have hg' (r : ℝ) (hr : r ∈ D) : SmoothInChart u r := by
    apply hg.2 i.1 r (hs hr)
    rw [← (hc.2 r (hs hr)).1]
    exact inBaseChart P i _ (hsrc hr)
  have hvel : ContDiffOn ℝ ∞ (velocity u) D :=
    regularOn hu hs (fun r hr => shiftedTest (hg' r hr))
  have hd (r : ℝ) (hr : r ∈ D) : HasDerivWithinAt w (v r) D r :=
    ((hc.2 r (hs hr)).2 i (hsrc hr)).mono hs
  have hw : ContDiffOn ℝ ∞ w D := by
    apply contDiffOn_infty.mpr
    intro k
    induction k with
    | zero =>
      have h : ContinuousOn w D := fun r hr => (hd r hr).continuousWithinAt
      simpa only [Nat.cast_zero] using (contDiffOn_zero.mpr h)
    | succ k ih =>
      have hL : ContDiffOn ℝ k (A.toReal.lift i) (P.chart i).target :=
        (liftRegular A i).of_le (by simp)
      have hv : ContDiffOn ℝ k v D :=
        (hL.comp ih (fun r hr => (P.chart i).map_source (hsrc hr))).clm_apply
          (hvel.of_le (by simp))
      exact regularStep hu hd hv
  exact testOn hu hs ho hw (show t ∈ D from ⟨Metric.mem_ball_self hε,ht⟩)

/-- Compactness gives completeness also for the closed-interval convention
in `CompleteConnection`. -/
theorem completeOfCompact (A : OneZeroConnection P) [ConnectedSpace S]
    (hcompact : ∀ s : S, IsCompact (f ⁻¹' ({s} : Set S))) :
    CompleteConnection A := by
  intro γ hg x hx
  have ht : BaseTests n γ := by
    refine ⟨hg.1,?_⟩
    intro a t hr ha
    first | exact hg.2 t hr a ha | exact hg.2 a t hr ha
  have h0 : f x = γ (bend 0) := by simpa [bend] using hx
  obtain ⟨d,hd,_⟩ := (compactFiberContinuation P hcompact).2 A.toReal
    (fun r => γ (bend r)) (slowedPath ht) 0 zeroTime x h0
  have hh := restoreEquation A ht hd.2.2.2.2.1
  refine ⟨fun t => d (undo t),?_,smoothSolution A ht hh,
    (horizontal_iff A γ timeInterval _).mpr hh⟩
  simpa [undo] using hd.2.2.2.1

end
end ComplexFiberBundle.Geometry.HolomorphicConnections.Radial
