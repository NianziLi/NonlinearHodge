import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import NonlinearBKNMorphism.Geometry.Mabuchi.NormalizedMabuchiPullback
import NonlinearBKNMorphism.Geometry.Mabuchi.OrbitPairingRadicalAndDescent
import NonlinearBKNMorphism.Geometry.Mabuchi.MabuchiKillingAccelerationAtOrigin

/-!
Li–Sheng, arXiv:2602.13838v3, §5, proof of Proposition 5.27, near line 2212.
The quotient tangent coordinates are those of HomogeneousTangents. We use the
normalized pullback and orbit differential theorems and transport the Koszul
calculation at the identity coset to every time on a translated exponential.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Manifold Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi

open Orbit Orbit.LieChart KillingAtOrigin

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

namespace InducedOrbit

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [ConnectedSpace G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
    {P : LieChart G E} {K : Subgroup G}

/- The centred chart supplies local integral curves by Picard–Lindelöf.
We first prove uniqueness and continuation of those curves. This constructs
an exponential for the same LieChart used in the quotient calculation. -/
private abbrev leftSpeed (P : LieChart G E) (X : E) (c : ℝ → G) (s : ℝ) : Prop :=
  P.Curve (fun t => (c s)⁻¹ * c (s+t)) X

private lemma timeShift (s : ℝ) :
    Tendsto (fun t : ℝ => s+t) (𝓝 0) (𝓝 s) := by
  simpa only [add_zero] using
    (show Continuous (fun t : ℝ => s+t) from continuous_const.add continuous_id).tendsto 0

private lemma curve_local {X : E} {c d : ℝ → G} (hc : P.Curve c X)
    (he : d =ᶠ[𝓝 (0 : ℝ)] c) : P.Curve d X := by
  refine ⟨he.eq_of_nhds.trans hc.start, ?_, ?_⟩
  · unfold ContinuousAt
    rw [he.eq_of_nhds]
    exact Filter.Tendsto.congr' he.symm hc.cont
  · exact hc.speed.congr_of_eventuallyEq (he.mono fun _ h => congrArg P.e h)

private lemma speed_local {X : E} {c d : ℝ → G} {s : ℝ}
    (hc : leftSpeed P X c s) (he : d =ᶠ[𝓝 s] c) : leftSpeed P X d s := by
  apply curve_local hc
  filter_upwards [(timeShift s).eventually he] with t ht
  rw [he.eq_of_nhds, ht]

private lemma speed_shift {X : E} {c : ℝ → G} (a : G) (r s : ℝ)
    (hc : leftSpeed P X c (r+s)) :
    leftSpeed P X (fun t => a * c (r+t)) s := by
  simpa only [leftSpeed, ← add_assoc, mul_inv_rev, mul_assoc,
    inv_mul_cancel_left] using hc

private lemma inverse_velocity {X : E} {c : ℝ → G} (hc : P.Curve c X) :
    P.Curve (fun t => (c t)⁻¹) (-X) := by
  let j : E → E := fun z => P.e (P.e.symm z)⁻¹
  have hj : DifferentiableAt ℝ j (P.e (c 0)) := by
    rw [hc.start, P.centre]
    exact ((P.inversion.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).differentiableAt
  let V := fderiv ℝ j (P.e (c 0)) X
  have hv : P.Curve (fun t => (c t)⁻¹) V := by
    refine ⟨by rw [hc.start, inv_one], hc.cont.inv, ?_⟩
    refine (hj.hasFDerivAt.comp_hasDerivAt 0 hc.speed).congr_of_eventuallyEq ?_
    filter_upwards [hc.inverse_chart] with t ht
    simp only [Function.comp_apply, j, ht]
  have hz := (hv.mul hc).speed
  simp only [inv_mul_cancel] at hz
  have he : V + X = 0 := hz.unique (hasDerivAt_const (0 : ℝ) (P.e (1 : G)))
  have he' : V = -X := by
    calc
      V = (V + X) - X := by abel
      _ = -X := by rw [he, zero_sub]
  rw [← he']
  exact hv

private lemma ratio_speed {X : E} {c d : ℝ → G} {s : ℝ}
    (hc : leftSpeed P X c s) (hd : leftSpeed P X d s) :
    leftSpeed P 0 (fun t => c t * (d t)⁻¹) s := by
  unfold leftSpeed at hc hd ⊢
  have h := (hc.mul (inverse_velocity hd)).conj (d s)
  rw [add_neg_cancel, map_zero] at h
  have he : (fun t => (c s * (d s)⁻¹)⁻¹ * (c (s+t) * (d (s+t))⁻¹)) =
      (fun t => d s * ((c s)⁻¹ * c (s+t) * ((d s)⁻¹ * d (s+t))⁻¹) * (d s)⁻¹) := by
    funext t
    group
  rw [he]
  exact h

private lemma zero_derivative_ball {f : ℝ → E} {r : ℝ} (hr : 0 < r)
    (hd : ∀ x ∈ Metric.ball (0 : ℝ) r, HasDerivAt f 0 x)
    {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) r) : f t = f 0 := by
  let S := Metric.ball (0 : ℝ) r
  have hs : Convex ℝ S := convex_ball _ _
  have ho : IsOpen S := Metric.isOpen_ball
  have h0 : (0 : ℝ) ∈ S := Metric.mem_ball_self hr
  have hf : DifferentiableOn ℝ f S :=
    fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  have hz (x : ℝ) (hx : x ∈ S) : fderivWithin ℝ f S x = 0 := by
    have he : ContinuousLinearMap.toSpanSingleton ℝ (0 : E) = (0 : ℝ →L[ℝ] E) := by
      apply ContinuousLinearMap.ext
      intro v
      change v • (0 : E) = 0
      exact smul_zero v
    have h : HasFDerivAt f (0 : ℝ →L[ℝ] E) x := by
      rw [← he]
      exact (hd x hx).hasFDerivAt
    exact h.hasFDerivWithinAt.fderivWithin (ho.uniqueDiffOn x hx)
  first
  | exact hs.is_const_of_fderivWithin_eq_zero hf hz ht h0
  | exact hs.is_const_of_fderivWithin_eq_zero hf hz t ht 0 h0
  | have hb (x : ℝ) (hx : x ∈ S) : ‖fderivWithin ℝ f S x‖ ≤ (0 : ℝ) := by
      simp only [hz x hx, norm_zero, le_refl]
    have h := hs.norm_image_sub_le_of_norm_fderivWithin_le hf hb h0 ht
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    simpa only [zero_mul] using h

/-- A curve with vanishing left logarithmic derivative is locally constant.
The derivative is taken in one fixed chart throughout the small interval. -/
private lemma flat_near_one {c : ℝ → G} (hc : P.Curve c 0)
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), leftSpeed P 0 c s) :
    ∀ᶠ t in 𝓝 (0 : ℝ), c t = 1 := by
  let m : E × E → E := fun p => P.e (P.e.symm p.1 * P.e.symm p.2)
  have hm : ∀ᶠ p in 𝓝 ((0,0) : E × E), DifferentiableAt ℝ m p := by
    have h1 : ContDiffAt ℂ 1 m (0,0) := P.product.of_le (by simp)
    have h2 : ∀ᶠ p in 𝓝 ((0,0) : E × E), ContDiffAt ℂ 1 m p := by
      first
      | exact h1.eventually (by simp)
      | exact h1.eventually
      | exact h1.eventually_le le_rfl (by simp)
    filter_upwards [h2] with p hp
    exact ((hp.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).differentiableAt
  have hs : ∀ᶠ s in 𝓝 (0 : ℝ), c s ∈ P.e.source := by
    have h0 : c 0 ∈ P.e.source := by rw [hc.start]; exact P.one_mem
    exact hc.cont (P.e.open_source.mem_nhds h0)
  have ht : Tendsto (fun s => (P.e (c s), (0 : E))) (𝓝 (0 : ℝ)) (𝓝 (0,0)) := by
    have hcont : ContinuousAt (fun s => (P.e (c s), (0 : E))) 0 :=
      hc.speed.continuousAt.prodMk continuousAt_const
    simpa only [ContinuousAt, hc.start, P.centre] using hcont
  have hd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun t => P.e (c t)) 0 s := by
    filter_upwards [h, hs, ht.eventually hm] with s hv hsrc hp
    unfold leftSpeed at hv
    let l : E → E := fun z => m (P.e (c s),z)
    have hl : DifferentiableAt ℝ l (P.e ((c s)⁻¹ * c (s+0))) := by
      rw [add_zero, inv_mul_cancel, P.centre]
      have hi : ContDiffAt ℝ 1 (fun z : E => (P.e (c s),z)) 0 :=
        contDiffAt_const.prodMk contDiffAt_id
      exact hp.comp (0 : E) (hi.differentiableAt (by simp))
    have hh := hl.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hv.speed
    rw [map_zero] at hh
    have h1 : HasDerivAt (fun t : ℝ => P.e (c (s+t))) 0 0 := by
      refine hh.congr_of_eventuallyEq ?_
      filter_upwards [hv.inverse_chart] with t ht'
      simp only [Function.comp_apply, l, m, P.e.left_inv hsrc, ht', mul_inv_cancel_left]
    have h2 : HasDerivAt (fun t : ℝ => P.e (c (s+t))) 0 (-s+s) := by
      rw [neg_add_cancel]
      exact h1
    have h3 : HasDerivAt (fun t : ℝ => -s+t) 1 s := (hasDerivAt_id' s).const_add (-s)
    have he (t : ℝ) : s + (-s+t) = t := by abel
    simpa only [Function.comp_def, he, one_smul] using HasDerivAt.scomp s h2 h3
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (show {s : ℝ | HasDerivAt (fun t => P.e (c t)) 0 s} ∈ 𝓝 0 from hd)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr, hs] with t ht' hsrc
  have he : P.e (c t) = P.e (c 0) :=
    zero_derivative_ball hr (fun _ hx => hball hx) ht'
  rw [hc.start] at he
  exact (P.e.left_inv hsrc).symm.trans ((congrArg P.e.symm he).trans (P.e.left_inv P.one_mem))

private lemma ratio_local {S : Set ℝ} (ho : IsOpen S) {X : E} {c d : ℝ → G}
    (hc : ∀ s ∈ S, leftSpeed P X c s) (hd : ∀ s ∈ S, leftSpeed P X d s)
    {s : ℝ} (hs : s ∈ S) :
    ∀ᶠ t in 𝓝 s, c t * (d t)⁻¹ = c s * (d s)⁻¹ := by
  let F := fun t => c t * (d t)⁻¹
  have hF (t : ℝ) (ht : t ∈ S) : leftSpeed P 0 F t :=
    ratio_speed (hc t ht) (hd t ht)
  have hflat : ∀ᶠ t in 𝓝 (0 : ℝ), (F s)⁻¹ * F (s+t) = 1 := by
    refine flat_near_one (P := P) (c := fun t => (F s)⁻¹ * F (s+t)) (hF s hs) ?_
    filter_upwards [(timeShift s) (ho.mem_nhds hs)] with t ht
    exact speed_shift (F s)⁻¹ s t (hF (s+t) ht)
  have hsub : Tendsto (fun t : ℝ => t-s) (𝓝 s) (𝓝 0) := by
    simpa only [sub_self] using
      (show Continuous (fun t : ℝ => t-s) from continuous_id.sub continuous_const).tendsto s
  filter_upwards [hsub.eventually hflat] with t ht
  have he : s + (t-s) = t := by abel
  simpa only [he, mul_inv_cancel_left, mul_one] using congrArg (fun z => F s * z) ht

private lemma equal_solutions {S : Set ℝ} (ho : IsOpen S) (hs : IsPreconnected S)
    (h0 : (0 : ℝ) ∈ S) {X : E} {c d : ℝ → G}
    (hc : ∀ s ∈ S, leftSpeed P X c s) (hd : ∀ s ∈ S, leftSpeed P X d s)
    (he : c 0 = d 0) {t : ℝ} (ht : t ∈ S) : c t = d t := by
  let F := fun s => c s * (d s)⁻¹
  have loc (s : ℝ) (h : s ∈ S) : ∀ᶠ u in 𝓝 s, u ∈ S ∧ F u = F s :=
    (show ∀ᶠ u in 𝓝 s, u ∈ S from ho.mem_nhds h).and (ratio_local ho hc hd h)
  let U := {s | s ∈ S ∧ F s = 1}
  let V := {s | s ∈ S ∧ F s ≠ 1}
  have hu : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro s h
    filter_upwards [loc s h.1] with u h'
    exact ⟨h'.1, h'.2.trans h.2⟩
  have hv : IsOpen V := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro s h
    filter_upwards [loc s h.1] with u h'
    exact ⟨h'.1, fun hz => h.2 (h'.2.symm.trans hz)⟩
  have hcover : S ⊆ U ∪ V := by
    intro s h
    by_cases hz : F s = 1
    · exact Or.inl ⟨h,hz⟩
    · exact Or.inr ⟨h,hz⟩
  have hz : F 0 = 1 := by simp only [F, he, mul_inv_cancel]
  have ht' : F t = 1 := by
    by_contra hn
    obtain ⟨x, _, hx, hx'⟩ := hs U V hu hv hcover ⟨0,h0,h0,hz⟩ ⟨t,ht,ht,hn⟩
    exact hx'.2 hx.2
  simpa only [F, mul_assoc, inv_mul_cancel, mul_one, one_mul] using
    congrArg (fun z => z * d t) ht'

private def IntegralArc (P : LieChart G E) (X : E) (r : ℝ) (c : ℝ → G) : Prop :=
  c 0 = 1 ∧ ∀ s ∈ Ioo (-r) r, leftSpeed P X c s

/-- Two translates extend the interval by a fixed amount. Uniqueness on
its central overlap makes the two definitions agree near the join. -/
private lemma extend_arc {X : E} {r a : ℝ} {c : ℝ → G}
    (ha : 0 < a) (har : a < r) (hc : IntegralArc P X r c) :
    ∃ d, IntegralArc P X (r+a) d := by
  let f := fun t => (c (-a))⁻¹ * c (-a+t)
  let g := fun t => (c a)⁻¹ * c (a+t)
  have hf (s : ℝ) (hs : s ∈ Ioo (a-r) (r+a)) : leftSpeed P X f s :=
    speed_shift (c (-a))⁻¹ (-a) s
      (hc.2 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hg (s : ℝ) (hs : s ∈ Ioo (-(r+a)) (r-a)) : leftSpeed P X g s :=
    speed_shift (c a)⁻¹ a s
      (hc.2 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hover (s : ℝ) (hs : s ∈ Ioo (a-r) (r-a)) : f s = g s :=
    equal_solutions (P := P) (X := X) (c := f) (d := g)
      (S := Ioo (a-r) (r-a)) isOpen_Ioo isPreconnected_Ioo
      ⟨by linarith, by linarith⟩
      (fun t ht => hf t ⟨ht.1, by linarith [ht.2]⟩)
      (fun t ht => hg t ⟨by linarith [ht.1], ht.2⟩)
      (by simp only [f, g, add_zero, inv_mul_cancel]) hs
  let d := fun t => if 0 ≤ t then f t else g t
  refine ⟨d, by simp [d,f], ?_⟩
  intro s hs
  by_cases h : 0 ≤ s
  · have hl : a-r < s := by linarith
    refine speed_local (hf s ⟨hl,hs.2⟩) ?_
    filter_upwards [Ioi_mem_nhds hl] with t ht
    change a-r < t at ht
    change (if 0 ≤ t then f t else g t) = f t
    split
    · rfl
    · exact (hover t ⟨ht, by linarith⟩).symm
  · have hr : s < r-a := by linarith
    refine speed_local (hg s ⟨hs.1,hr⟩) ?_
    filter_upwards [Iio_mem_nhds hr] with t ht
    change t < r-a at ht
    change (if 0 ≤ t then f t else g t) = g t
    split
    · exact hover t ⟨by linarith,ht⟩
    · rfl

private lemma global_generator (P : LieChart G E) (X : E) :
    ∃ c : ℝ → G, c 0 = 1 ∧ ∀ s : ℝ, leftSpeed P X c s := by
  obtain ⟨c,hc,hl⟩ := P.exists_local_generator X
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    (show {s : ℝ | leftSpeed P X c s} ∈ 𝓝 0 from hl)
  let a := r / 2
  have ha : 0 < a := by dsimp only [a]; linarith
  have har : a < r := by dsimp only [a]; linarith
  have long (n : ℕ) : ∃ d, IntegralArc P X (r + (n : ℝ) * a) d := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, add_zero]
      refine ⟨c,hc.start,?_⟩
      intro s hs
      apply hr'
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact hs
    | succ n ih =>
      obtain ⟨b,hb⟩ := ih
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      have hn : 0 ≤ (n : ℝ) * a := mul_nonneg (Nat.cast_nonneg n) ha.le
      exact extend_arc ha (har.trans_le (le_add_of_nonneg_right hn)) hb
  have cover (t : ℝ) : ∃ (b : ℝ) (d : ℝ → G), t ∈ Ioo (-b) b ∧ IntegralArc P X b d := by
    obtain ⟨n,hn⟩ := exists_nat_gt (|t| / a)
    obtain ⟨d,hd⟩ := long n
    have hb : |t| < r + (n : ℝ) * a :=
      lt_of_lt_of_le ((div_lt_iff₀ ha).mp hn) (le_add_of_nonneg_left hr.le)
    exact ⟨_,d,abs_lt.mp hb,hd⟩
  obtain ⟨ρ,hρ⟩ := Classical.axiomOfChoice cover
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice hρ
  let F := fun t => f t t
  have agree (s t : ℝ) (ht : t ∈ Ioo (-(ρ s)) (ρ s)) : F t = f s t := by
    let b := min (ρ t) (ρ s)
    have hb : |t| < b := lt_min (abs_lt.mpr (hf t).1) (abs_lt.mpr ht)
    have hp : 0 < b := lt_of_le_of_lt (abs_nonneg t) hb
    have h1 : b ≤ ρ t := min_le_left _ _
    have h2 : b ≤ ρ s := min_le_right _ _
    exact equal_solutions (P := P) (X := X) (c := f t) (d := f s)
      (S := Ioo (-b) b) isOpen_Ioo isPreconnected_Ioo ⟨neg_lt_zero.mpr hp,hp⟩
      (fun u hu => (hf t).2.2 u (Ioo_subset_Ioo (neg_le_neg h1) h1 hu))
      (fun u hu => (hf s).2.2 u (Ioo_subset_Ioo (neg_le_neg h2) h2 hu))
      ((hf t).2.1.trans (hf s).2.1.symm) (abs_lt.mp hb)
  refine ⟨F,(hf 0).2.1,?_⟩
  intro s
  refine speed_local ((hf s).2.2 s (hf s).1) ?_
  filter_upwards [isOpen_Ioo.mem_nhds (hf s).1] with t ht
  exact agree s t ht

/-- The group exponential exists for every finite dimensional LieChart.
Translation gives the addition law and rescaling gives exp(tX) = c_X(t). -/
theorem exponential_nonempty (P : LieChart G E) : Nonempty P.Exponential := by
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice (global_generator P)
  have uniq (X : E) (d : ℝ → G) (h0 : d 0 = 1)
      (hd : ∀ s : ℝ, leftSpeed P X d s) (t : ℝ) : d t = f X t :=
    equal_solutions (P := P) (X := X) (c := d) (d := f X)
      (S := univ) isOpen_univ isPreconnected_univ (mem_univ 0)
      (fun s _ => hd s) (fun s _ => (hf X).2 s)
      (h0.trans (hf X).1.symm) (mem_univ t)
  have hbase (X : E) : P.Curve (f X) X := by
    simpa only [leftSpeed, (hf X).1, inv_one, one_mul, zero_add] using (hf X).2 0
  have hmul (X : E) (s t : ℝ) : f X (s+t) = f X s * f X t := by
    have he := uniq X (fun u => (f X s)⁻¹ * f X (s+u)) (by simp)
      (fun u => speed_shift (f X s)⁻¹ s u ((hf X).2 (s+u))) t
    simpa only [mul_inv_cancel_left] using congrArg (fun z => f X s * z) he
  have hscale (X : E) (r : ℝ) : f (r • X) 1 = f X r := by
    have hd (s : ℝ) : leftSpeed P (r • X) (fun t => f X (t*r)) s := by
      simpa only [leftSpeed, add_mul, hmul, inv_mul_cancel_left] using (hbase X).scale r
    simpa only [one_mul] using
      (uniq (r • X) (fun t => f X (t*r)) (by rw [zero_mul, (hf X).1]) hd 1).symm
  refine ⟨⟨fun X => f X 1, ?_, ?_⟩⟩
  · intro X s t
    simp only [hscale, hmul]
  · intro X
    simpa only [hscale] using hbase X

/-- The projection of the left translate of a one-parameter subgroup. -/
def cartanPath (H : Subgroup G) (L : P.Exponential) (g : G) (X : E)
    (t : ℝ) : G ⧸ H :=
  project H (g * L.exp (t • X))

lemma path_velocity (R : P.RealForm K) (L : P.Exponential) (g : G)
    (X : E) (s : ℝ) :
    QuotientVelocity R (fun t => cartanPath K L g X (s + t))
      (dProject R (g * L.exp (s • X)) X) := by
  let a := g * L.exp (s • X)
  refine ⟨a, fun t => a * L.exp (t • X), X, ?_, ?_, rfl⟩
  · simpa only [inv_mul_cancel_left] using L.tangent X
  · refine Eventually.of_forall ?_
    intro t
    simp only [cartanPath, a, L.add_time, mul_assoc]

lemma path_initial (R : P.RealForm K) (L : P.Exponential) (g : G) (X : E) :
    cartanPath K L g X 0 = project K g ∧
    QuotientVelocity R (cartanPath K L g X) (dProject R g X) := by
  have hz : L.exp ((0 : ℝ) • X) = 1 := (L.tangent X).start
  constructor
  · rw [cartanPath, hz, mul_one]
  · simpa only [zero_add, hz, mul_one] using path_velocity R L g X 0

/-- The imaginary summand maps bijectively onto the tangent in any left frame. -/
lemma axis_bijective (R : P.RealForm K) (g : G) :
    Function.Bijective (fun ξ : P.lie K => dProject R g (P.axisMap K ξ)) := by
  constructor
  · intro ξ ζ he
    have h : dProject R g (P.axisMap K (ξ - ζ)) = 0 := by
      rw [map_sub, map_sub]
      exact sub_eq_zero.mpr he
    have hm := (dProject_zero R g _).mp h
    have hz := (imaginary_zero R _).mpr hm
    exact sub_eq_zero.mp ((imaginary_axis R (ξ - ζ)).symm.trans hz)
  · intro v
    obtain ⟨X, hX⟩ := dProject_surjective R g v
    exact ⟨imaginary R X, (dProject_axis R g X).trans hX⟩

/-- Conjugation by a member of a one-parameter subgroup fixes its generator. -/
private lemma exp_fixed (L : P.Exponential) (X : E) (s : ℝ) :
    P.ad (L.exp (s • X))⁻¹ X = X := by
  have he (t : ℝ) :
      (L.exp (s • X))⁻¹ * L.exp (t • X) * L.exp (s • X) = L.exp (t • X) := by
    rw [mul_assoc, ← L.add_time X t s, add_comm t s, L.add_time X s t,
      inv_mul_cancel_left]
  have hc : P.Curve (fun t : ℝ => L.exp (t • X)) (P.ad (L.exp (s • X))⁻¹ X) := by
    simpa only [inv_inv, he] using (L.tangent X).conj (L.exp (s • X))⁻¹
  obtain ⟨_, _, d₁⟩ := hc
  obtain ⟨_, _, d₂⟩ := L.tangent X
  exact d₁.unique d₂

variable (R : P.RealForm K)

/-- The pushforward of a fundamental field by left multiplication by a. -/
def movingField (a : G) (X : E) (q : G ⧸ K) : P.lie K :=
  dLeft R a (left a⁻¹ q) (fundamental R X (left a⁻¹ q))

lemma movingField_left (a : G) (X : E) (q : G ⧸ K) :
    movingField R a X (left a q) = dLeft R a q (fundamental R X q) := by
  rw [movingField, left_inverse]

lemma movingField_project (a : G) (X : E) :
    movingField R a X (project K a) = dProject R a X := by
  simpa only [left_project, mul_one, fundamental_one, dLeft_project] using
    movingField_left R a X (project K 1)

variable (m : G ⧸ K → P.lie K →ₗ[ℝ] P.lie K →ₗ[ℝ] ℝ)

/-- The one-parameter group acting in the translated frame. -/
def frameFlow (L : P.Exponential) (a : G) (X : E) (t : ℝ) : G :=
  a * L.exp (t • X) * a⁻¹

lemma moving_velocity (L : P.Exponential) (a : G) (X : E)
    (q : G ⧸ K) (s : ℝ) :
    QuotientVelocity R (fun t => left (frameFlow L a X (s+t)) q)
      (movingField R a X (left (frameFlow L a X s) q)) := by
  have base (p : G ⧸ K) :
      QuotientVelocity R (fun t => left (frameFlow L a X t) p)
        (movingField R a X p) := by
    have aux (b : G) : QuotientVelocity R
        (fun t => left (frameFlow L a X t) (left a (project K b)))
        (movingField R a X (left a (project K b))) := by
      rw [movingField_left, fundamental_project, dLeft_project]
      refine ⟨a*b, fun t => a * L.exp (t • X) * b, P.ad b⁻¹ X, ?_, ?_, rfl⟩
      · simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] using
          (L.tangent X).conj b⁻¹
      · refine Eventually.of_forall ?_
        intro t
        simp only [frameFlow, left_project, mul_assoc, inv_mul_cancel_left]
    have he : left a (project K (a⁻¹ * rep p)) = p := by
      rw [left_project, mul_inv_cancel_left, project_rep]
    simpa only [he] using aux (a⁻¹ * rep p)
  have he (t : ℝ) : left (frameFlow L a X (s+t)) q =
      left (frameFlow L a X t) (left (frameFlow L a X s) q) := by
    obtain ⟨b,rfl⟩ : ∃ b : G, project K b = q := ⟨rep q,project_rep q⟩
    rw [add_comm s t]
    simp only [frameFlow, left_project, L.add_time, mul_assoc, inv_mul_cancel_left]
  simp only [he]
  exact base _

/-- Pull the test field back by the inverse flow before differentiating.
This fixes the sign of the Lie bracket for the left action. -/
def FrameBracket (a : G) (X Z : E) : Prop :=
  ∀ L : P.Exponential,
    (∀ (U : E) (q : G ⧸ K) (s : ℝ),
      QuotientVelocity R (fun t => left (frameFlow L a U (s+t)) q)
        (movingField R a U (left (frameFlow L a U s) q))) ∧
    HasDerivAt (fun t : ℝ =>
      let q := project K (a * L.exp (t • X))
      dLeft R (frameFlow L a X t)⁻¹ q (movingField R a Z q))
      (dLeft R a (project K 1) (bracketAtOrigin R X Z)) 0

lemma frame_bracket (a : G) (X Z : E) : FrameBracket R a X Z := by
  intro L
  refine ⟨moving_velocity R L a, ?_⟩
  have hc := L.tangent X
  have hd : HasFDerivAt (chartAdInv P Z)
      ((fderiv ℂ (chartAdInv P Z) 0).restrictScalars ℝ)
      (P.e (L.exp ((0 : ℝ) • X))) := by
    rw [hc.start, P.centre]
    exact ((chartAdInv_smooth P Z).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
  have h : HasDerivAt (fun t : ℝ => P.ad (L.exp (t • X))⁻¹ Z)
      (fderiv ℂ (chartAdInv P Z) 0 X) 0 := by
    refine (hd.comp_hasDerivAt 0 hc.speed).congr_of_eventuallyEq ?_
    filter_upwards [hc.inverse_chart] with t ht
    simp only [Function.comp_apply, chartAdInv, ht]
  let D := (dProject R a).toContinuousLinearMap
  rw [bracketAtOrigin, dLeft_project, mul_one]
  refine (D.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h).congr_of_eventuallyEq ?_
  refine Eventually.of_forall ?_
  intro t
  let b := L.exp (t • X)
  change dLeft R (a * b * a⁻¹)⁻¹ (project K (a*b))
      (movingField R a Z (project K (a*b))) = dProject R a (P.ad b⁻¹ Z)
  have hm : movingField R a Z (project K (a*b)) =
      dProject R (a*b) (P.ad b⁻¹ Z) := by
    rw [← left_project, movingField_left, fundamental_project, dLeft_project]
  rw [hm, dLeft_project, show (a * b * a⁻¹)⁻¹ * (a*b) = a by group]

/-- The scalar Levi-Civita acceleration equation in the frame translated by a.
At time s the field U generated by X extends the velocity V s. For a test
field W generated by Z, metric compatibility and the Koszul formula give

  m(∇ₜ V,W) = (d/dt)m(V,W) - W(m(U,U))/2 - m(U,[U,W]).

The first derivative below evaluates W(m(U,U)) on the translated chart
line. The bracket in this frame is the pushforward of the bracket at the
identity coset. The second derivative tests the actual velocity along p.
All test directions occur because dProject is surjective. -/
def FrameAcceleration (p : ℝ → G ⧸ K) (V : ℝ → P.lie K) (s : ℝ)
    (a : G) (X : E) (b : P.lie K) : Prop :=
  p s = project K a ∧ V s = dProject R a X ∧
  ∀ Z : E, ∃ r : ℝ,
    FrameBracket R a X Z ∧
    HasDerivAt (fun u : ℝ =>
      let q := left a (project K (P.e.symm (u • Z)))
      m q (movingField R a X q) (movingField R a X q)) r 0 ∧
    HasDerivAt (fun u : ℝ =>
      m (p (s + u)) (V (s + u)) (movingField R a Z (p (s + u))))
      (m (p s) b (movingField R a Z (p s)) +
        (r / 2 + m (p s) (V s)
          (dLeft R a (project K 1) (bracketAtOrigin R X Z)))) 0

/-- An affinely parametrized geodesic has a velocity at every time and its
Levi-Civita acceleration is uniquely represented by the zero vector. -/
def IsAffineGeodesic (p : ℝ → G ⧸ K) : Prop :=
  ∃ V : ℝ → P.lie K,
    (∀ s : ℝ, QuotientVelocity R (fun u => p (s + u)) (V s)) ∧
    ∀ s : ℝ, ∃ (a : G) (X : E), ∀ b : P.lie K,
      FrameAcceleration R m p V s a X b ↔ b = 0

private lemma zero_frame
    (hp : ∀ (q : G ⧸ K) (v : P.lie K), v ≠ 0 → 0 < m q v v)
    {p : ℝ → G ⧸ K} {V : ℝ → P.lie K} {s : ℝ} {a : G} {X : E}
    (h0 : FrameAcceleration R m p V s a X 0) :
    ∀ b : P.lie K, FrameAcceleration R m p V s a X b ↔ b = 0 := by
  intro b
  constructor
  · intro hb
    obtain ⟨Z, hZ⟩ := dProject_surjective R a b
    have hf : movingField R a Z (p s) = b := by
      rw [h0.1, movingField_project, hZ]
    obtain ⟨r, _, hr, hbr⟩ := hb.2.2 Z
    obtain ⟨t, _, ht, hzt⟩ := h0.2.2 Z
    rw [hr.unique ht] at hbr
    have he := add_right_cancel (hbr.unique hzt)
    rw [hf] at he
    by_contra hn
    apply ne_of_gt (hp (p s) b hn)
    simpa using he
  · intro he
    rw [he]
    exact h0

private lemma moving_pairing (hi : IsInvariant R m) (a : G) (X Z : E)
    (q : G ⧸ K) :
    m (left a q) (movingField R a X (left a q))
      (movingField R a Z (left a q)) = pairing R m X Z q := by
  simp only [movingField_left]
  exact hi a q _ _

private lemma path_pairing (hi : IsInvariant R m) (L : P.Exponential)
    (a : G) (X Z : E) (t : ℝ) :
    m (project K (a * L.exp (t • X))) (dProject R (a * L.exp (t • X)) X)
      (movingField R a Z (project K (a * L.exp (t • X)))) =
      pairing R m X Z (project K (L.exp (t • X))) := by
  have hx : movingField R a X (project K (a * L.exp (t • X))) =
      dProject R (a * L.exp (t • X)) X := by
    rw [← left_project, movingField_left, fundamental_project,
      exp_fixed L X t, dLeft_project]
  rw [← hx, ← left_project]
  exact moving_pairing R m hi a X Z (project K (L.exp (t • X)))

private lemma rate_from_acceleration (X : E)
    (ha : lowerAtOrigin R m 0 = koszulAcceleration R m X) (Z : E) :
    pairingRate R m X Z X = pairingRate R m X X Z / 2 +
      m (project K 1) (fundamental R X (project K 1)) (bracketAtOrigin R X Z) := by
  have hk : koszulAcceleration R m X Z = 0 := by
    rw [← ha]
    simp [lowerAtOrigin]
  unfold koszulAcceleration at hk
  exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp hk)

/-- Recenter at g exp(sX) for each s. In that frame both derivatives in
the acceleration equation are derivatives of the pairing at the origin. -/
lemma path_geodesic (hi : IsInvariant R m)
    (hp : ∀ (q : G ⧸ K) (v : P.lie K), v ≠ 0 → 0 < m q v v)
    (L : P.Exponential) (g : G) (X : E)
    (ha : lowerAtOrigin R m 0 = koszulAcceleration R m X) :
    IsAffineGeodesic R m (cartanPath K L g X) := by
  refine ⟨fun s => dProject R (g * L.exp (s • X)) X,
    path_velocity R L g X, ?_⟩
  intro s
  let a := g * L.exp (s • X)
  refine ⟨a, X, zero_frame R m hp ?_⟩
  refine ⟨rfl, rfl, ?_⟩
  intro Z
  refine ⟨pairingRate R m X X Z, frame_bracket R a X Z, ?_, ?_⟩
  · have hd : HasDerivAt (fun u : ℝ =>
        pairing R m X X (project K (P.e.symm (u • Z))))
        (pairingRate R m X X Z) 0 :=
      (P.line Z).chain (fun b => pairing R m X X (project K b))
        (pairing_diff R m hi X X)
    refine hd.congr_of_eventuallyEq ?_
    exact Eventually.of_forall (fun u : ℝ =>
      moving_pairing R m hi a X X (project K (P.e.symm (u • Z))))
  · have hb : m (project K a) (dProject R a X)
        (dLeft R a (project K 1) (bracketAtOrigin R X Z)) =
        m (project K 1) (fundamental R X (project K 1)) (bracketAtOrigin R X Z) := by
      simpa only [left_project, mul_one, fundamental_one, dLeft_project] using
        hi a (project K 1) (fundamental R X (project K 1)) (bracketAtOrigin R X Z)
    have hd : HasDerivAt (fun u : ℝ =>
        pairing R m X Z (project K (L.exp (u • X)))) (pairingRate R m X Z X) 0 :=
      (L.tangent X).chain (fun b => pairing R m X Z (project K b))
        (pairing_diff R m hi X Z)
    rw [rate_from_acceleration R m X ha Z, ← hb] at hd
    have hz (q : G ⧸ K) (v : P.lie K) : m q 0 v = 0 := by simp
    rw [hz, zero_add]
    refine hd.congr_of_eventuallyEq ?_
    refine Eventually.of_forall ?_
    intro u
    dsimp only [cartanPath]
    rw [L.add_time X s u, ← mul_assoc g]
    exact path_pairing R m hi L a X Z u

/- Integration of a family of smooth spatial functions over a compact
parameter interval. A continuous parameter in a jointly smooth local
expression suffices, including for the left logarithmic velocities below. -/
section Integration

private abbrev timeMeasure : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

private lemma time_ae : ∀ᵐ t ∂timeMeasure, t ∈ Icc (0 : ℝ) 1 := by
  have h : ∀ᵐ t ∂timeMeasure, t ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  exact h.mono fun _ ht => Ioc_subset_Icc_self ht

private lemma time_integrable {B : Type*} [NormedAddCommGroup B] {f : ℝ → B}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) : Integrable f timeMeasure := by
  have h : IntegrableOn f (Icc (0 : ℝ) 1) volume := hf.integrableOn_Icc
  exact h.mono_set Ioc_subset_Icc_self

private lemma continuousAt_local {S : Type*} {T : Type*}
    [TopologicalSpace S] [TopologicalSpace T] {f g : S → T} {x : S}
    (he : f =ᶠ[𝓝 x] g) (hg : ContinuousAt g x) : ContinuousAt f x := by
  unfold ContinuousAt
  rw [he.eq_of_nhds]
  exact Filter.Tendsto.congr' he.symm hg

private lemma continuous_time_integral (D : Type*) [NormedAddCommGroup D]
    {T : Type*} [TopologicalSpace T] [ChartedSpace D T] [CompactSpace T]
    (u : ℝ → T → ℝ)
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y : T,
      ContinuousAt (fun p : ℝ × T => u p.1 p.2) (s,y)) :
    Continuous (fun y => ∫ t, u t y ∂timeMeasure) := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set T)) :=
    isCompact_Icc.prod isCompact_univ
  have hc : ContinuousOn (fun p : ℝ × T => u p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set T)) :=
    fun p hp => (hu p.1 hp.1 p.2).continuousWithinAt
  obtain ⟨C,hC⟩ := hcomp.exists_bound_of_continuousOn hc
  have hi (y : T) : Integrable (fun t => u t y) timeMeasure := by
    apply time_integrable
    intro t ht
    have h : ContinuousAt (fun s : ℝ => (s,y)) t :=
      continuousAt_id.prodMk continuousAt_const
    have h' : ContinuousAt (fun s => u s y) t :=
      Filter.Tendsto.comp (hu t ht y) h
    exact h'.continuousWithinAt
  have hI : Integrable (fun _ : ℝ => C) timeMeasure := time_integrable continuousOn_const
  apply continuous_iff_continuousAt.mpr
  intro y
  let c := chartAt D y
  have hy : y ∈ c.source := mem_chart_source D y
  have hchart : ContinuousAt (fun x : D => ∫ t, u t (c.symm x) ∂timeMeasure) (c y) := by
    have hm : ∀ᶠ x in 𝓝 (c y), AEStronglyMeasurable
        (fun t => u t (c.symm x)) timeMeasure :=
      Eventually.of_forall fun x => (hi (c.symm x)).aestronglyMeasurable
    have hb : ∀ᶠ x in 𝓝 (c y), ∀ᵐ t ∂timeMeasure, ‖u t (c.symm x)‖ ≤ C :=
      Eventually.of_forall fun x => time_ae.mono fun t ht =>
        hC (t,c.symm x) ⟨ht,mem_univ _⟩
    have hl : ∀ᵐ t ∂timeMeasure, Tendsto (fun x : D => u t (c.symm x))
        (𝓝 (c y)) (𝓝 (u t (c.symm (c y)))) := by
      filter_upwards [time_ae] with t ht
      have h : ContinuousAt (fun x : D => (t,c.symm x)) (c y) :=
        continuousAt_const.prodMk (c.symm.continuousAt (c.map_source hy))
      have hlim := Filter.Tendsto.comp (hu t ht (c.symm (c y))).tendsto h.tendsto
      exact hlim
    exact tendsto_integral_filter_of_dominated_convergence
      (F := fun (x : D) t => u t (c.symm x)) (f := fun t => u t (c.symm (c y)))
      (fun _ => C) hm hb hI hl
  have he : (fun x => ∫ t, u t x ∂timeMeasure) =ᶠ[𝓝 y]
      (fun x => ∫ t, u t (c.symm (c x)) ∂timeMeasure) := by
    filter_upwards [c.open_source.mem_nhds hy] with x hx
    rw [c.left_inv hx]
  exact continuousAt_local he (Filter.Tendsto.comp hchart (c.continuousAt hy))

variable {D B : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Set D} {F : ℝ → D → B}

private def SliceSmooth (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : ℝ → D → B) (s : ℝ) (z : D) : Prop :=
  ∃ (r : ℝ → W) (H : W × D → B), ContinuousAt r s ∧
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) H (r s,z) ∧
    (fun p : ℝ × D => F p.1 p.2) =ᶠ[𝓝 (s,z)]
      (fun p => H (r p.1,p.2))

private def SmoothFamily (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (S : Set D) (F : ℝ → D → B) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ S, SliceSmooth W F s z

private lemma slice_cont {s : ℝ} {z : D} (h : SliceSmooth W F s z) :
    ContinuousAt (fun p : ℝ × D => F p.1 p.2) (s,z) := by
  obtain ⟨r,H,hr,hH,he⟩ := h
  have hc : ContinuousAt (fun p : ℝ × D => (r p.1,p.2)) (s,z) :=
    (hr.comp continuousAt_fst).prodMk continuousAt_snd
  exact continuousAt_local he (Filter.Tendsto.comp hH.continuousAt hc)

private lemma slice_step {s : ℝ} {z : D} (h : SliceSmooth W F s z) :
    DifferentiableAt ℝ (F s) z ∧ SliceSmooth W (fun t => fderiv ℝ (F t)) s z := by
  obtain ⟨r,H,hr,hH,he⟩ := h
  let j : D →L[ℝ] W × D := (0 : D →L[ℝ] W).prod (ContinuousLinearMap.id ℝ D)
  let H' : W × D → D →L[ℝ] B := fun p => (fderiv ℝ H p).comp j
  have hf : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ H) (r s,z) :=
    hH.fderiv_right (by simp)
  have hH' : ContDiffAt ℝ (↑(⊤ : ℕ∞)) H' (r s,z) := by
    first
    | exact hf.clm_comp contDiffAt_const
    | exact ((ContinuousLinearMap.compL ℝ D (W × D) B).flip j).contDiff.contDiffAt.comp
        (r s,z) hf
  have hc : ContinuousAt (fun p : ℝ × D => (r p.1,p.2)) (s,z) :=
    (hr.comp continuousAt_fst).prodMk continuousAt_snd
  have h1 : ContDiffAt ℝ 1 H (r s,z) := hH.of_le (by simp)
  have hn : ∀ᶠ p in 𝓝 (r s,z), ContDiffAt ℝ 1 H p := by
    apply h1.eventually <;> simp
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp
    (show {p : ℝ × D | F p.1 p.2 = H (r p.1,p.2)} ∈ 𝓝 (s,z) from he)
  have hd : ∀ᶠ p in 𝓝 (s,z), HasFDerivAt (F p.1) (H' (r p.1,p.2)) p.2 := by
    filter_upwards [ho.mem_nhds hu, hc.tendsto.eventually hn] with p hp hh
    have hconst : HasFDerivAt (fun _ : D => r p.1) (0 : D →L[ℝ] W) p.2 :=
      by apply hasFDerivAt_const
    have hid : HasFDerivAt (fun y : D => y) (ContinuousLinearMap.id ℝ D) p.2 :=
      by apply hasFDerivAt_id
    have hj : HasFDerivAt (fun y : D => (r p.1,y)) j p.2 := hconst.prodMk hid
    refine ((hh.differentiableAt (by simp)).hasFDerivAt.comp p.2 hj).congr_of_eventuallyEq ?_
    have hq : ContinuousAt (fun y : D => (p.1,y)) p.2 :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hq (ho.mem_nhds hp)] with y hy
    exact hU hy
  exact ⟨hd.self_of_nhds.differentiableAt,r,H',hr,hH',hd.mono fun _ h => h.fderiv⟩

private lemma family_next (h : SmoothFamily W S F) :
    SmoothFamily W S (fun t => fderiv ℝ (F t)) :=
  fun s hs z hz => (slice_step (h s hs z hz)).2

private lemma family_continuous (h : SmoothFamily W S F) {z : D} (hz : z ∈ S) :
    ContinuousOn (fun t => F t z) (Icc (0 : ℝ) 1) := by
  intro s hs
  have hc : ContinuousAt (fun t : ℝ => (t,z)) s :=
    continuousAt_id.prodMk continuousAt_const
  have h' : ContinuousAt (fun t => F t z) s :=
    Filter.Tendsto.comp (slice_cont (h s hs z hz)) hc
  exact h'.continuousWithinAt

private def timeMean (F : ℝ → D → B) (z : D) : B := ∫ t, F t z ∂timeMeasure

variable [ProperSpace D] [CompleteSpace B]

private lemma mean_derivative (ho : IsOpen S) (h : SmoothFamily W S F)
    {z : D} (hz : z ∈ S) :
    HasFDerivAt (timeMean F) (timeMean (fun t => fderiv ℝ (F t)) z) z := by
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  let r := ε / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  have hr' : r < ε := by dsimp only [r]; linarith
  have hball : Metric.closedBall z r ⊆ S := fun x hx =>
    hε' (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) hr'))
  have hd := family_next h
  have hc : ContinuousOn (fun p : ℝ × D => fderiv ℝ (F p.1) p.2)
      (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z r) :=
    fun p hp => (slice_cont (hd p.1 hp.1 p.2 (hball hp.2))).continuousWithinAt
  have hk : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z r) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc
  have hm : ∀ᶠ x in 𝓝 z, AEStronglyMeasurable (fun t => F t x) timeMeasure := by
    filter_upwards [ho.mem_nhds hz] with x hx
    exact (time_integrable (family_continuous h hx)).aestronglyMeasurable
  have hi := time_integrable (family_continuous h hz)
  have hi' := time_integrable (family_continuous hd hz)
  have hb : ∀ᵐ t ∂timeMeasure, ∀ x ∈ Metric.ball z r, ‖fderiv ℝ (F t) x‖ ≤ C :=
    time_ae.mono fun t ht x hx => hC (t,x) ⟨ht,Metric.ball_subset_closedBall hx⟩
  have hI : Integrable (fun _ : ℝ => C) timeMeasure := time_integrable continuousOn_const
  have hder : ∀ᵐ t ∂timeMeasure, ∀ x ∈ Metric.ball z r,
      HasFDerivAt (F t) (fderiv ℝ (F t) x) x :=
    time_ae.mono fun t ht x hx =>
      (slice_step (h t ht x (hball (Metric.ball_subset_closedBall hx)))).1.hasFDerivAt
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x t => F t x) (F' := fun x t => fderiv ℝ (F t) x)
    (bound := fun _ => C) (Metric.ball_mem_nhds z hr) hm hi
    hi'.aestronglyMeasurable hb hI hder

private lemma mean_order (ho : IsOpen S) (h : SmoothFamily W S F) (k : ℕ) :
    ContDiffOn ℝ k (timeMean F) S := by
  induction k generalizing B with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun z hz => (mean_derivative ho h hz).continuousAt.continuousWithinAt
  | succ k ih =>
    have hd : DifferentiableOn ℝ (timeMean F) S := fun z hz =>
      (mean_derivative ho h hz).differentiableAt.differentiableWithinAt
    have hi : ContDiffOn ℝ k (timeMean (fun t => fderiv ℝ (F t))) S :=
      ih (family_next h)
    have hg : ContDiffOn ℝ k (fderiv ℝ (timeMean F)) S :=
      hi.congr (fun z hz => (mean_derivative ho h hz).fderiv)
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen ho]
    first
    | exact ⟨hd,hg⟩
    | exact ⟨hd,by simp,hg⟩
    | exact ⟨fun z hz => (mean_derivative ho h hz).differentiableAt,by simp,hg⟩

private lemma mean_smooth (ho : IsOpen S) (h : SmoothFamily W S F) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (timeMean F) S := by
  first
  | exact contDiffOn_infty.mpr (mean_order ho h)
  | exact contDiffOn_top.mpr (mean_order ho h)

end Integration

private lemma pair_rate {D B : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : ℝ → D} {g : ℝ → B}
    {v : D} {w : B} {s : ℝ} (hf : HasDerivAt f v s) (hg : HasDerivAt g w s) :
    HasDerivAt (fun t => (f t,g t)) (v,w) s := by
  first
  | exact hf.prodMk hg
  | exact hf.hasFDerivAt.prodMk hg.hasFDerivAt
  | have h := (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt
    change HasDerivAt (fun t => (f t,g t)) ((1 : ℝ) • v,(1 : ℝ) • w) s at h
    simpa only [one_smul] using h

private def differenceChart (P : LieChart G E) (p : E × E) : E :=
  P.e ((P.e.symm p.1)⁻¹ * P.e.symm p.2)

private lemma differenceChart_near (P : LieChart G E) :
    ∀ᶠ x in 𝓝 (0 : E), x ∈ P.e.target ∧
      ContDiffAt ℂ 1 (differenceChart P) (x,x) := by
  let j : E → E := fun z => P.e (P.e.symm z)⁻¹
  let k : E × E → E × E := fun p => (j p.1,p.2)
  let m : E × E → E := fun p => P.e (P.e.symm p.1 * P.e.symm p.2)
  have hj : ContDiffAt ℂ 1 j 0 := P.inversion.of_le (by simp)
  have hk : ContDiffAt ℂ 1 k (0,0) :=
    (hj.comp (0,0) contDiffAt_fst).prodMk contDiffAt_snd
  have hm : ContDiffAt ℂ 1 m (k (0,0)) := by
    have he : k (0,0) = (0,0) := by simp only [k,j,P.symm_zero,inv_one,P.centre]
    rw [he]
    exact P.product.of_le (by simp)
  have hd : ContDiffAt ℂ 1 (differenceChart P) (0,0) := by
    refine (hm.comp (0,0) hk).congr_of_eventuallyEq ?_
    have hfst : Tendsto Prod.fst (𝓝 ((0,0) : E × E)) (𝓝 0) := continuousAt_fst
    have hinv : ContinuousAt (fun p : E × E => P.e.symm p.1) (0,0) :=
      Filter.Tendsto.comp (P.e.symm.continuousAt P.zero_mem) hfst
    have hc : ContinuousAt (fun p : E × E => (P.e.symm p.1)⁻¹) (0,0) := hinv.inv
    have h0 : (P.e.symm 0)⁻¹ ∈ P.e.source := by
      rw [P.symm_zero,inv_one]
      exact P.one_mem
    filter_upwards [hc (P.e.open_source.mem_nhds h0)] with p hp
    simp only [Function.comp_apply,differenceChart,m,k,j,P.e.left_inv hp]
  have hn : ∀ᶠ p in 𝓝 ((0,0) : E × E), ContDiffAt ℂ 1 (differenceChart P) p := by
    apply hd.eventually <;> simp
  have hdiag : ContinuousAt (fun x : E => (x,x)) 0 :=
    continuousAt_id.prodMk continuousAt_id
  exact (show ∀ᶠ x in 𝓝 (0 : E), x ∈ P.e.target from
    P.e.open_target.mem_nhds P.zero_mem).and (hdiag.tendsto.eventually hn)

/-- Short chart segments give paths with a continuous left logarithmic
velocity. Connectedness will propagate the potential formula to all of G. -/
private lemma short_arcs (P : LieChart G E) :
    ∀ᶠ g in 𝓝 (1 : G), ∃ (a : ℝ → G) (X : ℝ → E), a 0 = 1 ∧ a 1 = g ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ContinuousAt a s ∧ ContinuousAt X s ∧
        leftSpeed P (X s) a s := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    (show {x : E | x ∈ P.e.target ∧ ContDiffAt ℂ 1 (differenceChart P) (x,x)} ∈
      𝓝 0 from differenceChart_near P)
  have ht : Tendsto P.e (𝓝 (1 : G)) (𝓝 0) := by
    simpa only [ContinuousAt,P.centre] using P.e.continuousAt P.one_mem
  filter_upwards [P.e.open_source.mem_nhds P.one_mem,
    ht (Metric.ball_mem_nhds (0 : E) hr)] with g hg hgb
  let v := P.e g
  let a : ℝ → G := fun s => P.e.symm (s • v)
  let X : ℝ → E := fun s => fderiv ℂ (differenceChart P) (s • v,s • v) (0,v)
  refine ⟨a,X,by simp only [a,zero_smul,P.symm_zero],
    by simp only [a,v,one_smul,P.e.left_inv hg],?_⟩
  intro s hs
  have hv : ‖v‖ < r := by
    have hvb : v ∈ Metric.ball (0 : E) r := hgb
    simpa only [Metric.mem_ball,dist_zero_right] using hvb
  have hv' : s • v ∈ Metric.ball (0 : E) r := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) hs.2) hv
  obtain ⟨hsrc,hsm⟩ := hb hv'
  have hline : ContinuousAt (fun t : ℝ => t • v) s :=
    continuousAt_id.smul continuousAt_const
  have ha : ContinuousAt a s := Filter.Tendsto.comp (P.e.symm.continuousAt hsrc) hline
  have hdf : ContDiffAt ℂ 0 (fderiv ℂ (differenceChart P)) (s • v,s • v) :=
    hsm.fderiv_right (by simp)
  have hdiag : ContinuousAt
      (fun t : ℝ => fderiv ℂ (differenceChart P) (t • v,t • v)) s :=
    Filter.Tendsto.comp hdf.continuousAt (hline.prodMk hline)
  have hX : ContinuousAt X s :=
    hdiag.clm_apply (show ContinuousAt (fun _ : ℝ => ((0 : E),v)) s from continuousAt_const)
  refine ⟨ha,hX,by simp,?_,?_⟩
  · have hshift : ContinuousAt a (s+0) := by simpa only [add_zero] using ha
    exact continuousAt_const.mul (hshift.comp (continuousAt_const.add continuousAt_id))
  · have hd : HasFDerivAt (differenceChart P)
        ((fderiv ℂ (differenceChart P) (s • v,s • v)).restrictScalars ℝ)
        (s • v,(s+(0 : ℝ)) • v) := by
      rw [add_zero]
      exact (hsm.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
    have hline' : HasDerivAt (fun t : ℝ => (s+t) • v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).const_add s).smul_const v
    exact hd.comp_hasDerivAt 0 (pair_rate (hasDerivAt_const (0 : ℝ) (s • v)) hline')

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [ConnectedSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) (↑(⊤ : ℕ∞)) Y]

/-- The left action uses the backward holomorphic automorphism. -/
def pullAction (A : HolAction P n Y) (η : Forms n Y) (g : G)
    (ω : MabuchiSpace η) : MabuchiSpace η :=
  mabuchiPullback η (A.back g) (A.aut g) ω

/-- The volume-normalized Mabuchi pairing. Throughout the metric and tangent
calculations we use the same measure, volumeOf from KahlerMeasure. Its real
frame consists of the real and imaginary coordinate axes. Its density is
√|det(ω(eᵢ,eⱼ))|, equivalently the Riemannian density since the matrix of
J has determinant one. The differential ddc in NormalizedMabuchiPullback
uses (H(b,Ja) - H(a,Jb))/2, the real formula for i∂∂̄. -/
def orbitL2Pairing (ω : Forms n Y) (u v : Y → ℝ) : ℝ :=
  ((volumeOf ω).real univ)⁻¹ * (∫ y, u y * v y ∂volumeOf ω)

/-- The real frame of KahlerMeasure uses both coordinate directions
for every complex coordinate. -/
lemma coordinate_axis (i : Fin n × Bool) :
    realFrame n (Pi.basisFun ℝ (Fin n × Bool) i) = axis i := by
  rcases i with ⟨i,b⟩
  funext j
  change complexify (Pi.basisFun ℝ (Fin n × Bool) (i,b)) j = axis (i,b) j
  by_cases h : j = i
  · subst j
    cases b <;> simp [complexify,axis,Pi.single_apply]
  · have h' := Ne.symm h
    cases b <;> simp [complexify,axis,Pi.single_apply,h,h']

/-- The density in the orbit metric is the Riemannian volume density
of the matrix ω(eᵢ,Jeⱼ). Multiplication of the two-form matrix by J twice
changes its sign, which gives the determinant identity without an orientation
choice for the enumerated real basis. -/
lemma density_gram (B : Bilinear n) :
    Orbit.density B = Real.sqrt |(Matrix.of fun i j : Fin n × Bool =>
      B (axis i) (Complex.I • axis j)).det| := by
  let e (i : Fin n × Bool) := realFrame n (Pi.basisFun ℝ (Fin n × Bool) i)
  let J : Matrix (Fin n × Bool) (Fin n × Bool) ℝ :=
    Matrix.of fun i j => (realFrame n).symm (Complex.I • e j) i
  let H : Matrix (Fin n × Bool) (Fin n × Bool) ℝ :=
    Matrix.of fun i j => B (e i) (Complex.I • e j)
  have hJ (j : Fin n × Bool) : ∑ k, J k j • e k = Complex.I • e j := by
    let v := (realFrame n).symm (Complex.I • e j)
    have hv := congrArg (realFrame n) ((Pi.basisFun ℝ (Fin n × Bool)).sum_repr v)
    simp only [map_sum,map_smul] at hv
    have he : realFrame n v = Complex.I • e j := (realFrame n).apply_symm_apply _
    first
    | exact hv.trans he
    | simpa only [J,Matrix.of_apply,e,v,Pi.basisFun_repr] using hv.trans he
  have hJJ (j : Fin n × Bool) : ∑ k, J k j • (Complex.I • e k) = -e j := by
    let L : Coord n →L[ℝ] Coord n := Complex.I • ContinuousLinearMap.id ℝ (Coord n)
    have h := congrArg L (hJ j)
    simp only [map_sum,map_smul] at h
    have h' : ∑ k, J k j • (Complex.I • e k) = Complex.I • (Complex.I • e j) := h
    rw [smul_smul,Complex.I_mul_I,neg_one_smul] at h'
    exact h'
  have h₁ : formMatrix B * J = H := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    change (∑ k, B (e i) (e k) * J k j) = B (e i) (Complex.I • e j)
    have h := congrArg (B (e i)) (hJ j)
    simp only [map_sum,map_smul,smul_eq_mul] at h
    exact (Finset.sum_congr rfl (fun k _ => mul_comm (B (e i) (e k)) (J k j))).trans h
  have h₂ : H * J = -formMatrix B := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    change (∑ k, B (e i) (Complex.I • e k) * J k j) = -B (e i) (e j)
    have h := congrArg (B (e i)) (hJJ j)
    simp only [map_sum,map_smul,smul_eq_mul,map_neg] at h
    exact (Finset.sum_congr rfl
      (fun k _ => mul_comm (B (e i) (Complex.I • e k)) (J k j))).trans h
  have hd₁ : |H.det| = |(formMatrix B).det| * |J.det| := by
    rw [← h₁,Matrix.det_mul,abs_mul]
  have hd₂ : |H.det| * |J.det| = |(formMatrix B).det| := by
    rw [← abs_mul,← Matrix.det_mul,h₂,Matrix.det_neg,abs_mul,abs_pow,
      abs_neg,abs_one,one_pow,one_mul]
  have hs : |H.det| * |H.det| = |(formMatrix B).det| * |(formMatrix B).det| := by
    calc
      _ = |H.det| * (|(formMatrix B).det| * |J.det|) :=
        congrArg (fun x : ℝ => |H.det| * x) hd₁
      _ = (|H.det| * |J.det|) * |(formMatrix B).det| := by ring
      _ = _ := by rw [hd₂]
  have he : |H.det| = |(formMatrix B).det| := by
    have hz : (|H.det| - |(formMatrix B).det|) *
        (|H.det| + |(formMatrix B).det|) = 0 := by nlinarith only [hs]
    rcases mul_eq_zero.mp hz with h | h
    · exact sub_eq_zero.mp h
    · linarith [abs_nonneg H.det,abs_nonneg (formMatrix B).det]
  have hH : H = Matrix.of (fun i j : Fin n × Bool =>
      B (axis i) (Complex.I • axis j)) := by
    apply Matrix.ext
    intro i j
    change B (e i) (Complex.I • e j) = B (axis i) (Complex.I • axis j)
    rw [show e i = axis i from coordinate_axis i,
      show e j = axis j from coordinate_axis j]
  rw [Orbit.density,← hH,he]

/-- In a unitary orthonormal frame ω is the sum of the n oriented
area forms on the complex coordinate planes. Its nth power is therefore
n! times the Riemannian volume, including in dimension zero. -/
def kahlerPowerMeasure (ω : Forms n Y) : Measure Y :=
  (n.factorial : ENNReal) • volumeOf ω

/-- The factor n! cancels in the normalized pairing of §5, line 2150. -/
lemma pairing_top_degree (ω : Forms n Y) (u v : Y → ℝ) :
    orbitL2Pairing ω u v = ((kahlerPowerMeasure ω).real univ)⁻¹ *
      (∫ y, u y * v y ∂kahlerPowerMeasure ω) := by
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hm : (kahlerPowerMeasure ω).real univ =
      (n.factorial : ℝ) * (volumeOf ω).real univ := by
    change (((n.factorial : ENNReal) • volumeOf ω) univ).toReal = _
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast]
    rfl
  rw [orbitL2Pairing,hm,kahlerPowerMeasure,integral_smul_measure,
    ENNReal.toReal_natCast,smul_eq_mul,mul_inv_rev,mul_assoc,
    ← mul_assoc (n.factorial : ℝ)⁻¹,inv_mul_cancel₀ hn,one_mul]

/-- The isometry statement includes the normalized tangent potentials,
their chartwise differentials and the change of variables for the volume
used in the orbit pairing. -/
def IsMabuchiIsometry (A : HolAction P n Y) (η : Forms n Y) (g : G) : Prop :=
  Function.Bijective (pullAction A η g) ∧
  (∀ ω : MabuchiSpace η, (pullAction A η g ω).val = A.orbit ω.val g) ∧
  (∀ (ω : MabuchiSpace η) (u v : Y → ℝ),
    SmoothPotential (n := n) u → SmoothPotential (n := n) v →
    (∫ y, u y ∂volumeOf ω.val) = 0 → (∫ y, v y ∂volumeOf ω.val) = 0 →
    let f := A.back g
    let ρ := (pullAction A η g ω).val
    differential f (ddc u) = ddc (u ∘ f.e) ∧
    differential f (ddc v) = ddc (v ∘ f.e) ∧
    SmoothPotential (n := n) (u ∘ f.e) ∧ SmoothPotential (n := n) (v ∘ f.e) ∧
    Measure.map f.e (volumeOf ρ) = volumeOf ω.val ∧
    (∫ y, u (f.e y) ∂volumeOf ρ) = 0 ∧ (∫ y, v (f.e y) ∂volumeOf ρ) = 0 ∧
    (∫ y, u (f.e y) * v (f.e y) ∂volumeOf ρ) = (∫ y, u y * v y ∂volumeOf ω.val) ∧
    ∀ γ : ℝ → MabuchiSpace η, γ 0 = ω →
      (Velocity (fun t => (γ t).val) (ddc u) →
        Velocity (fun t => (pullAction A η g (γ t)).val) (ddc (u ∘ f.e))) ∧
      (Velocity (fun t => (γ t).val) (ddc v) →
        Velocity (fun t => (pullAction A η g (γ t)).val) (ddc (v ∘ f.e)))) ∧
  ∀ (ω : MabuchiSpace η) (u v : Y → ℝ), Continuous u → Continuous v →
    let f := A.back g
    let ρ := (pullAction A η g ω).val
    (∫ y, u (f.e y) ∂volumeOf ρ) = (∫ y, u y ∂volumeOf ω.val) ∧
    (∫ y, v (f.e y) ∂volumeOf ρ) = (∫ y, v y ∂volumeOf ω.val) ∧
    orbitL2Pairing ρ (u ∘ f.e) (v ∘ f.e) = orbitL2Pairing ω.val u v

private lemma volumeIntegral (f : Bihol n Y) (ω : Forms n Y)
    (u : Y → ℝ) (hu : Continuous u) :
    (∫ y, u (f.e y) ∂volumeOf (pull f ω)) = ∫ y, u y ∂volumeOf ω := by
  calc
    _ = ∫ y, u y ∂Measure.map f.e (volumeOf (pull f ω)) :=
      (integral_map f.e.continuous.measurable.aemeasurable
        hu.aestronglyMeasurable).symm
    _ = _ := by rw [volume_map]

private lemma smooth_composed (f : Bihol n Y) {u : Y → ℝ}
    (hu : SmoothPotential (n := n) u) : SmoothPotential (n := n) (u ∘ f.e) :=
  ⟨hu.1.comp f.e.continuous, fun c => hu.2 (move f c)⟩

private lemma mass_pullback (f : Bihol n Y) (ω : Forms n Y) :
    (volumeOf (pull f ω)).real univ = (volumeOf ω).real univ := by
  have he : Measure.map f.e (volumeOf (pull f ω)) univ =
      volumeOf ω univ := by rw [volume_map]
  rw [Measure.map_apply f.e.continuous.measurable MeasurableSet.univ,
    Set.preimage_univ] at he
  exact congrArg ENNReal.toReal he

lemma pairing_pullback (f : Bihol n Y) (ω : Forms n Y) (u v : Y → ℝ)
    (hu : Continuous u) (hv : Continuous v) :
    orbitL2Pairing (pull f ω) (u ∘ f.e) (v ∘ f.e) = orbitL2Pairing ω u v := by
  exact congrArg₂ (fun x y : ℝ => x⁻¹ * y) (mass_pullback f ω)
    (volumeIntegral f ω (fun y => u y * v y) (hu.mul hv))

lemma action_isometry (A : HolAction P n Y) (η : Forms n Y) (g : G) :
    IsMabuchiIsometry A η g := by
  refine ⟨?_, fun _ => rfl, ?_, ?_⟩
  · have hinv (b : G) (ω : MabuchiSpace η) :
        pullAction A η b⁻¹ (pullAction A η b ω) = ω := by
      apply Subtype.ext
      change pull (A.back b⁻¹) (A.orbit ω.val b) = ω.val
      rw [← A.orbit_mul, inv_mul_cancel, A.orbit_one]
    constructor
    · intro ω ρ he
      exact (hinv g ω).symm.trans
        ((congrArg (pullAction A η g⁻¹) he).trans (hinv g ρ))
    · intro ω
      exact ⟨pullAction A η g⁻¹ ω, by simpa only [inv_inv] using hinv g⁻¹ ω⟩
  · intro ω u v hu hv hu0 hv0
    let f := A.back g
    have hmap : Measure.map f.e (volumeOf (pull f ω.val)) = volumeOf ω.val := by
      rw [volume_map]
    refine ⟨rfl, rfl, smooth_composed f hu, smooth_composed f hv, hmap,
      (volumeIntegral f ω.val u hu.1).trans hu0,
      (volumeIntegral f ω.val v hv.1).trans hv0,
      volumeIntegral f ω.val (fun y => u y * v y) (hu.1.mul hv.1), ?_⟩
    intro γ hγ
    -- The componentwise transport theorem is independent of the test
    -- potentials. Zero tests extract that assertion without changing measure.
    let z : Y → ℝ := fun _ => 0
    have hs : SmoothPotential (n := n) z := ⟨continuous_const, fun _ => contDiffOn_const⟩
    have hz : (∫ y, z y ∂dV ω.val) = 0 := by simp [z]
    have hc := (normalizedMabuchiPullback η ω.val f (A.aut g)
      ω.property z z hs hs hz hz).2.1
    have he : (γ 0).val = ω.val := congrArg (fun x : MabuchiSpace η => x.val) hγ
    exact ⟨fun h => hc (fun t => (γ t).val) (ddc u) he h,
      fun h => hc (fun t => (γ t).val) (ddc v) he h⟩
  · intro ω u v hu hv
    let f := A.back g
    exact ⟨volumeIntegral f ω.val u hu, volumeIntegral f ω.val v hv,
      pairing_pullback f ω.val u v hu hv⟩

/- The infinitesimal action is calculated in the inverse-action coordinates
of PullbackVariation. The Hamiltonian sign is dH = -ι_field ω. The adjoint
in the equivariance identity is realized by differentiating conjugation. -/
private lemma action_zero (A : HolAction P n Y) (c : Patch n Y) (z : Coord n)
    (hz : z ∈ c.dom) : A.coord c (0,z) = z := by
  first
  | exact A.coord_zero c z hz
  | simp only [HolAction.coord,actionCoordinate,P.symm_zero,A.one]
    exact (Classical.choose_spec c.inverse z hz).1

private lemma action_recover (A : HolAction P n Y) (a : G) (ha : a ∈ P.e.source)
    (c : Patch n Y) (z : Coord n)
    (hm : (A.back a).e (c.param z) ∈ c.param '' c.dom) :
    c.param (A.coord c (P.e a,z)) = (A.back a).e (c.param z) := by
  obtain ⟨w,hw,he⟩ := hm
  have h : A.coord c (P.e a,z) = A.coord c (0,w) := by
    simp only [HolAction.coord,actionCoordinate,P.e.left_inv ha,P.symm_zero,A.one,he]
  rw [h,action_zero A c w hw,he]

def GeneratorEquations (A : HolAction P n Y) (ω : Forms n Y) (M : MomentMap A ω) : Prop :=
  ∀ (ξ : P.lie (A.stabilizer ω)) (γ : ℝ → G), P.Curve γ (ξ : E) →
    (∀ (c : Patch n Y) (z : Coord n), z ∈ c.dom →
      HasDerivAt (fun t => actionCoordinate P A.back c (P.e (γ t),z))
        (A.field c (ξ : E) z) 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), c.param (A.coord c (P.e (γ t),z)) =
        (A.back (γ t)).e (c.param z)) ∧
      ∀ v, fderiv ℝ (M.H ξ ∘ c.param) z v = -ω c z (A.field c (ξ : E) z) v) ∧
    ∀ (a : G) (ha : a ∈ A.stabilizer ω),
      P.Curve (fun t => a * γ t * a⁻¹) (P.conjugateLie ha ξ : E) ∧
      M.H (P.conjugateLie ha ξ) = M.H ξ ∘ (A.back a).e

lemma generator_equations (A : HolAction P n Y) (ω : Forms n Y) (M : MomentMap A ω) :
    GeneratorEquations A ω M := by
  intro ξ γ hγ
  constructor
  · intro c z hz
    let k : ℝ → E × Coord n := fun t => (P.e (γ t),z)
    have hk : HasDerivAt k ((ξ : E),(0 : Coord n)) (0 : ℝ) :=
      pair_rate hγ.speed (hasDerivAt_const (0 : ℝ) z)
    have hd : HasFDerivAt (A.coord c) (fderiv ℝ (A.coord c) (0,z)) (k 0) := by
      dsimp only [k]
      rw [hγ.start,P.centre]
      exact ((A.regular c z hz).1.differentiableAt (by simp)).hasFDerivAt
    have hfield := hd.comp_hasDerivAt (0 : ℝ) hk
    refine ⟨hfield,?_,M.hamiltonian ξ c z hz⟩
    have hc : ContinuousAt (fun t => (γ t,c.param z)) 0 :=
      hγ.cont.prodMk continuousAt_const
    have hs : γ 0 ∈ P.e.source := by rw [hγ.start]; exact P.one_mem
    have hm : (A.back (γ 0)).e (c.param z) ∈ c.param '' c.dom := by
      rw [hγ.start,A.one]
      exact ⟨z,hz,rfl⟩
    filter_upwards [hγ.cont (P.e.open_source.mem_nhds hs),
      (A.joint.continuousAt.comp hc) (c.openImage.mem_nhds hm)] with t ht ht'
    exact action_recover A (γ t) ht c z ht'
  · intro a ha
    exact ⟨hγ.conj a,M.equivariant a ha ξ⟩

/-- The smooth-potential realization of the fixed Kähler class. The
potential is a global real function and its actual i∂∂̄ occurs in every
holomorphic chart. The equation is imposed only on the chart domain. -/
def PotentialClass (η ρ : Forms n Y) : Prop :=
  Kahler η ∧ Kahler ρ ∧ ∃ u : Y → ℝ, SmoothPotential (n := n) u ∧
    ∀ (c : Patch n Y) (z : Coord n), z ∈ c.dom → ∀ a b,
      ρ c z a b = η c z a b + ddc u c z a b

abbrev PotentialSpace (η : Forms n Y) := {ρ : Forms n Y // PotentialClass η ρ}

private lemma ddc_sum {u v : Y → ℝ} (hu : SmoothPotential (n := n) u)
    (hv : SmoothPotential (n := n) v) (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom)
    (a b : Coord n) : ddc (u+v) c z a b = ddc u c z a b + ddc v c z a b := by
  let f := u ∘ c.param
  let g := v ∘ c.param
  have hn := c.openDom.mem_nhds hz
  have hf : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ f) z :=
    ((hu.2 c).contDiffAt hn).fderiv_right (by simp)
  have hg : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ g) z :=
    ((hv.2 c).contDiffAt hn).fderiv_right (by simp)
  have he : fderiv ℝ ((u+v) ∘ c.param) =ᶠ[𝓝 z]
      (fun x => fderiv ℝ f x + fderiv ℝ g x) := by
    filter_upwards [hn] with x hx
    have h₁ := ((hu.2 c).contDiffAt (c.openDom.mem_nhds hx)).differentiableAt (by simp)
    have h₂ := ((hv.2 c).contDiffAt (c.openDom.mem_nhds hx)).differentiableAt (by simp)
    exact (h₁.hasFDerivAt.add h₂.hasFDerivAt).fderiv
  have hh := (((hf.differentiableAt (by simp)).hasFDerivAt.add
    (hg.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq he).fderiv
  unfold ddc
  rw [hh]
  simp only [ContinuousLinearMap.add_apply,f,g]
  ring

theorem potentialClass_self {ω : Forms n Y} (hw : Kahler ω) : PotentialClass ω ω := by
  let u : Y → ℝ := 0
  have hu : SmoothPotential (n := n) u := ⟨continuous_const,fun _ => contDiffOn_const⟩
  refine ⟨hw,hw,u,hu,?_⟩
  intro c z hz a b
  have h := ddc_sum hu hu c z hz a b
  have he : u + u = u := zero_add _
  rw [he] at h
  linarith only [h]

private lemma potential_trans {η ρ τ : Forms n Y} (h : PotentialClass η ρ)
    (h' : PotentialClass ρ τ) : PotentialClass η τ := by
  obtain ⟨hη,_,u,hu,he⟩ := h
  obtain ⟨_,hτ,v,hv,he'⟩ := h'
  refine ⟨hη,hτ,u+v,⟨hu.1.add hv.1,fun c => (hu.2 c).add (hv.2 c)⟩,?_⟩
  intro c z hz a b
  rw [he' c z hz a b,he c z hz a b,ddc_sum hu hv c z hz a b,add_assoc]

/-- Smoothness in the space variable of a linear family of smooth
Hamiltonians follows by expanding in a finite real basis. -/
private lemma smooth_evaluation (T : E →ₗ[ℝ] (Y → ℝ))
    (hT : ∀ v, SmoothPotential (n := n) (T v)) :
    Continuous (fun p : E × Y => T p.1 p.2) ∧
    ∀ (c : Patch n Y) (z : Coord n), z ∈ c.dom → ∀ v : E,
      ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun p : E × Coord n => T p.1 (c.param p.2)) (v,z) := by
  let b := Module.finBasis ℝ E
  let l (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  have hexp (v : E) (y : Y) : T v y = ∑ i, l i v * T (b i) y := by
    have he := congrArg T (b.sum_repr v)
    simp only [map_sum,map_smul] at he
    have h := congrFun he y
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
    exact h.symm
  constructor
  · have hsum (S : Finset (Fin (Module.finrank ℝ E))) :
        Continuous (fun p : E × Y => ∑ i ∈ S, l i p.1 * T (b i) p.2) := by
      induction S using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | @insert i S hi ih =>
        simp only [Finset.sum_insert hi]
        exact (((l i).continuous.comp continuous_fst).mul
          ((hT (b i)).1.comp continuous_snd)).add ih
    rw [show (fun p : E × Y => T p.1 p.2) =
      (fun p => ∑ i, l i p.1 * T (b i) p.2) from funext fun p => hexp p.1 p.2]
    exact hsum Finset.univ
  · intro c z hz v
    have hsum (S : Finset (Fin (Module.finrank ℝ E))) :
        ContDiffAt ℝ (↑(⊤ : ℕ∞))
          (fun p : E × Coord n => ∑ i ∈ S, l i p.1 * T (b i) (c.param p.2)) (v,z) := by
      induction S using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact contDiffAt_const
      | @insert i S hi ih =>
        simp only [Finset.sum_insert hi]
        have h₁ : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun p : E × Coord n => l i p.1) (v,z) :=
          (l i).contDiff.contDiffAt.comp (v,z) contDiffAt_fst
        have h₂ := ((hT (b i)).2 c).contDiffAt (c.openDom.mem_nhds hz)
        exact (h₁.mul (h₂.comp (v,z) contDiffAt_snd)).add ih
    rw [show (fun p : E × Coord n => T p.1 (c.param p.2)) =
      (fun p => ∑ i, l i p.1 * T (b i) (c.param p.2)) from
        funext fun p => hexp p.1 (c.param p.2)]
    exact hsum Finset.univ

private lemma transported_family (A : HolAction P n Y) (T : E →ₗ[ℝ] (Y → ℝ))
    (hT : ∀ v, SmoothPotential (n := n) (T v)) (a : ℝ → G) (X : ℝ → E)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousAt a s ∧ ContinuousAt X s)
    (c : Patch n Y) :
    SmoothFamily (E × E) c.dom (fun s => (T (X s) ∘ (A.back (a s)).e) ∘ c.param) := by
  intro s hs z hz
  let d := move (A.back (a s)) c
  let b : ℝ → G := fun t => (a s)⁻¹ * a t
  let r : ℝ → E × E := fun t => (X t,P.e (b t))
  let U : E × Coord n → ℝ := fun p => T p.1 (d.param p.2)
  let k : (E × E) × Coord n → E × Coord n := fun p => (p.1.2,p.2)
  let j : (E × E) × Coord n → E × Coord n := fun p => (p.1.1,A.coord d (k p))
  have hb : ContinuousAt b s := continuousAt_const.mul (ha s hs).1
  have hbs : b s = 1 := inv_mul_cancel _
  have hsrc : b s ∈ P.e.source := by rw [hbs]; exact P.one_mem
  have hr : ContinuousAt r s :=
    (ha s hs).2.prodMk ((P.e.continuousAt hsrc).comp hb)
  have h0 : P.e (b s) = 0 := by rw [hbs,P.centre]
  have hk : ContDiffAt ℝ (↑(⊤ : ℕ∞)) k (r s,z) :=
    (contDiffAt_snd.comp (r s,z) contDiffAt_fst).prodMk contDiffAt_snd
  have hcoord : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (A.coord d) (k (r s,z)) := by
    change ContDiffAt ℝ (↑(⊤ : ℕ∞)) (A.coord d) (P.e (b s),z)
    rw [h0]
    exact (A.regular d z hz).1
  have hj : ContDiffAt ℝ (↑(⊤ : ℕ∞)) j (r s,z) :=
    (contDiffAt_fst.comp (r s,z) contDiffAt_fst).prodMk (hcoord.comp (r s,z) hk)
  have hU : ContDiffAt ℝ (↑(⊤ : ℕ∞)) U (j (r s,z)) := by
    change ContDiffAt ℝ (↑(⊤ : ℕ∞)) U (X s,A.coord d (P.e (b s),z))
    rw [h0,action_zero A d z hz]
    exact (smooth_evaluation T hT).2 d z hz (X s)
  refine ⟨r,U ∘ j,hr,hU.comp (r s,z) hj,?_⟩
  have hfst : Tendsto Prod.fst (𝓝 (s,z)) (𝓝 s) := continuousAt_fst
  have hsnd : Tendsto Prod.snd (𝓝 (s,z)) (𝓝 z) := continuousAt_snd
  have hb' : ContinuousAt (fun p : ℝ × Coord n => b p.1) (s,z) := by
    have hcomp := Filter.Tendsto.comp hb.tendsto hfst
    exact hcomp
  have hd' : ContinuousAt (fun p : ℝ × Coord n => d.param p.2) (s,z) := by
    have hcomp := Filter.Tendsto.comp (d.hol z hz).continuousAt.tendsto hsnd
    exact hcomp
  have hact := A.joint.continuousAt.comp (hb'.prodMk hd')
  have hm : (A.back (b s)).e (d.param z) ∈ d.param '' d.dom := by
    rw [hbs,A.one]
    exact ⟨z,hz,rfl⟩
  filter_upwards [hb' (P.e.open_source.mem_nhds hsrc),
    hact (d.openImage.mem_nhds hm)] with p hp hp'
  change T (X p.1) ((A.back (a p.1)).e (c.param p.2)) =
    T (X p.1) (d.param (A.coord d (P.e (b p.1),p.2)))
  rw [action_recover A (b p.1) hp d p.2 hp']
  change T (X p.1) ((A.back (a p.1)).e (c.param p.2)) =
    T (X p.1) ((A.back (b p.1)).e ((A.back (a s)).e (c.param p.2)))
  rw [← A.mul,show a s * b p.1 = a p.1 from mul_inv_cancel_left _ _]

private lemma integrate_evaluations {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] {f : ℝ → B}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (l r : B →L[ℝ] ℝ) :
    ContinuousOn (fun t => (l (f t) - r (f t)) / 2) (Icc (0 : ℝ) 1) ∧
      (l (∫ t, f t ∂timeMeasure) - r (∫ t, f t ∂timeMeasure)) / 2 =
        ∫ t, (l (f t) - r (f t)) / 2 ∂timeMeasure := by
  have hc (L : B →L[ℝ] ℝ) : ContinuousOn (fun t => L (f t)) (Icc (0 : ℝ) 1) :=
    L.continuous.comp_continuousOn hf
  have he (L : B →L[ℝ] ℝ) :
      L (∫ t, f t ∂timeMeasure) = ∫ t, L (f t) ∂timeMeasure := by
    have h := L.integral_comp_comm (time_integrable hf)
    first | exact h | exact h.symm
  have hhalf (x : ℝ) : x / 2 = (2 : ℝ)⁻¹ * x := by
    rw [div_eq_mul_inv,mul_comm]
  simp only [hhalf]
  constructor
  · exact continuousOn_const.mul ((hc l).sub (hc r))
  · rw [he l,he r,integral_const_mul,
      integral_sub (time_integrable (hc l)) (time_integrable (hc r))]

/-- Two applications of differentiation under the integral commute the
compact-parameter integral with the chart formula for i∂∂̄. -/
private lemma average_ddc {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (u : ℝ → Y → ℝ) (c : Patch n Y)
    (h : SmoothFamily W c.dom (fun t => u t ∘ c.param))
    (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
    ContinuousOn (fun t => ddc (u t) c z a b) (Icc (0 : ℝ) 1) ∧
    ddc (fun y => ∫ t, u t y ∂timeMeasure) c z a b =
      ∫ t, ddc (u t) c z a b ∂timeMeasure := by
  letI : ProperSpace (Coord n) := FiniteDimensional.proper ℝ (Coord n)
  let F := fun t => u t ∘ c.param
  let F₁ := fun t => fderiv ℝ (F t)
  let F₂ := fun t => fderiv ℝ (F₁ t)
  have h₁ : SmoothFamily W c.dom F₁ := family_next h
  have h₂ : SmoothFamily W c.dom F₂ := family_next h₁
  let ev (v w : Coord n) : (Coord n →L[ℝ] Coord n →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ w).comp
      (ContinuousLinearMap.apply ℝ (Coord n →L[ℝ] ℝ) v)
  have he := integrate_evaluations (family_continuous h₂ hz)
    (ev b (Complex.I • a)) (ev a (Complex.I • b))
  constructor
  · exact he.1
  · have hfirst : fderiv ℝ (timeMean F) =ᶠ[𝓝 z] timeMean F₁ := by
      filter_upwards [c.openDom.mem_nhds hz] with x hx
      exact (mean_derivative c.openDom h hx).fderiv
    have hsecond : fderiv ℝ (fderiv ℝ (timeMean F)) z = timeMean F₂ z :=
      ((mean_derivative c.openDom h₁ hz).congr_of_eventuallyEq hfirst).fderiv
    change (fderiv ℝ (fderiv ℝ (timeMean F)) z b (Complex.I • a) -
      fderiv ℝ (fderiv ℝ (timeMean F)) z a (Complex.I • b)) / 2 = _
    rw [hsecond]
    exact he.2

/- The underlying orbit and metric can be constructed directly for every
Kähler form, with the potential class above as their ambient space. -/

def formOrbit (A : HolAction P n Y) (ω : Forms n Y)
    (q : G ⧸ A.stabilizer ω) : Forms n Y := A.orbit ω (rep q)

lemma formOrbit_project (A : HolAction P n Y) (ω : Forms n Y) (a : G) :
    formOrbit A ω (project (A.stabilizer ω) a) = A.orbit ω a := by
  let K := A.stabilizer ω
  let b := rep (project K a)
  have he : project K a = project K b := (project_rep (project K a)).symm
  have hk : a⁻¹ * b ∈ K := QuotientGroup.eq.mp he
  have hfix : A.orbit ω (a⁻¹ * b) = ω := hk
  have h := A.orbit_mul ω a (a⁻¹ * b)
  rw [mul_inv_cancel_left, hfix] at h
  exact h

/-- Every representation by cubical periods is preserved. Represents tests
finite sums of integrals of the actual two-form over smooth chart squares
whose weighted edges cancel. The same cycle is used on both sides below. -/
lemma orbit_preserves_periods (A : HolAction P n Y) {ω : Forms n Y}
    (hw : Kahler ω) (g : G) : Kahler (A.orbit ω g) ∧
    ∀ c : CubicalCocycle Y, Represents (A.orbit ω g) c ↔ Represents ω c := by
  have hk : Kahler (A.orbit ω g) := by
    let f := A.back g
    refine ⟨fun c => hw.1 (move f c), ?_⟩
    intro c d z φ hz hd hφ he u v
    exact hw.2 (move f c) (move f d) z φ hz hd hφ
      (he.mono fun _ h => congrArg f.e h) u v
  have forward (b : G) (τ : Forms n Y) (hτ : Kahler τ) (c : CubicalCocycle Y)
      (hc : Represents τ c) : Represents (A.orbit τ b) c := by
    have h0 : H0 τ τ := ⟨hτ,hτ,c,hc,hc⟩
    have h1 : H0 τ (A.orbit τ b) := (pullAction A τ b ⟨τ,h0⟩).property
    obtain ⟨d,hd,hd'⟩ := h1.2.2
    intro k w T hT
    exact (hd' k w T hT).trans ((hd k w T hT).symm.trans (hc k w T hT))
  refine ⟨hk, fun c => ⟨?_, forward g ω hw c⟩⟩
  intro hc
  have h := forward g⁻¹ (A.orbit ω g) hk c hc
  have he : A.orbit (A.orbit ω g) g⁻¹ = ω := by
    change pull (A.back g⁻¹) (A.orbit ω g) = ω
    rw [← A.orbit_mul, inv_mul_cancel, A.orbit_one]
  rw [he] at h
  exact h

open Orbit.MomentMap

private lemma potential_pull (A : HolAction P n Y) {η ρ : Forms n Y}
    (h : PotentialClass η ρ) (g : G) :
    PotentialClass (A.orbit η g) (A.orbit ρ g) := by
  obtain ⟨hη,hρ,u,hu,he⟩ := h
  refine ⟨(orbit_preserves_periods A hη g).1,(orbit_preserves_periods A hρ g).1,
    u ∘ (A.back g).e,smooth_composed (A.back g) hu,?_⟩
  intro c z hz a b
  exact he (move (A.back g) c) z hz a b

/-- Integrate the actual Hamiltonian tangent potentials of the orbit.
The resulting global potential witnesses membership in the reference
class without any choice of a singular cocycle. -/
private lemma arc_potential (A : HolAction P n Y) {ω : Forms n Y} (hw : Kahler ω)
    (R : P.RealForm (A.stabilizer ω)) (M : MomentMap A ω)
    (a : ℝ → G) (X : ℝ → E) (h0 : a 0 = 1)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousAt a s ∧ ContinuousAt X s ∧
      leftSpeed P (X s) a s) : PotentialClass ω (A.orbit ω (a 1)) := by
  let T := M.tangent R hw
  let u : ℝ → Y → ℝ := fun s => T (X s) ∘ (A.back (a s)).e
  let U : Y → ℝ := fun y => ∫ t, u t y ∂timeMeasure
  have hT : ∀ v, SmoothPotential (n := n) (T v) := M.tangent_smooth R hw
  have hf (c : Patch n Y) : SmoothFamily (E × E) c.dom (fun t => u t ∘ c.param) :=
    transported_family A T hT a X (fun s hs => ⟨(ha s hs).1,(ha s hs).2.1⟩) c
  have hU : SmoothPotential (n := n) U := by
    constructor
    · apply continuous_time_integral (Coord n) u
      intro s hs y
      have h₁ : ContinuousAt (fun p : ℝ × Y => (a p.1,p.2)) (s,y) :=
        ((ha s hs).1.comp continuousAt_fst).prodMk continuousAt_snd
      have h₂ : ContinuousAt (fun p : ℝ × Y => X p.1) (s,y) :=
        (ha s hs).2.1.comp continuousAt_fst
      have hjoint : ContinuousAt (fun p : G × Y => (A.back p.1).e p.2)
          (a s,y) := A.joint.continuousAt
      have hback : ContinuousAt (fun p : ℝ × Y => (A.back (a p.1)).e p.2)
          (s,y) := Filter.Tendsto.comp hjoint h₁
      have heval : ContinuousAt (fun p : E × Y => T p.1 p.2)
          (X s,(A.back (a s)).e y) := (smooth_evaluation T hT).1.continuousAt
      have hcomp := Filter.Tendsto.comp heval (h₂.prodMk hback)
      exact hcomp
    · intro c
      letI : ProperSpace (Coord n) := FiniteDimensional.proper ℝ (Coord n)
      exact mean_smooth c.openDom (hf c)
  refine ⟨hw,(orbit_preserves_periods A hw (a 1)).1,U,hU,?_⟩
  intro c z hz v w
  have hrate (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t => A.orbit ω (a t) c z v w) (ddc (u s) c z v w) s := by
    have hshift : HasDerivAt (fun t => A.orbit ω (a (s+t)) c z v w)
        (ddc (u s) c z v w) 0 := by
      have h := M.orbit_velocity R hw (ha s hs).2.2
        (move (A.back (a s)) c) z hz v w
      refine h.congr_of_eventuallyEq ?_
      refine Eventually.of_forall ?_
      intro t
      have he : A.orbit ω (a (s+t)) =
          pull (A.back (a s)) (A.orbit ω ((a s)⁻¹ * a (s+t))) := by
        rw [← A.orbit_mul,mul_inv_cancel_left]
      exact congrArg (fun ρ : Forms n Y => ρ c z v w) he
    have h₂ : HasDerivAt (fun t => A.orbit ω (a (s+t)) c z v w)
        (ddc (u s) c z v w) (-s+s) := by
      rw [neg_add_cancel]
      exact hshift
    have h₃ : HasDerivAt (fun t : ℝ => -s+t) 1 s := (hasDerivAt_id' s).const_add (-s)
    have he (t : ℝ) : s + (-s+t) = t := by abel
    simpa only [Function.comp_def,he,one_smul] using HasDerivAt.scomp s h₂ h₃
  obtain ⟨hc,hd⟩ := average_ddc u c (hf c) z hz v w
  have hi : IntervalIntegrable (fun t => ddc (u t) c z v w) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hc
  have hder : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => A.orbit ω (a t) c z v w) (ddc (u s) c z v w) s := by
    rw [uIcc_of_le zero_le_one]
    exact hrate
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi
  change (∫ t in (0 : ℝ)..1, ddc (u t) c z v w) =
    A.orbit ω (a 1) c z v w - A.orbit ω (a 0) c z v w at hft
  rw [intervalIntegral.integral_of_le zero_le_one,h0,A.orbit_one] at hft
  have hdiff : ddc U c z v w = A.orbit ω (a 1) c z v w - ω c z v w := hd.trans hft
  rw [hdiff]
  abel

/-- The short arcs give a neighborhood of the identity in which the
orbit forms have global smooth potentials. This property is multiplicative.
Its complement is open by using the short increment b⁻¹a at a nearby b. -/
theorem orbit_has_potential (A : HolAction P n Y) {ω : Forms n Y} (hw : Kahler ω)
    (R : P.RealForm (A.stabilizer ω)) (M : MomentMap A ω) :
    ∀ g : G, PotentialClass ω (A.orbit ω g) := by
  let S := {g : G | PotentialClass ω (A.orbit ω g)}
  have h1 : (1 : G) ∈ S := by
    change PotentialClass ω (A.orbit ω 1)
    rw [A.orbit_one]
    exact potentialClass_self hw
  have hm (a b : G) (ha : a ∈ S) (hb : b ∈ S) : a*b ∈ S := by
    change PotentialClass ω (A.orbit ω (a*b))
    rw [A.orbit_mul]
    exact potential_trans ha (potential_pull A hb a)
  have near : ∀ᶠ g in 𝓝 (1 : G), g ∈ S := by
    filter_upwards [short_arcs P] with g hg
    obtain ⟨a,X,h0,hg',ha⟩ := hg
    change PotentialClass ω (A.orbit ω g)
    rw [← hg']
    exact arc_potential A hw R M a X h0 ha
  have hopen : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro a ha
    have ht : Tendsto (fun b : G => a⁻¹ * b) (𝓝 a) (𝓝 1) := by
      simpa only [inv_mul_cancel] using
        (show Continuous (fun b : G => a⁻¹ * b) from continuous_const.mul continuous_id).tendsto a
    filter_upwards [ht.eventually near] with b hb
    simpa only [mul_inv_cancel_left] using hm a (a⁻¹*b) ha hb
  have hcomp : IsOpen Sᶜ := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro a ha
    have ht : Tendsto (fun b : G => b⁻¹ * a) (𝓝 a) (𝓝 1) := by
      simpa only [inv_mul_cancel] using
        (show Continuous (fun b : G => b⁻¹ * a) from continuous_id.inv.mul continuous_const).tendsto a
    filter_upwards [ht.eventually near] with b hb
    intro h
    apply ha
    simpa only [mul_inv_cancel_left] using hm b (b⁻¹*a) h hb
  intro g
  change g ∈ S
  by_contra hn
  have hcover : (univ : Set G) ⊆ S ∪ Sᶜ := by
    intro x _
    by_cases hx : x ∈ S
    · exact Or.inl hx
    · exact Or.inr hx
  have hc : IsPreconnected (univ : Set G) := isPreconnected_univ
  obtain ⟨x,_,hx,hx'⟩ := hc S Sᶜ hopen hcomp hcover
    ⟨1,mem_univ _,h1⟩ ⟨g,mem_univ _,hn⟩
  exact hx' hx

private def classEquiv (A : HolAction P n Y) (ω : Forms n Y)
    (h : ∀ g : G, PotentialClass ω (A.orbit ω g)) :
    G → PotentialSpace ω ≃ PotentialSpace ω := by
  let F : G → PotentialSpace ω → PotentialSpace ω := fun g ρ =>
    ⟨A.orbit ρ.val g,potential_trans (h g) (potential_pull A ρ.property g)⟩
  have hi (g : G) (ρ : PotentialSpace ω) : F g⁻¹ (F g ρ) = ρ := by
    apply Subtype.ext
    change pull (A.back g⁻¹) (A.orbit ρ.val g) = ρ.val
    rw [← A.orbit_mul,inv_mul_cancel,A.orbit_one]
  exact fun g =>
    { toFun := F g
      invFun := F g⁻¹
      left_inv := hi g
      right_inv := fun ρ => by simpa only [inv_inv] using hi g⁻¹ ρ }

/-- A genuine action on the fixed potential class, including the
transport of form velocities, normalized potentials and the L² metric. -/
def IsClassAction (A : HolAction P n Y) (ω : Forms n Y)
    (F : G → PotentialSpace ω ≃ PotentialSpace ω) : Prop :=
  (∀ (g : G) (ρ : PotentialSpace ω), (F g ρ).val = A.orbit ρ.val g) ∧
  (∀ ρ : PotentialSpace ω, F 1 ρ = ρ) ∧
  (∀ (a b : G) (ρ : PotentialSpace ω), F (a*b) ρ = F a (F b ρ)) ∧
  ∀ (g : G) (ρ : PotentialSpace ω) (u v : Y → ℝ),
    SmoothPotential (n := n) u → SmoothPotential (n := n) v →
    let f := A.back g
    let τ := (F g ρ).val
    differential f (ddc u) = ddc (u ∘ f.e) ∧
    differential f (ddc v) = ddc (v ∘ f.e) ∧
    SmoothPotential (n := n) (u ∘ f.e) ∧ SmoothPotential (n := n) (v ∘ f.e) ∧
    Measure.map f.e (volumeOf τ) = volumeOf ρ.val ∧
    (∫ y, u (f.e y) ∂volumeOf τ) = (∫ y, u y ∂volumeOf ρ.val) ∧
    (∫ y, v (f.e y) ∂volumeOf τ) = (∫ y, v y ∂volumeOf ρ.val) ∧
    orbitL2Pairing τ (u ∘ f.e) (v ∘ f.e) = orbitL2Pairing ρ.val u v ∧
    ∀ γ : ℝ → PotentialSpace ω, γ 0 = ρ →
      (Velocity (fun t => (γ t).val) (ddc u) →
        Velocity (fun t => (F g (γ t)).val) (ddc (u ∘ f.e))) ∧
      (Velocity (fun t => (γ t).val) (ddc v) →
        Velocity (fun t => (F g (γ t)).val) (ddc (v ∘ f.e)))

private lemma class_isometry (A : HolAction P n Y) (ω : Forms n Y)
    (h : ∀ g : G, PotentialClass ω (A.orbit ω g)) :
    IsClassAction A ω (classEquiv A ω h) := by
  refine ⟨fun _ _ => rfl,?_,?_,?_⟩
  · intro ρ
    exact Subtype.ext (A.orbit_one ρ.val)
  · intro a b ρ
    exact Subtype.ext (A.orbit_mul ρ.val a b)
  · intro g ρ u v hu hv
    let f := A.back g
    have hm : Measure.map f.e (volumeOf (pull f ρ.val)) = volumeOf ρ.val := by
      rw [volume_map]
    refine ⟨rfl,rfl,smooth_composed f hu,smooth_composed f hv,hm,
      volumeIntegral f ρ.val u hu.1,volumeIntegral f ρ.val v hv.1,
      pairing_pullback f ρ.val u v hu.1 hv.1,?_⟩
    intro γ _
    exact ⟨fun H c z hz a b => H (move f c) z hz a b,
      fun H c z hz a b => H (move f c) z hz a b⟩

private lemma mass_positive {ω : Forms n Y} (hw : Kahler ω) :
    0 < (volumeOf ω).real univ := by
  have hnn : 0 ≤ (volumeOf ω).real univ := ENNReal.toReal_nonneg
  refine lt_of_le_of_ne hnn ?_
  intro hz
  have hsq : (∫ y, (1 : ℝ) * 1 ∂volumeOf ω) = 0 := by
    simpa only [integral_const, smul_eq_mul, mul_one] using hz.symm
  have he : (fun _ : Y => (1 : ℝ)) = 0 :=
    zero_of_integral_square hw
      (show Continuous (fun _ : Y => (1 : ℝ)) from continuous_const) hsq
  exact (one_ne_zero : (1 : ℝ) ≠ 0)
    (congrFun he (Classical.choice (inferInstance : Nonempty Y)))

private lemma finite_volume {ω : Forms n Y} (hw : Kahler ω) :
    IsFiniteMeasure (volumeOf ω) := by
  refine ⟨lt_top_iff_ne_top.mpr ?_⟩
  intro he
  apply ne_of_gt (mass_positive hw)
  change (volumeOf ω univ).toReal = 0
  rw [he, ENNReal.toReal_top]

private lemma potential_integrable {ω : Forms n Y} (hw : Kahler ω)
    {u : Y → ℝ} (hu : Continuous u) : Integrable u (volumeOf ω) := by
  letI := finite_volume hw
  exact hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace u)

/-- The zero-mean representative of a potential modulo constants. -/
def centerPotential (ω : Forms n Y) (u : Y → ℝ) : Y → ℝ :=
  fun y => u y - ((volumeOf ω).real univ)⁻¹ * (∫ z, u z ∂volumeOf ω)

private lemma center_ddc (ω : Forms n Y) (u : Y → ℝ) :
    (ddc (centerPotential ω u) : Components n Y) = ddc u := by
  funext c z a b
  have hD : fderiv ℝ (centerPotential ω u ∘ c.param) = fderiv ℝ (u ∘ c.param) := by
    funext x
    let F := u ∘ c.param
    let k := ((volumeOf ω).real univ)⁻¹ * (∫ y, u y ∂volumeOf ω)
    change fderiv ℝ (fun p => F p - k) x = fderiv ℝ F x
    by_cases hd : DifferentiableAt ℝ F x
    · exact (hd.hasFDerivAt.sub_const k).fderiv
    · have hh : ¬ DifferentiableAt ℝ (fun p => F p - k) x := by
        intro h
        apply hd
        simpa only [sub_add_cancel] using h.add_const k
      rw [fderiv_zero_of_not_differentiableAt hh, fderiv_zero_of_not_differentiableAt hd]
  unfold ddc
  rw [hD]

private lemma centered_normalized {ω : Forms n Y} (hw : Kahler ω)
    {u : Y → ℝ} (hu : SmoothPotential (n := n) u) :
    SmoothPotential (n := n) (centerPotential ω u) ∧
      (∫ y, centerPotential ω u y ∂volumeOf ω) = 0 := by
  letI := finite_volume hw
  let a := ((volumeOf ω).real univ)⁻¹ * (∫ y, u y ∂volumeOf ω)
  constructor
  · refine ⟨?_,?_⟩
    · change Continuous (fun y => u y - a)
      exact hu.1.sub continuous_const
    · intro c
      change ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun z => (u ∘ c.param) z - a) c.dom
      exact (hu.2 c).sub contDiffOn_const
  · change (∫ y, u y - a ∂volumeOf ω) = 0
    rw [integral_sub (potential_integrable hw hu.1) (integrable_const a),
      integral_const, smul_eq_mul]
    change (∫ y, u y ∂volumeOf ω) - (volumeOf ω).real univ *
      (((volumeOf ω).real univ)⁻¹ * (∫ y, u y ∂volumeOf ω)) = 0
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (mass_positive hw)), one_mul, sub_self]

private lemma center_pullback (f : Bihol n Y) (ω : Forms n Y) (u : Y → ℝ)
    (hu : Continuous u) :
    centerPotential (pull f ω) (u ∘ f.e) = centerPotential ω u ∘ f.e := by
  funext y
  simp only [centerPotential, Function.comp_apply, mass_pullback, volumeIntegral f ω u hu]

private def centerLinear {W : Type*} [AddCommGroup W] [Module ℝ W]
    {ω : Forms n Y} (hw : Kahler ω) (F : W →ₗ[ℝ] (Y → ℝ))
    (hf : ∀ v, Continuous (F v)) : W →ₗ[ℝ] (Y → ℝ) where
  toFun v := centerPotential ω (F v)
  map_add' x y := by
    funext p
    simp only [map_add, centerPotential, Pi.add_apply,
      integral_add (potential_integrable hw (hf x)) (potential_integrable hw (hf y))]
    ring
  map_smul' r x := by
    funext p
    simp only [map_smul, centerPotential, Pi.smul_apply, RingHom.id_apply,
      smul_eq_mul, integral_const_mul]
    ring

private lemma pairing_comm (ω : Forms n Y) (u v : Y → ℝ) :
    orbitL2Pairing ω u v = orbitL2Pairing ω v u := by
  unfold orbitL2Pairing
  rw [show (fun y => u y * v y) = (fun y => v y * u y) from funext fun _ => mul_comm _ _]

private lemma pairing_add {ω : Forms n Y} (hw : Kahler ω) {u v w : Y → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hw' : Continuous w) :
    orbitL2Pairing ω (u+v) w = orbitL2Pairing ω u w + orbitL2Pairing ω v w := by
  simp only [orbitL2Pairing, Pi.add_apply, add_mul]
  rw [← mul_add]
  exact congrArg (fun t : ℝ => ((volumeOf ω).real univ)⁻¹ * t)
    (integral_add (potential_integrable hw (hu.mul hw'))
      (potential_integrable hw (hv.mul hw')))

private lemma pairing_smul (ω : Forms n Y) (r : ℝ) (u v : Y → ℝ) :
    orbitL2Pairing ω (r • u) v = r • orbitL2Pairing ω u v := by
  simp only [orbitL2Pairing, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  ring

private def tensorFrom {W : Type*} [AddCommGroup W] [Module ℝ W]
    {ω : Forms n Y} (hw : Kahler ω) (F : W →ₗ[ℝ] (Y → ℝ))
    (hf : ∀ v, Continuous (F v)) : W →ₗ[ℝ] W →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y => orbitL2Pairing ω (F x) (F y)
      map_add' := by
        intro y z
        rw [map_add, pairing_comm ω (F x) (F y + F z),
          pairing_add hw (hf y) (hf z) (hf x),
          pairing_comm ω (F y) (F x), pairing_comm ω (F z) (F x)]
      map_smul' := by
        intro r y
        change orbitL2Pairing ω (F x) (F (r • y)) = r • orbitL2Pairing ω (F x) (F y)
        rw [map_smul, pairing_comm ω (F x) (r • F y), pairing_smul,
          pairing_comm ω (F y) (F x)] }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change orbitL2Pairing ω (F (x+y)) (F z) =
      orbitL2Pairing ω (F x) (F z) + orbitL2Pairing ω (F y) (F z)
    rw [map_add]
    exact pairing_add hw (hf x) (hf y) (hf z)
  map_smul' r x := by
    apply LinearMap.ext
    intro y
    change orbitL2Pairing ω (F (r • x)) (F y) = r • orbitL2Pairing ω (F x) (F y)
    rw [map_smul]
    exact pairing_smul ω r _ _

/-- Differentiate a local lift of an arbitrary quotient curve. -/
private lemma form_velocity (A : HolAction P n Y) {ω : Forms n Y} (hw : Kahler ω)
    (R : P.RealForm (A.stabilizer ω)) (M : MomentMap A ω)
    (p : ℝ → G ⧸ A.stabilizer ω) (v : P.lie (A.stabilizer ω))
    (hp : QuotientVelocity R p v) :
    Velocity (fun t => formOrbit A ω (p t)) (ddc (M.dj R hw (p 0) v)) := by
  let K := A.stabilizer ω
  obtain ⟨a,c,X,hc,he,hv⟩ := hp
  have he' : p =ᶠ[𝓝 (0 : ℝ)] (fun t => project K (c t)) := by
    first | exact he | exact he.symm
  have hc0 : c 0 = a := by
    have h0 : a⁻¹ * c 0 = 1 := hc.start
    simpa only [mul_inv_cancel_left,mul_one] using congrArg (fun b => a*b) h0
  have hp0 : p 0 = project K a := by
    exact he'.eq_of_nhds.trans (congrArg (project K) hc0)
  have hv' : v = dProject R a X := by first | exact hv | exact hv.symm
  rw [hp0,hv',M.dj_project]
  intro d z hz b e
  have hd := M.orbit_velocity R hw hc (move (A.back a) d) z hz b e
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [he'] with t ht
  rw [ht,formOrbit_project]
  have h : A.orbit ω (c t) = pull (A.back a) (A.orbit ω (a⁻¹ * c t)) := by
    rw [← A.orbit_mul,mul_inv_cancel_left]
  exact congrArg (fun ρ : Forms n Y => ρ d z b e) h

/-- In an arbitrary translated frame, equality of the two-form variations
on the actual chart domains can be pulled back to the identity. The
stabilizer kernel then identifies the quotient tangent vectors. -/
private lemma form_differential_injective (A : HolAction P n Y) {ω : Forms n Y}
    (hw : Kahler ω) (R : P.RealForm (A.stabilizer ω)) (M : MomentMap A ω)
    (q : G ⧸ A.stabilizer ω) (v w : P.lie (A.stabilizer ω))
    (he : ∀ (c : Patch n Y) (z : Coord n), z ∈ c.dom → ∀ b d,
      ddc (M.dj R hw q v) c z b d = ddc (M.dj R hw q w) c z b d) : v = w := by
  let K := A.stabilizer ω
  obtain ⟨a,rfl⟩ : ∃ a : G, project K a = q := ⟨rep q,project_rep q⟩
  obtain ⟨X,rfl⟩ := dProject_surjective R a v
  obtain ⟨Z,rfl⟩ := dProject_surjective R a w
  let f := A.back a
  have h' (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (u v : Coord n) :
      ddc ((M.tangent R hw X ∘ f.e) ∘ (reverseBihol f).e) c z u v =
      ddc ((M.tangent R hw Z ∘ f.e) ∘ (reverseBihol f).e) c z u v := by
    have h := he (move (reverseBihol f) c) z hz u v
    rw [M.dj_project,M.dj_project] at h
    exact h
  have hcancel (u : Y → ℝ) : (u ∘ f.e) ∘ (reverseBihol f).e = u := by
    funext y
    exact congrArg u (f.e.apply_symm_apply y)
  have hF : A.dF ω X = A.dF ω Z := by
    funext c z u v
    by_cases hz : z ∈ c.dom
    · rw [M.dF_ddc R hw X c z hz u v, M.dF_ddc R hw Z c z hz u v]
      simpa only [hcancel] using h' c z hz u v
    · have hoff (U : E) : A.dF ω U c z u v = 0 := by
        apply (A.orbit_derivative hw (P.line U) c z u v).unique
        refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
        refine Eventually.of_forall ?_
        intro t
        let d := move (A.back (P.e.symm (t • U))) c
        change ω d z u v = 0
        have hd : ω d z = 0 := (hw.1 d).2.1 z hz
        exact congrArg (fun B : Bilinear n => B u v) hd
      exact (hoff X).trans (hoff Z).symm
  have hmem : X-Z ∈ P.lie (A.stabilizer ω) := by
    rw [← A.kernel hw]
    change A.dF ω (X-Z) = 0
    rw [map_sub,hF,sub_self]
  have hz := (dProject_zero R a _).mpr hmem
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

/-- The complete orbit geometry in the smooth-potential realization of
H₀ for an arbitrary reference Kähler form. J takes values in that class.
Its derivative acts on all quotient velocities. The comparison with the
cubical realization applies to every supplied singular representative. -/
def OrbitOnForms (A : HolAction P n Y) (ω : Forms n Y) (hw : Kahler ω)
    (R : P.RealForm (A.stabilizer ω)) (M : MomentMap A ω) : Prop :=
  let K := A.stabilizer ω
  let k := P.lie K
  let j := formOrbit A ω
  GeneratorEquations A ω M ∧ PotentialClass ω ω ∧
  ∃ (F : G → PotentialSpace ω ≃ PotentialSpace ω) (J : G ⧸ K → PotentialSpace ω),
  IsClassAction A ω F ∧
  (∀ q : G ⧸ K, (J q).val = j q) ∧
  (∀ (g : G) (q : G ⧸ K), J (left g q) = F g (J q)) ∧
  (∀ a : G, j (project K a) = A.orbit ω a) ∧
  (∀ q : G ⧸ K, Kahler (j q) ∧
    ∀ c : CubicalCocycle Y, Represents (j q) c ↔ Represents ω c) ∧
  (∀ (g : G) (q : G ⧸ K), j (left g q) = A.orbit (j q) g) ∧
  LinearMap.ker (A.dF ω) = k ∧
  ∃ (D : G ⧸ K → k →ₗ[ℝ] (Y → ℝ)) (m : G ⧸ K → k →ₗ[ℝ] k →ₗ[ℝ] ℝ),
    (∀ (q : G ⧸ K) (v : k), D q v = centerPotential (j q) (M.dj R hw q v)) ∧
    (∀ (q : G ⧸ K) (v : k), SmoothPotential (n := n) (D q v) ∧
      (∫ y, D q v y ∂volumeOf (j q)) = 0) ∧
    (∀ (a : G) (X : E) (c : Patch n Y) (z : Coord n), z ∈ c.dom →
      ∀ u v, ddc (D (project K a) (dProject R a X)) c z u v =
        A.dF ω X (move (A.back a) c) z u v) ∧
    (∀ q : G ⧸ K, Function.Injective (D q)) ∧
    (∀ q : G ⧸ K, Function.Injective (fun v : k => (ddc (D q v) : Components n Y))) ∧
    (∀ (p : ℝ → G ⧸ K) (v : k), QuotientVelocity R p v →
      Velocity (fun t => (J (p t)).val) (ddc (D (p 0) v))) ∧
    (∀ (q : G ⧸ K) (v w : k), m q v w = orbitL2Pairing (J q).val (D q v) (D q w)) ∧
    (∀ (q : G ⧸ K) (v w : k), m q v w =
      ((kahlerPowerMeasure (J q).val).real univ)⁻¹ *
        (∫ y, D q v y * D q w y ∂kahlerPowerMeasure (J q).val)) ∧
    (∀ (g : G) (U V : E), ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : E =>
      let a := g * P.e.symm z
      m (project K a) (dProject R a U) (dProject R a V))) ∧
    (∀ (q : G ⧸ K) (v w : k), m q v w = m q w v) ∧
    (∀ (q : G ⧸ K) (v : k), v ≠ 0 → 0 < m q v v) ∧
    IsInvariant R m ∧
    (∀ (η : Forms n Y) (h : H0 η ω),
      (∀ q : G ⧸ K, (A.j h q).val = j q) ∧
      (∀ (q : G ⧸ K) (v : k), D q v = M.dj R h.2.1 q v) ∧ m = M.metric R h) ∧
    ∀ g : G, Function.Bijective (fun ξ : k => dProject R g (P.axisMap K ξ)) ∧
      ∀ L : P.Exponential,
        (∀ ξ : k,
          let p := cartanPath K L g (P.axisMap K ξ)
          p 0 = project K g ∧ QuotientVelocity R p (dProject R g (P.axisMap K ξ)) ∧
            IsAffineGeodesic R m p) ∧
        ∀ v : k, ∃! ξ : k, QuotientVelocity R (cartanPath K L g (P.axisMap K ξ)) v

theorem orbit_on_forms (A : HolAction P n Y) (ω : Forms n Y) (hw : Kahler ω)
    (R : P.RealForm (A.stabilizer ω)) (M : MomentMap A ω) : OrbitOnForms A ω hw R M := by
  let K := A.stabilizer ω
  let k := P.lie K
  let j := formOrbit A ω
  have hj (a : G) : j (project K a) = A.orbit ω a := formOrbit_project A ω a
  have hfixed := orbit_has_potential A hw R M
  let F := classEquiv A ω hfixed
  let J : G ⧸ K → PotentialSpace ω := fun q => ⟨j q,hfixed (rep q)⟩
  have heq (g : G) (q : G ⧸ K) : j (left g q) = A.orbit (j q) g := by
    obtain ⟨a,rfl⟩ : ∃ a : G, project K a = q := ⟨rep q,project_rep q⟩
    rw [left_project]
    exact (hj (g * a)).trans ((A.orbit_mul ω g a).trans
      (congrArg (pull (A.back g)) (hj a).symm))
  have hclass (q : G ⧸ K) : Kahler (j q) ∧
      ∀ c : CubicalCocycle Y, Represents (j q) c ↔ Represents ω c :=
    orbit_preserves_periods A hw (rep q)
  have hu (q : G ⧸ K) (v : k) : SmoothPotential (n := n) (M.dj R hw q v) := by
    obtain ⟨a,rfl⟩ : ∃ a : G, project K a = q := ⟨rep q,project_rep q⟩
    obtain ⟨X,rfl⟩ := dProject_surjective R a v
    rw [M.dj_project]
    exact smooth_composed (A.back a) (M.tangent_smooth R hw X)
  let D : G ⧸ K → k →ₗ[ℝ] (Y → ℝ) := fun q =>
    centerLinear (hclass q).1 (M.dj R hw q) (fun v => (hu q v).1)
  have he (q : G ⧸ K) (v : k) : D q v = centerPotential (j q) (M.dj R hw q v) := rfl
  have hn (q : G ⧸ K) (v : k) : SmoothPotential (n := n) (D q v) ∧
      (∫ y, D q v y ∂volumeOf (j q)) = 0 :=
    centered_normalized (hclass q).1 (hu q v)
  have hdd (q : G ⧸ K) (v : k) :
      (ddc (D q v) : Components n Y) = ddc (M.dj R hw q v) :=
    center_ddc (j q) (M.dj R hw q v)
  have hform (q : G ⧸ K) : Function.Injective (fun v : k =>
      (ddc (D q v) : Components n Y)) := by
    intro v w h
    change (ddc (D q v) : Components n Y) = ddc (D q w) at h
    rw [hdd,hdd] at h
    apply form_differential_injective A hw R M q v w
    intro c z _ a b
    exact congrFun (congrFun (congrFun (congrFun h c) z) a) b
  have hvel (p : ℝ → G ⧸ K) (v : k) (hv : QuotientVelocity R p v) :
      Velocity (fun t => (J (p t)).val) (ddc (D (p 0) v)) := by
    rw [hdd]
    exact form_velocity A hw R M p v hv
  have hdetect (p : ℝ → G ⧸ K) (v w : k) (hv : QuotientVelocity R p v)
      (hw' : QuotientVelocity R p w) : v = w := by
    apply form_differential_injective A hw R M (p 0) v w
    intro c z hz a b
    have h := (hvel p v hv c z hz a b).unique (hvel p w hw' c z hz a b)
    rw [hdd,hdd] at h
    exact h
  have hinj (q : G ⧸ K) : Function.Injective (D q) := by
    intro v w h
    apply hform q
    exact congrArg (fun u : Y → ℝ => (ddc u : Components n Y)) h
  let m : G ⧸ K → k →ₗ[ℝ] k →ₗ[ℝ] ℝ := fun q =>
    tensorFrom (hclass q).1 (D q) (fun v => (hn q v).1.1)
  have hm (q : G ⧸ K) (v w : k) :
      m q v w = orbitL2Pairing (j q) (D q v) (D q w) := rfl
  have hp (q : G ⧸ K) (v : k) (hv : v ≠ 0) : 0 < m q v v := by
    rw [hm, orbitL2Pairing]
    refine mul_pos (inv_pos.mpr (mass_positive (hclass q).1)) ?_
    refine lt_of_le_of_ne (integral_nonneg (fun _ => mul_self_nonneg _)) ?_
    intro hz
    have hz' : D q v = 0 := zero_of_integral_square (hclass q).1 (hn q v).1.1 hz.symm
    exact hv (hinj q (hz'.trans (map_zero (D q)).symm))
  have translated (a : G) (U V : E) :
      m (project K a) (dProject R a U) (dProject R a V) =
      orbitL2Pairing ω (centerPotential ω (M.tangent R hw U))
        (centerPotential ω (M.tangent R hw V)) := by
    rw [hm, he, he, hj, M.dj_project, M.dj_project]
    have hU := M.tangent_smooth R hw U
    have hV := M.tangent_smooth R hw V
    change orbitL2Pairing (pull (A.back a) ω)
      (centerPotential (pull (A.back a) ω) (M.tangent R hw U ∘ (A.back a).e))
      (centerPotential (pull (A.back a) ω) (M.tangent R hw V ∘ (A.back a).e)) = _
    rw [center_pullback (A.back a) ω _ hU.1, center_pullback (A.back a) ω _ hV.1]
    exact pairing_pullback (A.back a) ω _ _ (centered_normalized hw hU).1.1
      (centered_normalized hw hV).1.1
  have hi : IsInvariant R m := by
    intro b q v w
    obtain ⟨a,rfl⟩ : ∃ a : G, project K a = q := ⟨rep q,project_rep q⟩
    obtain ⟨U,rfl⟩ := dProject_surjective R a v
    obtain ⟨V,rfl⟩ := dProject_surjective R a w
    rw [left_project, dLeft_project, dLeft_project, translated, translated]
  refine ⟨generator_equations A ω M,potentialClass_self hw,F,J,
    class_isometry A ω hfixed,fun _ => rfl,?_,hj,hclass,heq,A.kernel hw,
    D,m,he,hn,?_,hinj,hform,hvel,hm,?_,?_,?_,hp,hi,?_,?_⟩
  · intro g q
    apply Subtype.ext
    exact heq g q
  · intro a X c z hz u v
    rw [hdd, M.dj_project]
    exact (M.dF_ddc R hw X (move (A.back a) c) z hz u v).symm
  · intro q v w
    exact (hm q v w).trans (pairing_top_degree (j q) (D q v) (D q w))
  · intro g U V
    have hconst :
        (fun z : E => m (project K (g * P.e.symm z))
          (dProject R (g * P.e.symm z) U) (dProject R (g * P.e.symm z) V)) =
        (fun _ : E => orbitL2Pairing ω (centerPotential ω (M.tangent R hw U))
          (centerPotential ω (M.tangent R hw V))) := by
      funext z
      exact translated (g * P.e.symm z) U V
    exact Eq.mpr (congrArg (fun f : E → ℝ => ContDiff ℝ (↑(⊤ : ℕ∞)) f) hconst)
      contDiff_const
  · intro q v w
    rw [hm,hm]
    exact pairing_comm _ _ _
  · intro η h
    obtain ⟨_,_,_,_,_,hj₀,_,_,hu₀,_⟩ :=
      orbitPairingRadicalAndDescent P A (η := η) ⟨ω,h⟩ R M
    have hq (q : G ⧸ K) : (A.j h q).val = j q := by
      simpa only [project_rep, j, formOrbit] using hj₀ (rep q)
    have hd (q : G ⧸ K) (v : k) : D q v = M.dj R h.2.1 q v := by
      rw [he, ← hq]
      change centerPotential (A.j h q).val (M.dj R h.2.1 q v) = M.dj R h.2.1 q v
      funext y
      simp only [centerPotential, (hu₀ q v).2, mul_zero, sub_zero]
    refine ⟨hq,hd,?_⟩
    funext q
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    rw [hm, ← hq, hd, hd]
    exact (M.metric_apply R h q v w).symm
  · intro g
    have hb := axis_bijective R g
    refine ⟨hb,?_⟩
    intro L
    constructor
    · intro ξ
      have hz : lowerAtOrigin R m 0 = koszulAcceleration R m (P.axisMap K ξ) := by
        funext Z
        rw [koszul_killing R m hi ξ Z, pairingRate_axis_zero R m hi ξ ξ]
        simp [lowerAtOrigin]
      have hs := path_initial R L g (P.axisMap K ξ)
      exact ⟨hs.1,hs.2,path_geodesic R m hi hp L g (P.axisMap K ξ) hz⟩
    · intro v
      obtain ⟨ξ,hξ⟩ := hb.2 v
      change dProject R g (P.axisMap K ξ) = v at hξ
      refine ⟨ξ,?_,?_⟩
      · rw [← hξ]
        exact (path_initial R L g (P.axisMap K ξ)).2
      · intro ζ hζ
        apply hb.1
        exact (hdetect _ _ _ (path_initial R L g (P.axisMap K ζ)).2 hζ).trans hξ.symm

end InducedOrbit

open InducedOrbit

/-- The induced Mabuchi metric and the translated imaginary exponential
geodesics. The compact real form is taken at the actual stabilizer, and
M supplies the Hamiltonian action. The differential is injective both in
normalized potential coordinates and in the corresponding form components. -/
theorem inducedOrbitGeodesics
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [ConnectedSpace G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
    {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [ConnectedSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) (↑(⊤ : ℕ∞)) Y]
    (P : LieChart G E) (A : HolAction P n Y) :
    Nonempty P.Exponential ∧
    (∀ ω : Forms n Y, Kahler ω → PotentialClass ω ω) ∧
    (∀ B : Bilinear n, Orbit.density B = Real.sqrt |(Matrix.of fun i j : Fin n × Bool =>
      B (axis i) (Complex.I • axis j)).det|) ∧
    (∀ (η : Forms n Y) (g : G), IsMabuchiIsometry A η g) ∧
    (∀ (ω : Forms n Y) (hw : Kahler ω) (R : P.RealForm (A.stabilizer ω))
      (M : MomentMap A ω), OrbitOnForms A ω hw R M) ∧
    ∀ {η : Forms n Y} (ωY : MabuchiSpace η)
      (R : P.RealForm (A.stabilizer ωY.val)) (M : MomentMap A ωY.val),
    let ω := ωY.val
    let K := A.stabilizer ω
    let k := P.lie K
    let h := ωY.property
    let m := M.metric R h
    (∀ g : G, IsMabuchiIsometry A η g) ∧
    (∀ a : G, (A.j h (project K a)).val = A.orbit ω a) ∧
    (∀ (g : G) (q : G ⧸ K), A.j h (left g q) = pullAction A η g (A.j h q)) ∧
    LinearMap.ker (A.dF ω) = k ∧
    (∀ (L : P.Exponential) (X : E), A.dF ω X = 0 ↔ ∀ t : ℝ, L.exp (t • X) ∈ K) ∧
    A.SmoothDescent h ∧
    (∀ q : G ⧸ K, Function.Injective (M.dj R h.2.1 q)) ∧
    (∀ q : G ⧸ K, Function.Injective (fun v : k =>
      (ddc (M.dj R h.2.1 q v) : Components n Y))) ∧
    (∀ (q : G ⧸ K) (v : k), SmoothPotential (n := n) (M.dj R h.2.1 q v) ∧
      (∫ y, M.dj R h.2.1 q v y ∂volumeOf (A.j h q).val) = 0) ∧
    (∀ (p : ℝ → G ⧸ K) (v : k), QuotientVelocity R p v →
      Velocity (fun t => (A.j h (p t)).val) (ddc (M.dj R h.2.1 (p 0) v))) ∧
    (∀ (q : G ⧸ K) (v w : k), m q v w = orbitL2Pairing (A.j h q).val
      (M.dj R h.2.1 q v) (M.dj R h.2.1 q w)) ∧
    SmoothTensor R m ∧
    (∀ (q : G ⧸ K) (v w : k), m q v w = m q w v) ∧
    (∀ (q : G ⧸ K) (v : k), v ≠ 0 → 0 < m q v v) ∧
    IsInvariant R m ∧
    ∀ g : G,
      Function.Bijective (fun ξ : k => dProject R g (P.axisMap K ξ)) ∧
      ∀ L : P.Exponential,
        (∀ ξ : k,
          let p := cartanPath K L g (P.axisMap K ξ)
          p 0 = project K g ∧
          QuotientVelocity R p (dProject R g (P.axisMap K ξ)) ∧
          IsAffineGeodesic R m p) ∧
        ∀ v : k, ∃! ξ : k, QuotientVelocity R (cartanPath K L g (P.axisMap K ξ)) v := by
  refine ⟨exponential_nonempty P, fun _ hw => potentialClass_self hw,
    fun B => density_gram B, action_isometry A, orbit_on_forms A, ?_⟩
  intro η ωY R M
  dsimp only
  let h := ωY.property
  let K := A.stabilizer ωY.val
  let k := P.lie K
  let m := M.metric R h
  obtain ⟨_, hker, hflow, hnorm, _, hj, hdesc, _, htan, hdiff, _, _,
      hsm, hsym, hpos, hinv⟩ := orbitPairingRadicalAndDescent P A ωY R M
  have hpair (q : G ⧸ K) (v w : k) :
      m q v w = orbitL2Pairing (A.j h q).val (M.dj R h.2.1 q v)
        (M.dj R h.2.1 q w) := M.metric_apply R h q v w
  have hinj (q : G ⧸ K) : Function.Injective (M.dj R h.2.1 q) := by
    intro v w hvw
    by_contra hn
    have he : m q (v - w) (v - w) = m q v (v - w) - m q w (v - w) :=
      DFunLike.congr_fun (map_sub (m q) v w) (v - w)
    rw [hpair q v (v - w), hpair q w (v - w), hvw, sub_self] at he
    exact (ne_of_gt (hpos q (v - w) (sub_ne_zero.mpr hn))) he
  have detect (p : ℝ → G ⧸ K) (v w : k)
      (hv : QuotientVelocity R p v)
      (hw : Velocity (fun t => (A.j h (p t)).val)
        (ddc (M.dj R h.2.1 (p 0) w))) : v = w := by
    apply hinj (p 0)
    exact hnorm (fun t => (A.j h (p t)).val)
      (M.dj R h.2.1 (p 0) v) (M.dj R h.2.1 (p 0) w)
      (A.j h (p 0)).property (htan (p 0) v).1 (htan (p 0) w).1
      (htan (p 0) v).2 (htan (p 0) w).2 (hdiff p v hv) hw
  refine ⟨action_isometry A η, hj, ?_, hker, hflow, hdesc, hinj, ?_, htan,
    hdiff, hpair, hsm, hsym, hpos, hinv, ?_⟩
  · intro g q
    have he (a : G) : A.j h (left g (project K a)) =
        pullAction A η g (A.j h (project K a)) := by
      rw [left_project]
      apply Subtype.ext
      change (A.j h (project K (g * a))).val =
        pull (A.back g) (A.j h (project K a)).val
      exact (hj (g * a)).trans ((A.orbit_mul ωY.val g a).trans
        (congrArg (pull (A.back g)) (hj a).symm))
    simpa only [project_rep] using he (rep q)
  · intro q v w he
    obtain ⟨p, hp, _, hv⟩ := realize_velocity R q v
    subst q
    change (ddc (M.dj R h.2.1 (p 0) v) : Components n Y) =
      ddc (M.dj R h.2.1 (p 0) w) at he
    apply detect p v w hv
    rw [← he]
    exact hdiff p v hv
  · intro g
    have hbij := axis_bijective R g
    refine ⟨hbij, ?_⟩
    intro L
    constructor
    · intro ξ
      obtain ⟨_, _, _, hrep, hzero⟩ :=
        mabuchiKillingAccelerationAtOrigin P A ωY R M ξ
      rw [hzero] at hrep
      have hstart := path_initial R L g (P.axisMap K ξ)
      exact ⟨hstart.1, hstart.2,
        path_geodesic R m hinv hpos L g (P.axisMap K ξ) hrep⟩
    · intro v
      obtain ⟨ξ, hξ⟩ := hbij.2 v
      change dProject R g (P.axisMap K ξ) = v at hξ
      refine ⟨ξ, ?_, ?_⟩
      · rw [← hξ]
        exact (path_initial R L g (P.axisMap K ξ)).2
      · intro ζ hζ
        apply hbij.1
        have hv := (path_initial R L g (P.axisMap K ζ)).2
        have he := detect _ _ v hv (hdiff _ _ hζ)
        exact he.trans hξ.symm

end ComplexFiberBundle.Geometry.Mabuchi
end
