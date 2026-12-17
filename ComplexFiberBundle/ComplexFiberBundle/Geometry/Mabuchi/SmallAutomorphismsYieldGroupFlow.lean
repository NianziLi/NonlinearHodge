import ComplexFiberBundle.Geometry.Mabuchi.HolomorphicInteriorRealDerivativeBound
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Tactic.Linarith
import ComplexFiberBundle.Geometry.Mabuchi.ClosedAutomorphismSubgroupInDiff
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothLocalFlowInRealCoordinates
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.BumpFunction
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic

noncomputable section

open Filter Metric
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.Mabuchi

/-- Li–Sheng, proof of Lemma 5.26, line 2205. The interior estimate
upgrades uniform convergence of holomorphic coordinate maps to convergence
of every real coordinate derivative on a smaller set. The common radius
expresses the separation of the smaller set from the chart boundary. -/
theorem holomorphicUniformLimitRealDerivatives
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U K : Set E} {ρ : ℝ}
    {f : ℕ → E → E} {g : E → E}
    (hU : IsOpen U) (hρ : 0 < ρ)
    (hK : ∀ x ∈ K, closedBall x ρ ⊆ U)
    (hf : ∀ᶠ j in atTop, AnalyticOnNhd ℂ (f j) U)
    (hg : AnalyticOnNhd ℂ g U)
    (hlim : TendstoUniformlyOn f g atTop U) :
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
    ∀ m : ℕ, TendstoUniformlyOn (fun j => iteratedFDeriv ℝ m (f j))
      (iteratedFDeriv ℝ m g) atTop K := by
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  letI : IsScalarTower ℝ ℂ E :=
    ⟨fun r c v => by
      rw [Algebra.smul_def r c]
      exact mul_smul (algebraMap ℝ ℂ r) c v⟩
  intro m
  rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
  intro ε hε
  have hC : 0 < ((m : ℝ) / ρ) ^ m := by
    cases m with
    | zero => simp
    | succ n =>
      exact pow_pos (div_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hρ) _
  let δ : ℝ := (ε / 2) / (((m : ℝ) / ρ) ^ m)
  have hδ : 0 < δ := div_pos (half_pos hε) hC
  filter_upwards [hf, hlim δ hδ] with j hj hdist
  intro x hx
  have hxU := hK x hx (mem_closedBall_self hρ.le)
  have hbound : ∀ y ∈ closedBall x ρ, ‖(g - f j) y‖ ≤ δ := by
    intro y hy
    rw [Pi.sub_apply, ← dist_eq_norm]
    have hy' : dist (g y) (f j y) < δ := by
      simpa only [dist_comm] using hdist y (hK x hx hy)
    exact hy'.le
  have hsub : AnalyticOnNhd ℂ (g - f j) U :=
    fun y hy => (hg y hy).sub (hj y hy)
  have heq : iteratedFDeriv ℝ m (g - f j) x =
      iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m (f j) x := by
    letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
    have ha : ContDiffAt ℂ m g x := (hg x hxU).contDiffAt
    have hb : ContDiffAt ℂ m (f j) x := (hj x hxU).contDiffAt
    have hc : ContDiffAt ℂ m (g - f j) x := (hsub x hxU).contDiffAt
    rw [← hc.restrictScalars_iteratedFDeriv (𝕜 := ℝ),
      ← ha.restrictScalars_iteratedFDeriv (𝕜 := ℝ),
      ← hb.restrictScalars_iteratedFDeriv (𝕜 := ℝ)]
    simp only [Function.comp_apply, iteratedFDeriv_sub_apply ha hb] <;> rfl
  have hest : ‖iteratedFDeriv ℝ m (g - f j) x‖ ≤
      δ * ((m : ℝ) / ρ) ^ m := by
    by_cases hm : m = 0
    · subst m
      simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using
        hbound x (mem_closedBall_self hρ.le)
    · exact holomorphicInteriorRealDerivativeBound hU hsub hρ hδ.le
        (hK x hx) hbound (Nat.one_le_iff_ne_zero.mpr hm)
  have hd : dist (iteratedFDeriv ℝ m g x) (iteratedFDeriv ℝ m (f j) x) < ε := by
    rw [dist_eq_norm, ← heq]
    refine lt_of_le_of_lt hest ?_
    dsimp only [δ]
    rw [div_mul_cancel₀ _ hC.ne']
    exact half_lt_self hε
  simpa only [dist_comm] using hd

end ComplexFiberBundle.Geometry.Mabuchi

end


noncomputable section

open Filter Metric TopologicalSpace
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.Mabuchi

/-- A moving secant of a strictly differentiable coordinate change has the
expected limit after division by the scale of the displacement. -/
private theorem rescaledSecantLimit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a v : E} {p q : ℕ → E} {r : ℕ → ℂ} {τ : E → E} {D : E →L[ℂ] E}
    (hτ : HasStrictFDerivAt τ D a)
    (hp : Tendsto p atTop (𝓝 a)) (hr : ∀ n, r n ≠ 0)
    (hzero : Tendsto r atTop (𝓝 0))
    (hv : Tendsto (fun n => (r n)⁻¹ • (q n - p n)) atTop (𝓝 v)) :
    Tendsto q atTop (𝓝 a) ∧
      Tendsto (fun n => (r n)⁻¹ • (τ (q n) - τ (p n))) atTop (𝓝 (D v)) := by
  have hq : Tendsto q atTop (𝓝 a) := by
    have h := (hzero.smul hv).add hp
    rw [zero_smul, zero_add] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change r n • ((r n)⁻¹ • (q n - p n)) + p n = q n
    rw [smul_smul, mul_inv_cancel₀ (hr n), one_smul, sub_add_cancel]
  refine ⟨hq, ?_⟩
  have hsmall : Asymptotics.IsLittleO (𝓝 (a, a))
      (fun z : E × E => τ z.1 - τ z.2 - D (z.1 - z.2))
      (fun z : E × E => z.1 - z.2) := hτ.isLittleO
  have hpair : Tendsto (fun n => (q n, p n)) atTop (𝓝 (a, a)) :=
    hq.prodMk_nhds hp
  let C : ℝ := ‖v‖ + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  have hb : ∀ᶠ n in atTop, ‖(r n)⁻¹ • (q n - p n)‖ < C :=
    hv.norm.eventually (gt_mem_nhds (lt_add_one _))
  have herr : Tendsto (fun n => (r n)⁻¹ •
      (τ (q n) - τ (p n) - D (q n - p n))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ := div_pos hε hC
    filter_upwards [hpair.eventually (hsmall.bound hδ), hb] with n hn hnB
    change ‖τ (q n) - τ (p n) - D (q n - p n)‖ ≤ ε / C * ‖q n - p n‖ at hn
    rw [dist_zero_right, norm_smul]
    calc
      _ ≤ ‖(r n)⁻¹‖ * (ε / C * ‖q n - p n‖) :=
        mul_le_mul_of_nonneg_left hn (norm_nonneg _)
      _ = ε / C * ‖(r n)⁻¹ • (q n - p n)‖ := by
        rw [norm_smul, mul_left_comm]
      _ < ε / C * C := mul_lt_mul_of_pos_left hnB hδ
      _ = ε := div_mul_cancel₀ _ hC.ne'
  have hsum := herr.add (D.continuous.continuousAt.tendsto.comp hv)
  rw [zero_add] at hsum
  refine hsum.congr' (Eventually.of_forall fun n => ?_)
  change (r n)⁻¹ • (τ (q n) - τ (p n) - D (q n - p n)) +
    D ((r n)⁻¹ • (q n - p n)) = (r n)⁻¹ • (τ (q n) - τ (p n))
  rw [map_smul, ← smul_add, sub_add_cancel]

/-- Compactness converts a test along all converging sequences of moving
base points into a uniform eventual assertion. -/
private theorem compactEventuallyOfSequences
    {A : Type*} [TopologicalSpace A] [FirstCountableTopology A]
    {K : Set A} (hK : IsCompact K) {P : ℕ → A → Prop}
    (h : ∀ (j : ℕ → ℕ), Tendsto j atTop atTop →
      ∀ (u : ℕ → A), (∀ n, u n ∈ K) →
      ∀ x ∈ K, Tendsto u atTop (𝓝 x) → ∀ᶠ n in atTop, P (j n) (u n)) :
    ∀ᶠ j in atTop, ∀ x ∈ K, P j x := by
  classical
  by_contra he
  rw [eventually_atTop] at he
  push Not at he
  choose j hj u hu hbad using he
  obtain ⟨x, hx, φ, hφ, hux⟩ := hK.tendsto_subseq hu
  have hj' : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  have hh := h (j ∘ φ) (hj'.comp hφ.tendsto_atTop) (u ∘ φ)
    (fun n => hu (φ n)) x hx hux
  obtain ⟨n, hn⟩ := hh.exists
  exact hbad (φ n) hn

/-- Li–Sheng, proof of Lemma 5.26, line 2205. On a compact chart overlap,
write `p` for the original coordinates and `q j` for the coordinates of
the displaced points. The normalized differences transform by the tangent
map of the holomorphic coordinate change. The proof also gives eventual
containment in its domain, including when the compact set is empty. -/
theorem rescaledHolomorphicTransition
    {A E : Type*} [TopologicalSpace A] [FirstCountableTopology A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {K : Set A} {U : Set E} {p V : A → E} {q : ℕ → A → E}
    {τ : E → E} {r : ℕ → ℝ}
    (hK : IsCompact K) (hU : IsOpen U) (hp : ContinuousOn p K)
    (hpU : Set.MapsTo p K U) (hV : ContinuousOn V K)
    (hτ : AnalyticOnNhd ℂ τ U)
    (hr : ∀ j, 0 < r j) (hzero : Tendsto r atTop (𝓝 0))
    (hlim : TendstoUniformlyOn
      (fun j x => (r j : ℂ)⁻¹ • (q j x - p x)) V atTop K) :
    (∀ᶠ j in atTop, Set.MapsTo (q j) K U) ∧
    TendstoUniformlyOn (fun j x => (r j : ℂ)⁻¹ • (τ (q j x) - τ (p x)))
      (fun x => fderiv ℂ τ (p x) (V x)) atTop K := by
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hr0 : Tendsto (fun j => (r j : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hzero)
  rw [Metric.tendstoUniformlyOn_iff] at hlim
  have hboth : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x ∈ K,
      q j x ∈ U ∧ dist (fderiv ℂ τ (p x) (V x))
        ((r j : ℂ)⁻¹ • (τ (q j x) - τ (p x))) < ε := by
    intro ε hε
    apply compactEventuallyOfSequences hK
    intro j hj u hu x hx hux
    have huK : Tendsto u atTop (𝓝[K] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨hux, Eventually.of_forall hu⟩
    have hpu : Tendsto (fun n => p (u n)) atTop (𝓝 (p x)) :=
      (hp x hx).tendsto.comp huK
    have hvu : Tendsto (fun n => V (u n)) atTop (𝓝 (V x)) :=
      (hV x hx).tendsto.comp huK
    have hd : Tendsto (fun n => (r (j n) : ℂ)⁻¹ • (q (j n) (u n) - p (u n)))
        atTop (𝓝 (V x)) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      filter_upwards [hj.eventually (hlim (δ / 2) (half_pos hδ)),
        (Metric.tendsto_nhds.mp hvu) (δ / 2) (half_pos hδ)] with n hn hn'
      have hd' : dist ((r (j n) : ℂ)⁻¹ • (q (j n) (u n) - p (u n)))
          (V (u n)) < δ / 2 := by
        simpa only [dist_comm] using hn (u n) (hu n)
      exact lt_of_le_of_lt (dist_triangle _ (V (u n)) _)
        ((add_lt_add hd' hn').trans_eq (add_halves δ))
    have ha := hτ (p x) (hpU hx)
    have hs : HasStrictFDerivAt τ (fderiv ℂ τ (p x)) (p x) :=
      ha.hasStrictFDerivAt
    obtain ⟨hq, ht⟩ := rescaledSecantLimit
      (q := fun n => q (j n) (u n)) (r := fun n => (r (j n) : ℂ))
      hs hpu (fun n => Complex.ofReal_ne_zero.mpr (hr (j n)).ne')
      (hr0.comp hj) hd
    have hev : Continuous (fun z : (E →L[ℂ] E) × E => z.1 z.2) := by
      fun_prop
    have hD : Tendsto (fun n => fderiv ℂ τ (p (u n)) (V (u n)))
        atTop (𝓝 (fderiv ℂ τ (p x) (V x))) :=
      (hev.tendsto (fderiv ℂ τ (p x), V x)).comp
        ((ha.fderiv.continuousAt.tendsto.comp hpu).prodMk_nhds hvu)
    have hdlim := hD.dist ht
    rw [dist_self] at hdlim
    exact (hq.eventually (hU.mem_nhds (hpU hx))).and
      (hdlim.eventually (gt_mem_nhds hε))
  constructor
  · filter_upwards [hboth 1 one_pos] with j hj
    exact fun x hx => (hj x hx).1
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hboth ε hε] with j hj
    intro x hx
    simpa only [dist_comm] using (hj x hx).2

end ComplexFiberBundle.Geometry.Mabuchi

end


noncomputable section

open Filter Metric
open scoped Topology

namespace ComplexFiberBundle.Geometry.Mabuchi

/-- Uniform convergence on a finite family of sets preserves nonvanishing
when some member of the family attains norm one at each sufficiently late
index. The maximizing chart and point may both depend on the index. -/
theorem nonzeroNormalizedChartLimit
    {ι A E : Type*} [Finite ι] [NormedAddCommGroup E]
    {K : ι → Set A} {F : ι → ℕ → A → E} {V : ι → A → E}
    (hunit : ∀ᶠ j in atTop, ∃ i, ∃ x ∈ K i, ‖F i j x‖ = 1)
    (hlim : ∀ i, TendstoUniformlyOn (F i) (V i) atTop (K i)) :
    ∃ i, ∃ x ∈ K i, V i x ≠ 0 := by
  classical
  by_contra hzero
  push Not at hzero
  have hall : ∀ᶠ j in atTop, ∀ i, ∀ x ∈ K i, ‖F i j x‖ < 1 := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hlim i) 1 one_pos]
      with j hj
    intro x hx
    simpa only [hzero i x hx, dist_zero_left, dist_zero_right] using hj x hx
  obtain ⟨j, hj, hsmall⟩ := (hunit.and hall).exists
  obtain ⟨i, x, hx, he⟩ := hj
  exact (ne_of_lt (hsmall i x hx)) he

/-- Li–Sheng, proof of Lemma 5.26, line 2205. A finite compact chart
cover gives an intrinsic choice of a common positive scale for the sequence
once the charts have been fixed. Take the largest coordinate displacement
on the cover. This avoids choosing distances between different components.
The scale tends to zero and the normalized displacements attain norm one,
so every simultaneous uniform subsequential limit is nonzero somewhere. -/
theorem finiteChartDisplacementScale
    {ι A E : Type*} [Finite ι] [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (z : ι → A → E) (K U : ι → Set A) (g : ℕ → A → A)
    (hK : ∀ i, IsCompact (K i))
    (hcover : ∀ x : A, ∃ i, x ∈ K i)
    (hsub : ∀ i, K i ⊆ U i)
    (hz : ∀ i, ContinuousOn (z i) (U i))
    (hinj : ∀ i, Set.InjOn (z i) (U i))
    (hg : ∀ j, Continuous (g j)) (hne : ∀ j, g j ≠ id)
    (hmaps : ∀ i, ∀ᶠ j in atTop, Set.MapsTo (g j) (K i) (U i))
    (hlim : ∀ i, TendstoUniformlyOn (fun j x => z i (g j x)) (z i) atTop (K i)) :
    ∃ r : ℕ → ℝ, (∀ j, 0 < r j) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ᶠ j in atTop,
        (∀ i, ∀ x ∈ K i, ‖(r j : ℂ)⁻¹ • (z i (g j x) - z i x)‖ ≤ 1) ∧
        ∃ i, ∃ x ∈ K i, ‖(r j : ℂ)⁻¹ • (z i (g j x) - z i x)‖ = 1) ∧
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ V : ι → A → E,
        (∀ i, TendstoUniformlyOn
          (fun j x => (r (φ j) : ℂ)⁻¹ • (z i (g (φ j) x) - z i x))
          (V i) atTop (K i)) → ∃ i, ∃ x ∈ K i, V i x ≠ 0 := by
  classical
  let d (j : ℕ) (i : ι) (x : A) : ℝ := ‖z i (g j x) - z i x‖
  let S (j : ℕ) : Set ℝ := ⋃ i, d j i '' K i
  let P (j : ℕ) (a : ℝ) : Prop :=
    0 < a ∧ a ∈ S j ∧ ∀ b ∈ S j, b ≤ a
  have hmem (j : ℕ) (i : ι) (x : A) (hx : x ∈ K i) : d j i x ∈ S j :=
    Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩
  have hmaps' : ∀ᶠ j in atTop, ∀ i, Set.MapsTo (g j) (K i) (U i) :=
    eventually_all.mpr hmaps
  have hex : ∀ᶠ j in atTop, ∃ a, P j a := by
    filter_upwards [hmaps'] with j hj
    have hc : IsCompact (S j) := by
      apply isCompact_iUnion
      intro i
      apply (hK i).image_of_continuousOn
      exact (((hz i).comp (hg j).continuousOn (hj i)).sub
        ((hz i).mono (hsub i))).norm
    have hmoved : ∃ x, g j x ≠ x := by
      by_contra h
      push Not at h
      exact hne j (funext h)
    obtain ⟨x, hx⟩ := hmoved
    obtain ⟨i, hi⟩ := hcover x
    have hd : 0 < d j i x := by
      apply norm_pos_iff.mpr
      apply sub_ne_zero.mpr
      exact fun he => hx (hinj i (hj i hi) (hsub i hi) he)
    obtain ⟨a, ha, hmax⟩ := hc.exists_isMaxOn ⟨_, hmem j i x hi⟩ continuousOn_id
    have hb : ∀ b ∈ S j, b ≤ a := fun _ h => hmax h
    exact ⟨a, hd.trans_le (hb _ (hmem j i x hi)), ha, hb⟩
  let r (j : ℕ) : ℝ := if h : ∃ a, P j a then h.choose else 1
  have hr : ∀ j, 0 < r j := by
    intro j
    dsimp only [r]
    split
    · rename_i h
      exact h.choose_spec.1
    · exact one_pos
  have hbest : ∀ᶠ j in atTop, P j (r j) := by
    filter_upwards [hex] with j hj
    dsimp only [r]
    rw [dif_pos hj]
    exact hj.choose_spec
  have hr0 : Tendsto r atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hall : ∀ᶠ j in atTop, ∀ i, ∀ x ∈ K i, d j i x < ε := by
      refine eventually_all.mpr fun i => ?_
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hlim i) ε hε] with j hj
      intro x hx
      have hd : dist (z i (g j x)) (z i x) < ε := by
        simpa only [dist_comm] using hj x hx
      rw [dist_eq_norm] at hd
      exact hd
    filter_upwards [hbest, hall] with j hj hsmall
    obtain ⟨i, x, hx, he⟩ := Set.mem_iUnion.mp hj.2.1
    rw [Real.dist_eq, sub_zero, abs_of_pos (hr j), ← he]
    exact hsmall i x hx
  have hnorm (j : ℕ) (i : ι) (x : A) :
      ‖(r j : ℂ)⁻¹ • (z i (g j x) - z i x)‖ = (r j)⁻¹ * d j i x := by
    simp only [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hr j), d]
  have hnormalized : ∀ᶠ j in atTop,
      (∀ i, ∀ x ∈ K i, ‖(r j : ℂ)⁻¹ • (z i (g j x) - z i x)‖ ≤ 1) ∧
      ∃ i, ∃ x ∈ K i, ‖(r j : ℂ)⁻¹ • (z i (g j x) - z i x)‖ = 1 := by
    filter_upwards [hbest] with j hj
    constructor
    · intro i x hx
      rw [hnorm]
      calc
        _ ≤ (r j)⁻¹ * r j := mul_le_mul_of_nonneg_left
          (hj.2.2 _ (hmem j i x hx)) (inv_nonneg.mpr (hr j).le)
        _ = 1 := inv_mul_cancel₀ (hr j).ne'
    · obtain ⟨i, x, hx, he⟩ := Set.mem_iUnion.mp hj.2.1
      refine ⟨i, x, hx, ?_⟩
      rw [hnorm, he, inv_mul_cancel₀ (hr j).ne']
  refine ⟨r, hr, hr0, hnormalized, ?_⟩
  intro φ hφ V hV
  apply nonzeroNormalizedChartLimit
    (F := fun i j x => (r (φ j) : ℂ)⁻¹ • (z i (g (φ j) x) - z i x))
    _ hV
  filter_upwards [hφ.tendsto_atTop.eventually hnormalized] with j hj
  exact hj.2

end ComplexFiberBundle.Geometry.Mabuchi

end


noncomputable section

open Filter Metric TopologicalSpace
open scoped Topology

namespace ComplexFiberBundle.Geometry.Mabuchi

/-- Li–Sheng, proof of Lemma 5.26, line 2205. A bound on normalized
coordinate displacements on a finite compact cover gives a bound on every
compact subset of another chart. In particular the latter compact set may
be larger than the member of the cover used for normalization. Compactness
of the unit ball and the moving secant limit give the comparison on each
overlap without a choice of Riemannian metric. -/
theorem uniformRescaledChartBound
    {ι A E : Type*} [Finite ι] [TopologicalSpace A]
    [FirstCountableTopology A] [T2Space A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {z : ι → A → E} {σ : ι → E → A} {K U : ι → Set A}
    {g : ℕ → A → A} {r : ℕ → ℝ} {w : A → E} {L : Set A}
    (hK : ∀ i, IsCompact (K i))
    (hcover : ∀ x : A, ∃ i, x ∈ K i)
    (hsub : ∀ i, K i ⊆ U i)
    (hz : ∀ i, ContinuousOn (z i) (U i))
    (hleft : ∀ i, Set.LeftInvOn (σ i) (z i) (U i))
    (hmaps : ∀ i, ∀ᶠ j in atTop, Set.MapsTo (g j) (K i) (U i))
    (hr : ∀ j, 0 < r j) (hr0 : Tendsto r atTop (𝓝 0))
    (hbound : ∀ᶠ j in atTop, ∀ i, ∀ x ∈ K i,
      ‖(r j : ℂ)⁻¹ • (z i (g j x) - z i x)‖ ≤ 1)
    (hL : IsCompact L)
    (hchange : ∀ i, ∀ x ∈ K i ∩ L, AnalyticAt ℂ (w ∘ σ i) (z i x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ x ∈ L,
      ‖(r j : ℂ)⁻¹ • (w (g j x) - w x)‖ ≤ C := by
  classical
  letI : ProperSpace E := FiniteDimensional.proper ℂ E
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hrc : Tendsto (fun j => (r j : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hr0)
  have hlocal (i : ι) : ∃ C : ℝ, ∀ᶠ j in atTop, ∀ x ∈ K i ∩ L,
      ‖(r j : ℂ)⁻¹ • (w (g j x) - w x)‖ ≤ C := by
    by_contra hneg
    simp only [eventually_atTop] at hneg
    push Not at hneg
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hmaps i).and hbound)
    choose j hj u hu hlarge using fun n : ℕ => hneg (n : ℝ) (max N n)
    have hjN (n : ℕ) : N ≤ j n := (le_max_left N n).trans (hj n)
    have hjtop : Tendsto j atTop atTop :=
      tendsto_atTop_mono (fun n => (le_max_right N n).trans (hj n)) tendsto_id
    let d (n : ℕ) := (r (j n) : ℂ)⁻¹ •
      (z i (g (j n) (u n)) - z i (u n))
    have hd (n : ℕ) : d n ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall, dist_zero_right]
      exact (hN (j n) (hjN n)).2 i (u n) (hu n).1
    have hcompact : IsCompact (K i ∩ L) := (hK i).inter_right hL.isClosed
    obtain ⟨x, hx, φ, hφ, hux⟩ := hcompact.tendsto_subseq hu
    have hdφ : ∀ n, (d ∘ φ) n ∈ closedBall (0 : E) 1 := fun n => hd (φ n)
    obtain ⟨v, _, ψ, hψ, hdv⟩ :=
      (isCompact_closedBall (0 : E) 1).tendsto_subseq hdφ
    let k := φ ∘ ψ
    have hk : StrictMono k := hφ.comp hψ
    have huk : Tendsto (u ∘ k) atTop (𝓝[U i] x) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨hux.comp hψ.tendsto_atTop,
        Eventually.of_forall fun n => hsub i (hu (k n)).1⟩
    have hp : Tendsto (fun n => z i (u (k n))) atTop (𝓝 (z i x)) :=
      (hz i x (hsub i hx.1)).tendsto.comp huk
    let D := fderiv ℂ (w ∘ σ i) (z i x)
    have hs : HasStrictFDerivAt (w ∘ σ i) D (z i x) :=
      (hchange i x hx).hasStrictFDerivAt
    obtain ⟨_, ht⟩ := rescaledSecantLimit
      (p := fun n => z i (u (k n)))
      (q := fun n => z i (g (j (k n)) (u (k n))))
      (r := fun n => (r (j (k n)) : ℂ)) (v := v)
      hs hp (fun n => Complex.ofReal_ne_zero.mpr (hr (j (k n))).ne')
      (hrc.comp (hjtop.comp hk.tendsto_atTop)) hdv
    have hw : Tendsto (fun n => (r (j (k n)) : ℂ)⁻¹ •
        (w (g (j (k n)) (u (k n))) - w (u (k n)))) atTop (𝓝 (D v)) := by
      refine ht.congr' (Eventually.of_forall fun n => ?_)
      have hsrc := hsub i (hu (k n)).1
      have htgt := (hN (j (k n)) (hjN (k n))).1 (hu (k n)).1
      simp only [Function.comp_apply, hleft i hsrc, hleft i htgt]
    obtain ⟨M, hM⟩ := exists_nat_gt (‖D v‖ + 1)
    have hsmall := hw.norm.eventually (gt_mem_nhds (lt_add_one ‖D v‖))
    obtain ⟨n, hn, hkn⟩ :=
      (hsmall.and (hk.tendsto_atTop.eventually (eventually_ge_atTop M))).exists
    have hcast : (M : ℝ) ≤ (k n : ℝ) := Nat.cast_le.mpr hkn
    exact (not_lt_of_ge (hM.le.trans hcast)) ((hlarge (k n)).trans hn)
  choose C hC using hlocal
  obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
  refine ⟨max B 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  filter_upwards [eventually_all.mpr hC] with j hj
  intro x hx
  obtain ⟨i, hi⟩ := hcover x
  exact (hj i x ⟨hi, hx⟩).trans
    ((hB (Set.mem_range_self i)).trans (le_max_left _ _))

/-- On a compact coordinate ball with a uniform interior margin, the
first derivative estimate gives the equicontinuity needed for Ascoli.
Discarding an initial segment allows the coordinate maps to be defined
and bounded on the larger domain only eventually. -/
private theorem holomorphicBallSubsequence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {a : E} {R ρ M : ℝ} {U : Set E}
    {f : ℕ → E → E}
    (hU : IsOpen U) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hmargin : ∀ x ∈ closedBall a R, closedBall x ρ ⊆ U)
    (hf : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (f n) U ∧ ∀ x ∈ U, ‖f n x‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ V : E → E,
      ContinuousOn V (closedBall a R) ∧
      TendstoUniformlyOn (fun n => f (φ n)) V atTop (closedBall a R) := by
  classical
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  letI : IsScalarTower ℝ ℂ E :=
    ⟨fun r c v => by
      rw [Algebra.smul_def r c]
      exact mul_smul (algebraMap ℝ ℂ r) c v⟩
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  letI : ProperSpace E := FiniteDimensional.proper ℂ E
  let K := closedBall a R
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp (isCompact_closedBall a R)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hf
  have htail (n : ℕ) := hN (N + n) (Nat.le_add_right N n)
  have hsub : K ⊆ U := fun x hx => hmargin x hx (mem_closedBall_self hρ.le)
  have hdiff (n : ℕ) (x : E) (hx : x ∈ K) : DifferentiableAt ℝ (f (N + n)) x :=
    ((htail n).1 x (hsub hx)).differentiableAt.restrictScalars ℝ
  let C : ℝ := M * (((1 : ℕ) : ℝ) / ρ) ^ (1 : ℕ)
  have hderiv (n : ℕ) (x : E) (hx : x ∈ K) :
      ‖fderiv ℝ (f (N + n)) x‖ ≤ C := by
    have h := holomorphicInteriorRealDerivativeBound hU (htail n).1 hρ hM
      (hmargin x hx) (fun y hy => (htail n).2 y (hmargin x hx hy))
      (m := 1) le_rfl
    simpa only [norm_iteratedFDeriv_one, C] using h
  have hlip (n : ℕ) (x y : ↥K) :
      dist (f (N + n) x.val) (f (N + n) y.val) ≤ C * dist x y := by
    change dist (f (N + n) x.val) (f (N + n) y.val) ≤ C * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_closedBall a R).norm_image_sub_le_of_norm_fderiv_le
      (hdiff n) (hderiv n) y.property x.property
  have hcont (n : ℕ) : Continuous (fun x : ↥K => f (N + n) x.val) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (hdiff n x.val x.property).continuousAt.comp continuous_subtype_val.continuousAt
  let b (n : ℕ) : BoundedContinuousFunction ↥K E :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x : ↥K => f (N + n) x.val, hcont n⟩
  let A : Set (BoundedContinuousFunction ↥K E) := Set.range b
  have hequi : Equicontinuous ((↑) : ↥A → ↥K → E) := by
    refine equicontinuous_of_continuity_modulus (fun t : ℝ => C * t) ?_ _ ?_
    · have ht : Tendsto (fun t : ℝ => C * t) (𝓝 0) (𝓝 (C * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      simpa only [mul_zero] using ht
    · rintro x y ⟨g, hg⟩
      obtain ⟨n, rfl⟩ := hg
      exact hlip n x y
  have hc : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : E) M)
      (isCompact_closedBall _ _) A ?_ hequi
    intro g x hg
    obtain ⟨n, rfl⟩ := hg
    rw [mem_closedBall, dist_zero_right]
    exact (htail n).2 x.val (hsub x.property)
  have hbc (n : ℕ) : b n ∈ closure A := subset_closure (Set.mem_range_self n)
  obtain ⟨v, _, ψ, hψ, hv⟩ := hc.tendsto_subseq hbc
  let V (x : E) : E := if hx : x ∈ K then v ⟨x, hx⟩ else 0
  have hV (x : E) (hx : x ∈ K) : V x = v ⟨x, hx⟩ := by
    simp only [V, dif_pos hx]
  refine ⟨fun n => N + ψ n, ?_, V, ?_, ?_⟩
  · intro i j hij
    have h := hψ hij
    change N + ψ i < N + ψ j
    omega
  · change ContinuousOn V K
    rw [continuousOn_iff_continuous_restrict]
    have he : K.domRestrict V = (fun x : ↥K => v x) := by
      funext x
      exact hV x.val x.property
    rw [he]
    exact v.continuous
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hv ε hε] with n hn
    intro x hx
    have hd : dist (b (ψ n) ⟨x, hx⟩) (v ⟨x, hx⟩) ≤ dist (b (ψ n)) v :=
      BoundedContinuousFunction.dist_coe_le_dist (⟨x, hx⟩ : ↥K)
    have ht : dist (f (N + ψ n) x) (v ⟨x, hx⟩) < ε := hd.trans_lt hn
    rw [hV x hx]
    simpa only [dist_comm] using ht

/-- Li–Sheng, proof of Lemma 5.26, line 2205. Apply the interior
estimate and Arzelà–Ascoli successively on a finite family of smaller
coordinate balls. Each extraction preserves all earlier uniform limits. -/
theorem finiteHolomorphicChartSubsequence
    {ι E : Type*} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {a : ι → E} {R ρ M : ι → ℝ} {U : ι → Set E}
    {f : ι → ℕ → E → E}
    (hU : ∀ i, IsOpen (U i)) (hρ : ∀ i, 0 < ρ i) (hM : ∀ i, 0 ≤ M i)
    (hmargin : ∀ i, ∀ x ∈ closedBall (a i) (R i), closedBall x (ρ i) ⊆ U i)
    (hf : ∀ i, ∀ᶠ n in atTop,
      AnalyticOnNhd ℂ (f i n) (U i) ∧ ∀ x ∈ U i, ‖f i n x‖ ≤ M i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ V : ι → E → E, ∀ i,
      ContinuousOn (V i) (closedBall (a i) (R i)) ∧
      TendstoUniformlyOn (fun n => f i (φ n)) (V i) atTop (closedBall (a i) (R i)) := by
  classical
  letI := Fintype.ofFinite ι
  let K (i : ι) := closedBall (a i) (R i)
  have hex (s : Finset ι) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ s,
      ∃ v : E → E, ContinuousOn v (K i) ∧
        TendstoUniformlyOn (fun n => f i (φ n)) v atTop (K i) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨id, strictMono_id, fun i hi => (Finset.notMem_empty i hi).elim⟩
    | @insert i s _ ih =>
      obtain ⟨φ, hφ, hold⟩ := ih
      obtain ⟨ψ, hψ, v, hv, hlim⟩ := holomorphicBallSubsequence
        (f := fun n => f i (φ n)) (hU i) (hρ i) (hM i) (hmargin i)
        (hφ.tendsto_atTop.eventually (hf i))
      refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with hki | hks
      · subst k
        exact ⟨v, hv, hlim⟩
      · obtain ⟨w, hw, hconv⟩ := hold k hks
        refine ⟨w, hw, ?_⟩
        rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
        intro ε hε
        exact hψ.tendsto_atTop.eventually (hconv ε hε)
  obtain ⟨φ, hφ, hall⟩ := hex Finset.univ
  choose V hV using fun i => hall i (Finset.mem_univ i)
  exact ⟨φ, hφ, V, hV⟩

end ComplexFiberBundle.Geometry.Mabuchi

end

noncomputable section

open Filter Metric TopologicalSpace
open scoped Topology

namespace ComplexFiberBundle.Geometry.Mabuchi

set_option maxHeartbeats 2700000

/-- Li–Sheng, proof of Lemma 5.26, line 2205. On a finite cover by
compact coordinate balls, normalize the displacements on the covering
balls and apply Ascoli using bounds on larger concentric balls. The
resulting common subsequence has a nonzero coordinate limit. -/
theorem existsNormalizedChartLimits
    {ι A E : Type*} [Finite ι] [TopologicalSpace A]
    [FirstCountableTopology A] [T2Space A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (e : ι → OpenPartialHomeomorph A E) (a : ι → E) (R : ι → ℝ)
    (g : ℕ → A → A)
    (hR : ∀ i, 0 < R i)
    (hinside : ∀ i, closedBall (a i) (3 * R i) ⊆ (e i).target)
    (hcover : ∀ x : A, ∃ i, x ∈ (e i).symm '' closedBall (a i) (R i))
    (hchange : ∀ i k, ∀ x ∈ (e i).source, x ∈ (e k).source →
      AnalyticAt ℂ (fun y => e k ((e i).symm y)) (e i x))
    (hg : ∀ j, Continuous (g j)) (hne : ∀ j, g j ≠ id)
    (hhol : ∀ i j, ∀ x ∈ (e i).source, g j x ∈ (e i).source →
      AnalyticAt ℂ (fun y => e i (g j ((e i).symm y))) (e i x))
    (hmaps : ∀ i, ∀ L : Set A, IsCompact L → L ⊆ (e i).source →
      ∀ᶠ j in atTop, Set.MapsTo (g j) L (e i).source)
    (hlim : ∀ i, ∀ L : Set A, IsCompact L → L ⊆ (e i).source →
      TendstoUniformlyOn (fun j x => e i (g j x)) (fun x => e i x) atTop L) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ r : ℕ → ℝ,
      (∀ j, 0 < r j) ∧ Tendsto r atTop (𝓝 0) ∧
      ∃ V : ι → A → E,
        (∃ i, ∃ x ∈ (e i).symm '' closedBall (a i) (R i), V i x ≠ 0) ∧
        ∀ i, ContinuousOn (V i) ((e i).symm '' closedBall (a i) (R i)) ∧
          TendstoUniformlyOn
            (fun j x => (r j : ℂ)⁻¹ • (e i (g (φ j) x) - e i x))
            (V i) atTop ((e i).symm '' closedBall (a i) (R i)) := by
  classical
  letI : ProperSpace E := FiniteDimensional.proper ℂ E
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let K (i : ι) := (e i).symm '' closedBall (a i) (R i)
  let L (i : ι) := (e i).symm '' closedBall (a i) (3 * R i)
  let U (i : ι) := ball (a i) (3 * R i)
  have hsmall (i : ι) : closedBall (a i) (R i) ⊆ (e i).target := by
    apply Set.Subset.trans _ (hinside i)
    exact closedBall_subset_closedBall (by linarith [hR i])
  have hK (i : ι) : IsCompact (K i) :=
    (isCompact_closedBall (a i) (R i)).image_of_continuousOn
      ((e i).symm.continuousOn.mono (hsmall i))
  have hL (i : ι) : IsCompact (L i) :=
    (isCompact_closedBall (a i) (3 * R i)).image_of_continuousOn
      ((e i).symm.continuousOn.mono (hinside i))
  have hKs (i : ι) : K i ⊆ (e i).source := by
    rintro _ ⟨y, hy, rfl⟩
    exact (e i).map_target (hsmall i hy)
  have hLs (i : ι) : L i ⊆ (e i).source := by
    rintro _ ⟨y, hy, rfl⟩
    exact (e i).map_target (hinside i hy)
  have hKm (i : ι) : Set.MapsTo (fun x => e i x) (K i)
      (closedBall (a i) (R i)) := by
    rintro _ ⟨y, hy, rfl⟩
    change e i ((e i).symm y) ∈ closedBall (a i) (R i)
    rw [(e i).right_inv (hsmall i hy)]
    exact hy
  have hmapK (i : ι) := hmaps i (K i) (hK i) (hKs i)
  obtain ⟨s, hs, hs0, hunit, hnonzero⟩ := finiteChartDisplacementScale
    (fun i x => e i x) K (fun i => (e i).source) g hK hcover hKs
    (fun i => (e i).continuousOn) (fun i => (e i).injOn) hg hne hmapK
    (fun i => hlim i (K i) (hK i) (hKs i))
  have hb (k : ι) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ x ∈ L k,
      ‖(s j : ℂ)⁻¹ • (e k (g j x) - e k x)‖ ≤ C := by
    refine uniformRescaledChartBound
      (z := fun i x => e i x) (σ := fun i y => (e i).symm y)
      (U := fun i => (e i).source) (w := fun x => e k x)
      hK hcover hKs (fun i => (e i).continuousOn)
      (fun i _ hx => (e i).left_inv hx) hmapK hs hs0
      (hunit.mono fun _ hj => hj.1) (hL k) ?_
    intro i x hx
    exact hchange i k x (hKs i hx.1) (hLs k hx.2)
  choose M hM hbound using hb
  let F (i : ι) (j : ℕ) (y : E) :=
    (s j : ℂ)⁻¹ • (e i (g j ((e i).symm y)) - y)
  have hmargin (i : ι) (x : E) (hx : x ∈ closedBall (a i) (R i)) :
      closedBall x (R i) ⊆ U i := by
    intro y hy
    apply mem_ball.mpr
    have hx' := mem_closedBall.mp hx
    have hy' := mem_closedBall.mp hy
    linarith [dist_triangle y x (a i), hR i]
  have hF (i : ι) : ∀ᶠ j in atTop, AnalyticOnNhd ℂ (F i j) (U i) ∧
      ∀ y ∈ U i, ‖F i j y‖ ≤ M i := by
    filter_upwards [hmaps i (L i) (hL i) (hLs i), hbound i] with j hj hjb
    have hyL (y : E) (hy : y ∈ U i) : (e i).symm y ∈ L i :=
      ⟨y, ball_subset_closedBall hy, rfl⟩
    have hyt (y : E) (hy : y ∈ U i) : y ∈ (e i).target :=
      hinside i (ball_subset_closedBall hy)
    constructor
    · intro y hy
      have ha := hhol i j ((e i).symm y) (hLs i (hyL y hy)) (hj (hyL y hy))
      rw [(e i).right_inv (hyt y hy)] at ha
      have hc : AnalyticAt ℂ (fun _ : E => (s j : ℂ)⁻¹) y := analyticAt_const
      exact hc.smul (ha.sub analyticAt_id)
    · intro y hy
      have h := hjb ((e i).symm y) (hyL y hy)
      rw [(e i).right_inv (hyt y hy)] at h
      exact h
  obtain ⟨φ, hφ, W, hW⟩ := finiteHolomorphicChartSubsequence
    (a := a) (R := R) (ρ := R) (M := M) (U := U) (f := F)
    (fun _ => isOpen_ball) hR (fun i => (hM i).le) hmargin hF
  let V (i : ι) (x : A) := W i (e i x)
  have hconv (i : ι) : TendstoUniformlyOn
      (fun j x => (s (φ j) : ℂ)⁻¹ • (e i (g (φ j) x) - e i x))
      (V i) atTop (K i) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hW i).2 ε hε] with j hj
    intro x hx
    have h := hj (e i x) (hKm i hx)
    simpa only [F, V, (e i).left_inv (hKs i hx)] using h
  refine ⟨φ, hφ, s ∘ φ, fun j => hs (φ j), hs0.comp hφ.tendsto_atTop,
    V, hnonzero φ hφ V hconv, ?_⟩
  intro i
  exact ⟨(hW i).1.comp ((e i).continuousOn.mono (hKs i)) (hKm i), hconv i⟩

end ComplexFiberBundle.Geometry.Mabuchi

end


noncomputable section

open Filter Metric TopologicalSpace
open scoped Topology

namespace ComplexFiberBundle.Geometry.Mabuchi

set_option maxHeartbeats 2700000

/-- The coordinate velocity determined by the chosen subsequence and scale.
Only its values in the source of the chart will be used. -/
def chartVelocity {A E : Type*} [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℕ → A → A) (r : ℕ → ℝ) (e : OpenPartialHomeomorph A E) (x : A) : E :=
  limUnder atTop (fun j => (r j : ℂ)⁻¹ • (e (g j x) - e x))

/-- Uniform convergence identifies the coordinate velocity pointwise,
including at the points witnessing nonvanishing on the finite cover. -/
theorem chartVelocity_eq_of_uniformLimit
    {A E : Type*} [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℕ → A → A} {r : ℕ → ℝ} {e : OpenPartialHomeomorph A E}
    {K : Set A} {V : A → E}
    (h : TendstoUniformlyOn
      (fun j x => (r j : ℂ)⁻¹ • (e (g j x) - e x)) V atTop K)
    (x : A) (hx : x ∈ K) : chartVelocity g r e x = V x := by
  have ht : Tendsto (fun j => (r j : ℂ)⁻¹ • (e (g j x) - e x))
      atTop (𝓝 (V x)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with j hj
    simpa only [dist_comm] using hj x hx
  exact ht.limUnder_eq

/-- On a compact overlap the normalized limit in the second chart is
obtained by applying the derivative of the transition map. -/
theorem normalizedChartLimitOnOverlap
    {A E : Type*} [TopologicalSpace A] [FirstCountableTopology A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {e w : OpenPartialHomeomorph A E} {K : Set A}
    {g : ℕ → A → A} {r : ℕ → ℝ} {V : A → E}
    (hK : IsCompact K) (he : K ⊆ e.source) (hw : K ⊆ w.source)
    (hchange : ∀ x ∈ e.source, x ∈ w.source →
      AnalyticAt ℂ (fun y => w (e.symm y)) (e x))
    (hr : ∀ j, 0 < r j) (hr0 : Tendsto r atTop (𝓝 0))
    (hmaps : ∀ᶠ j in atTop, Set.MapsTo (g j) K e.source)
    (hV : ContinuousOn V K)
    (hlim : TendstoUniformlyOn
      (fun j x => (r j : ℂ)⁻¹ • (e (g j x) - e x)) V atTop K) :
    (∀ᶠ j in atTop, Set.MapsTo (g j) K w.source) ∧
    TendstoUniformlyOn
      (fun j x => (r j : ℂ)⁻¹ • (w (g j x) - w x))
      (fun x => fderiv ℂ (fun y => w (e.symm y)) (e x) (V x)) atTop K := by
  let U := (e.symm.trans w).source
  have hU : IsOpen U := (e.symm.trans w).open_source
  have hmem : Set.MapsTo (fun x => e x) K U := by
    intro x hx
    change e x ∈ e.target ∩ e.symm ⁻¹' w.source
    refine ⟨e.map_source (he hx), ?_⟩
    change e.symm (e x) ∈ w.source
    rw [e.left_inv (he hx)]
    exact hw hx
  have ha : AnalyticOnNhd ℂ (fun y => w (e.symm y)) U := by
    intro y hy
    change y ∈ e.target ∩ e.symm ⁻¹' w.source at hy
    have h := hchange (e.symm y) (e.map_target hy.1) hy.2
    rw [e.right_inv hy.1] at h
    exact h
  obtain ⟨hinto, htrans⟩ := rescaledHolomorphicTransition
    (p := fun x => e x) (q := fun j x => e (g j x))
    (τ := fun y => w (e.symm y)) hK hU (e.continuousOn.mono he)
    hmem hV ha hr hr0 hlim
  constructor
  · filter_upwards [hmaps, hinto] with j hj hi
    intro x hx
    have hy := hi hx
    change e (g j x) ∈ e.target ∩ e.symm ⁻¹' w.source at hy
    have h : e.symm (e (g j x)) ∈ w.source := hy.2
    rw [e.left_inv (hj hx)] at h
    exact h
  · rw [Metric.tendstoUniformlyOn_iff] at htrans ⊢
    intro ε hε
    filter_upwards [hmaps, htrans ε hε] with j hj ht
    intro x hx
    simpa only [e.left_inv (hj hx), e.left_inv (he hx)] using ht x hx

/-- Li–Sheng, proof of Lemma 5.26, line 2205. The common subsequence
on the finite compact cover determines a limit in every compatible chart.
Intersecting the test compact set with each member of the cover permits
uniform convergence even across the boundaries of the covering sets.
The same argument gives eventual containment in the new chart. -/
theorem normalizedChartLimitsOnCompacts
    {ι A E : Type*} [Finite ι] [TopologicalSpace A]
    [FirstCountableTopology A] [T2Space A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {e : ι → OpenPartialHomeomorph A E} {K : ι → Set A}
    {g : ℕ → A → A} {r : ℕ → ℝ} {V : ι → A → E}
    (hK : ∀ i, IsCompact (K i)) (hsub : ∀ i, K i ⊆ (e i).source)
    (hcover : ∀ x : A, ∃ i, x ∈ K i)
    (hr : ∀ j, 0 < r j) (hr0 : Tendsto r atTop (𝓝 0))
    (hmaps : ∀ i, ∀ᶠ j in atTop, Set.MapsTo (g j) (K i) (e i).source)
    (hV : ∀ i, ContinuousOn (V i) (K i) ∧
      TendstoUniformlyOn
        (fun j x => (r j : ℂ)⁻¹ • (e i (g j x) - e i x)) (V i) atTop (K i))
    (w : OpenPartialHomeomorph A E)
    (hchange : ∀ i, ∀ x ∈ (e i).source, x ∈ w.source →
      AnalyticAt ℂ (fun y => w ((e i).symm y)) (e i x))
    (L : Set A) (hL : IsCompact L) (hw : L ⊆ w.source) :
    (∀ᶠ j in atTop, Set.MapsTo (g j) L w.source) ∧
    TendstoUniformlyOn
      (fun j x => (r j : ℂ)⁻¹ • (w (g j x) - w x))
      (chartVelocity g r w) atTop L := by
  let D (i : ι) (x : A) :=
    fderiv ℂ (fun y => w ((e i).symm y)) (e i x) (V i x)
  have hpiece (i : ι) :
      (∀ᶠ j in atTop, Set.MapsTo (g j) (K i ∩ L) w.source) ∧
      TendstoUniformlyOn
        (fun j x => (r j : ℂ)⁻¹ • (w (g j x) - w x))
        (D i) atTop (K i ∩ L) := by
    refine normalizedChartLimitOnOverlap (e := e i) (w := w) (V := V i)
      ((hK i).inter_right hL.isClosed) (fun _ hx => hsub i hx.1)
      (fun _ hx => hw hx.2) (hchange i) hr hr0 ?_
      ((hV i).1.mono Set.inter_subset_left) ?_
    · filter_upwards [hmaps i] with j hj
      intro x hx
      exact hj hx.1
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hV i).2 ε hε] with j hj
      intro x hx
      exact hj x hx.1
  constructor
  · have hall : ∀ᶠ j in atTop, ∀ i, Set.MapsTo (g j) (K i ∩ L) w.source :=
      eventually_all.mpr fun i => (hpiece i).1
    filter_upwards [hall] with j hj
    intro x hx
    obtain ⟨i, hi⟩ := hcover x
    exact hj i ⟨hi, hx⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hall : ∀ᶠ j in atTop, ∀ i, ∀ x ∈ K i ∩ L,
        dist (D i x) ((r j : ℂ)⁻¹ • (w (g j x) - w x)) < ε := by
      refine eventually_all.mpr fun i => ?_
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hpiece i).2 ε hε] with j hj
      intro x hx
      simpa only [dist_comm] using hj x hx
    filter_upwards [hall] with j hj
    intro x hx
    obtain ⟨i, hi⟩ := hcover x
    have hxi : x ∈ K i ∩ L := ⟨hi, hx⟩
    have heq : chartVelocity g r w x = D i x :=
      chartVelocity_eq_of_uniformLimit (e := w) (g := g) (r := r)
        (hpiece i).2 x hxi
    rw [heq]
    simpa only [dist_comm] using hj i x hxi

end ComplexFiberBundle.Geometry.Mabuchi

end


noncomputable section

open Filter Metric TopologicalSpace
open scoped Topology Manifold

namespace ComplexFiberBundle.Geometry.Mabuchi

set_option maxHeartbeats 2700000

/-- Li–Sheng, proof of Lemma 5.26, line 2205. Choose a finite cover by
coordinate balls whose concentric triples remain inside their charts.
The same subsequence and positive scales then work on every compact set
in every compatible chart. The last identity identifies the components
with the tangent transition of the velocity in the chart at the point. -/
theorem existsNonzeroChartVelocity
    {A E : Type*} [TopologicalSpace A] [CompactSpace A]
    [FirstCountableTopology A] [T2Space A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [ChartedSpace E A] (g : ℕ → A → A)
    (hchange : ∀ p q : A, ∀ x ∈ (chartAt E p).source,
      x ∈ (chartAt E q).source →
      AnalyticAt ℂ (fun y => chartAt E q ((chartAt E p).symm y)) (chartAt E p x))
    (hg : ∀ j, Continuous (g j)) (hne : ∀ j, g j ≠ id)
    (hhol : ∀ (p : A) (j : ℕ), ∀ x ∈ (chartAt E p).source,
      g j x ∈ (chartAt E p).source →
      AnalyticAt ℂ (fun y => chartAt E p (g j ((chartAt E p).symm y)))
        (chartAt E p x))
    (hmaps : ∀ (p : A) (L : Set A), IsCompact L → L ⊆ (chartAt E p).source →
      ∀ᶠ j in atTop, Set.MapsTo (g j) L (chartAt E p).source)
    (hlim : ∀ (p : A) (L : Set A), IsCompact L → L ⊆ (chartAt E p).source →
      TendstoUniformlyOn (fun j x => chartAt E p (g j x))
        (fun x => chartAt E p x) atTop L) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ r : ℕ → ℝ,
      (∀ j, 0 < r j) ∧ Tendsto r atTop (𝓝 0) ∧
      (∃ x : A, chartVelocity (g ∘ φ) r (chartAt E x) x ≠ 0) ∧
      ∀ w : OpenPartialHomeomorph A E,
        (∀ p : A, ∀ x ∈ (chartAt E p).source, x ∈ w.source →
          AnalyticAt ℂ (fun y => w ((chartAt E p).symm y)) (chartAt E p x)) →
        (∀ L : Set A, IsCompact L → L ⊆ w.source →
          (∀ᶠ j in atTop, Set.MapsTo (g (φ j)) L w.source) ∧
          TendstoUniformlyOn
            (fun j x => (r j : ℂ)⁻¹ • (w (g (φ j) x) - w x))
            (chartVelocity (g ∘ φ) r w) atTop L) ∧
        ∀ x ∈ w.source, chartVelocity (g ∘ φ) r w x =
          fderiv ℂ (fun y => w ((chartAt E x).symm y)) (chartAt E x x)
            (chartVelocity (g ∘ φ) r (chartAt E x) x) := by
  classical
  letI : ProperSpace E := FiniteDimensional.proper ℂ E
  let a (p : A) := chartAt E p p
  have hradius (p : A) : ∃ R : ℝ, 0 < R ∧
      closedBall (a p) (3 * R) ⊆ (chartAt E p).target := by
    have ht : (chartAt E p).target ∈ 𝓝 (a p) :=
      (chartAt E p).open_target.mem_nhds
        ((chartAt E p).map_source (mem_chart_source E p))
    obtain ⟨δ, hδ, hδt⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
    refine ⟨δ / 3, by linarith, ?_⟩
    rw [show 3 * (δ / 3) = δ by linarith]
    exact hδt
  choose R hR hinside using hradius
  let B (p : A) := (chartAt E p).source ∩ (chartAt E p) ⁻¹' ball (a p) (R p)
  have hB (p : A) : IsOpen (B p) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact inter_mem ((chartAt E p).open_source.mem_nhds hx.1)
      ((chartAt E p).continuousAt hx.1 (isOpen_ball.mem_nhds hx.2))
  have hcov : (Set.univ : Set A) ⊆ ⋃ p, B p := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, mem_chart_source E x, mem_ball_self (hR x)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover B hB hcov
  let e (i : ↥s) := chartAt E i.val
  let K (i : ↥s) := (e i).symm '' closedBall (a i.val) (R i.val)
  have hsmall (i : ↥s) : closedBall (a i.val) (R i.val) ⊆ (e i).target := by
    apply Set.Subset.trans _ (hinside i.val)
    exact closedBall_subset_closedBall (by linarith [hR i.val])
  have hK (i : ↥s) : IsCompact (K i) :=
    (isCompact_closedBall (a i.val) (R i.val)).image_of_continuousOn
      ((e i).symm.continuousOn.mono (hsmall i))
  have hsub (i : ↥s) : K i ⊆ (e i).source := by
    rintro _ ⟨y, hy, rfl⟩
    exact (e i).map_target (hsmall i hy)
  have hcover (x : A) : ∃ i : ↥s, x ∈ K i := by
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
    obtain ⟨hps, hx⟩ := Set.mem_iUnion.mp hp
    exact ⟨⟨p, hps⟩, chartAt E p x, ball_subset_closedBall hx.2,
      (chartAt E p).left_inv hx.1⟩
  obtain ⟨φ, hφ, r, hr, hr0, V, hnz, hV⟩ :=
    existsNormalizedChartLimits e (fun i => a i.val) (fun i => R i.val) g
      (fun i => hR i.val) (fun i => hinside i.val) hcover
      (fun i k => hchange i.val k.val) hg hne
      (fun i => hhol i.val) (fun i => hmaps i.val) (fun i => hlim i.val)
  have hmapK (i : ↥s) : ∀ᶠ j in atTop, Set.MapsTo ((g ∘ φ) j) (K i) (e i).source :=
    hφ.tendsto_atTop.eventually (hmaps i.val (K i) (hK i) (hsub i))
  have hconv (w : OpenPartialHomeomorph A E)
      (hw : ∀ p : A, ∀ x ∈ (chartAt E p).source, x ∈ w.source →
        AnalyticAt ℂ (fun y => w ((chartAt E p).symm y)) (chartAt E p x))
      (L : Set A) (hL : IsCompact L) (hLw : L ⊆ w.source) :
      (∀ᶠ j in atTop, Set.MapsTo (g (φ j)) L w.source) ∧
      TendstoUniformlyOn
        (fun j x => (r j : ℂ)⁻¹ • (w (g (φ j) x) - w x))
        (chartVelocity (g ∘ φ) r w) atTop L := by
    exact normalizedChartLimitsOnCompacts (e := e) (K := K) (g := g ∘ φ)
      (V := V) hK hsub hcover hr hr0 hmapK hV w (fun i => hw i.val) L hL hLw
  have htransition (w : OpenPartialHomeomorph A E)
      (hw : ∀ p : A, ∀ x ∈ (chartAt E p).source, x ∈ w.source →
        AnalyticAt ℂ (fun y => w ((chartAt E p).symm y)) (chartAt E p x))
      (x : A) (hx : x ∈ w.source) :
      chartVelocity (g ∘ φ) r w x =
        fderiv ℂ (fun y => w ((chartAt E x).symm y)) (chartAt E x x)
          (chartVelocity (g ∘ φ) r (chartAt E x) x) := by
    have he : ({x} : Set A) ⊆ (chartAt E x).source :=
      Set.singleton_subset_iff.mpr (mem_chart_source E x)
    have hwx : ({x} : Set A) ⊆ w.source := Set.singleton_subset_iff.mpr hx
    have hbase := hconv (chartAt E x) (fun p => hchange p x) {x}
      isCompact_singleton he
    have ht := normalizedChartLimitOnOverlap (e := chartAt E x) (w := w)
      (g := g ∘ φ) (r := r) (V := chartVelocity (g ∘ φ) r (chartAt E x))
      isCompact_singleton he hwx (hw x) hr hr0 hbase.1
      (continuousOn_singleton (chartVelocity (g ∘ φ) r (chartAt E x)) x) hbase.2
    exact chartVelocity_eq_of_uniformLimit (g := g ∘ φ) (r := r) (e := w)
      ht.2 x (Set.mem_singleton x)
  refine ⟨φ, hφ, r, hr, hr0, ?_, fun w hw => ⟨hconv w hw, htransition w hw⟩⟩
  obtain ⟨i, x, hx, hneV⟩ := hnz
  refine ⟨x, fun hzero => hneV ?_⟩
  have heq := chartVelocity_eq_of_uniformLimit (g := g ∘ φ) (r := r)
    (e := e i) (V := V i) (hV i).2 x hx
  have ht := htransition (e i) (fun p => hchange p i.val) x (hsub i hx)
  rw [hzero, map_zero] at ht
  exact heq.symm.trans ht

end ComplexFiberBundle.Geometry.Mabuchi

end


noncomputable section

open Filter Metric
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.Mabuchi

set_option maxHeartbeats 2700000

/-- The first complex derivative estimate follows from the real estimate
by restriction of scalars. -/
private theorem analyticComplexDerivativeBound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {U : Set E} {f : E → F} {a : E} {ρ M : ℝ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hB : closedBall a ρ ⊆ U)
    (hb : ∀ x ∈ closedBall a ρ, ‖f x‖ ≤ M) :
    ‖fderiv ℂ f a‖ ≤ M * (1 / ρ) := by
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  letI : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  letI : IsScalarTower ℝ ℂ E :=
    ⟨fun r c v => by
      rw [Algebra.smul_def r c]
      exact mul_smul (algebraMap ℝ ℂ r) c v⟩
  letI : IsScalarTower ℝ ℂ F :=
    ⟨fun r c v => by
      rw [Algebra.smul_def r c]
      exact mul_smul (algebraMap ℝ ℂ r) c v⟩
  have h := holomorphicInteriorRealDerivativeBound hU hf hρ hM hB hb
    (m := 1) le_rfl
  have hreal : ‖fderiv ℝ f a‖ ≤ M * (1 / ρ) := by
    simpa only [norm_iteratedFDeriv_one, Nat.cast_one, pow_one] using h
  have hd := (hf a (hB (mem_closedBall_self hρ.le))).differentiableAt
  have he : fderiv ℝ f a = (fderiv ℂ f a).restrictScalars ℝ :=
    (hd.hasFDerivAt.restrictScalars ℝ).fderiv
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hM (div_nonneg zero_le_one hρ.le)) fun v => ?_
  have hv := ((fderiv ℝ f a).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hreal (norm_nonneg v))
  rw [he] at hv
  exact hv

/-- Restriction to complex lines gives the interior estimate under the
complex differentiability convention used for manifold automorphisms. -/
theorem complexInteriorFirstDerivativeBound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {U : Set E} {f : E → F} {a : E} {ρ M : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hB : closedBall a ρ ⊆ U)
    (hb : ∀ x ∈ closedBall a ρ, ‖f x‖ ≤ M) :
    ‖fderiv ℂ f a‖ ≤ M * (1 / ρ) := by
  letI : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hM (div_nonneg zero_le_one hρ.le)) fun v => ?_
  by_cases hv : v = 0
  · simp only [hv, map_zero, norm_zero, mul_zero, le_refl]
  have hvp := norm_pos_iff.mpr hv
  let L : ℂ → E := fun z => a + z • v
  let W := L ⁻¹' U
  have hL : Differentiable ℂ L := by
    intro z
    exact (((hasDerivAt_id' z).smul_const v).const_add a).differentiableAt
  have hW : IsOpen W := hU.preimage hL.continuous
  have hline : DifferentiableOn ℂ (f ∘ L) W :=
    hf.comp hL.differentiableOn (fun _ hz => hz)
  have hsmall : Set.MapsTo L (closedBall 0 (ρ / ‖v‖)) (closedBall a ρ) := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    change dist (a + z • v) a ≤ ρ
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
    exact (le_div_iff₀ hvp).mp hz
  have hbound := analyticComplexDerivativeBound hW
    (hline.analyticOnNhd hW) (div_pos hρ hvp) hM
    (a := (0 : ℂ)) (fun _ hz => hB (hsmall hz))
    (fun z hz => hb (L z) (hsmall hz))
  have hzero : L 0 = a := by simp only [L, zero_smul, add_zero]
  have hda : HasFDerivAt f (fderiv ℂ f a) (L 0) := by
    rw [hzero]
    exact (hf.differentiableAt (hU.mem_nhds
      (hB (mem_closedBall_self hρ.le)))).hasFDerivAt
  have hdL : HasDerivAt L v 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add a
  have hd : HasDerivAt (f ∘ L) (fderiv ℂ f a v) 0 :=
    hda.comp_hasDerivAt _ hdL
  have he : fderiv ℂ (f ∘ L) 0 1 = fderiv ℂ f a v := hd.deriv
  calc
    ‖fderiv ℂ f a v‖ = ‖fderiv ℂ (f ∘ L) 0 1‖ := by rw [he]
    _ ≤ ‖fderiv ℂ (f ∘ L) 0‖ * ‖(1 : ℂ)‖ :=
      (fderiv ℂ (f ∘ L) 0).le_opNorm _
    _ ≤ M * (1 / (ρ / ‖v‖)) := by
      rw [norm_one, mul_one]
      exact hbound
    _ = M * (1 / ρ) * ‖v‖ := by
      rw [one_div, inv_div]
      simp only [one_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc,
        mul_one, one_mul]

/-- Uniform convergence on an open neighborhood makes both the derivatives
and the Lipschitz constants of pairwise differences Cauchy on an interior
ball. The second estimate permits passage to the derivative of the limit. -/
private theorem complexUniformCauchyOnBall
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {U : Set E} {x : E} {R : ℝ} {f : ℕ → E → F} {g : E → F}
    (hU : IsOpen U) (hR : 0 < R)
    (hmargin : ∀ y ∈ closedBall x R, closedBall y R ⊆ U)
    (hf : ∀ᶠ n in atTop, DifferentiableOn ℂ (f n) U)
    (hlim : TendstoUniformlyOn f g atTop U)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ∀ y ∈ closedBall x R,
      ‖fderiv ℂ (f i) y - fderiv ℂ (f j) y‖ ≤ ε ∧
      ‖(f i y - f j y) - (f i x - f j x)‖ ≤ ε * ‖y - x‖ := by
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  letI : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  letI : IsScalarTower ℝ ℂ E :=
    ⟨fun r c v => by
      rw [Algebra.smul_def r c]
      exact mul_smul (algebraMap ℝ ℂ r) c v⟩
  letI : IsScalarTower ℝ ℂ F :=
    ⟨fun r c v => by
      rw [Algebra.smul_def r c]
      exact mul_smul (algebraMap ℝ ℂ r) c v⟩
  have hsub : closedBall x R ⊆ U := fun y hy =>
    hmargin y hy (mem_closedBall_self hR.le)
  have hpos := mul_pos hε hR
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hf.and
    (Metric.tendstoUniformlyOn_iff.mp hlim (ε * R / 2) (half_pos hpos)))
  refine ⟨N, ?_⟩
  intro i hi j hj
  have hfi := (hN i hi).1
  have hfj := (hN j hj).1
  have hdiff : DifferentiableOn ℂ (f i - f j) U := hfi.sub hfj
  have hb (z : E) (hz : z ∈ U) : ‖(f i - f j) z‖ ≤ ε * R := by
    rw [Pi.sub_apply, ← dist_eq_norm]
    have hi' : dist (f i z) (g z) < ε * R / 2 := by
      simpa only [dist_comm] using (hN i hi).2 z hz
    have hj' : dist (g z) (f j z) < ε * R / 2 := by
      simpa only [dist_comm] using (hN j hj).2 z hz
    exact (dist_triangle _ (g z) _).trans
      ((add_lt_add hi' hj').le.trans_eq (add_halves _))
  have hD (y : E) (hy : y ∈ closedBall x R) :
      ‖fderiv ℂ (f i - f j) y‖ ≤ ε := by
    have h := complexInteriorFirstDerivativeBound hU hdiff hR hpos.le
      (hmargin y hy) (fun z hz => hb z (hmargin y hy hz))
    rwa [one_div, mul_assoc, mul_inv_cancel₀ hR.ne', mul_one] at h
  have hd (y : E) (hy : y ∈ closedBall x R) :
      DifferentiableAt ℂ (f i - f j) y :=
    hdiff.differentiableAt (hU.mem_nhds (hsub hy))
  have hreal (y : E) (hy : y ∈ closedBall x R) :
      ‖fderiv ℝ (f i - f j) y‖ ≤ ε := by
    rw [((hd y hy).hasFDerivAt.restrictScalars ℝ).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => ?_
    exact ((fderiv ℂ (f i - f j) y).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hD y hy) (norm_nonneg v))
  intro y hy
  constructor
  · have hiy := hfi.differentiableAt (hU.mem_nhds (hsub hy))
    have hjy := hfj.differentiableAt (hU.mem_nhds (hsub hy))
    have he : fderiv ℂ (f i - f j) y =
        fderiv ℂ (f i) y - fderiv ℂ (f j) y :=
      (hiy.hasFDerivAt.sub hjy.hasFDerivAt).fderiv
    rw [← he]
    exact hD y hy
  · exact (convex_closedBall x R).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hd z hz).restrictScalars ℝ) hreal
      (mem_closedBall_self hR.le) hy

/-- A locally uniform limit of holomorphic maps between finite-dimensional
complex normed spaces is holomorphic. Eventual holomorphy is required only
on each test compact set, as happens for coordinate representatives. -/
theorem differentiableOn_of_compactComplexLimits
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {U : Set E} {f : ℕ → E → F} {g : E → F}
    (hU : IsOpen U)
    (h : ∀ K : Set E, IsCompact K → K ⊆ U →
      (∀ᶠ n in atTop, ∀ y ∈ K, DifferentiableAt ℂ (f n) y) ∧
      TendstoUniformlyOn f g atTop K) :
    DifferentiableOn ℂ g U := by
  letI : ProperSpace E := FiniteDimensional.proper ℂ E
  letI : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  intro x hx
  obtain ⟨ρ, hρ, hρU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hU.mem_nhds hx)
  let R := ρ / 3
  have hR : 0 < R := by dsimp only [R]; linarith
  let B := ball x ρ
  have hmargin : ∀ y ∈ closedBall x R, closedBall y R ⊆ B := by
    intro y hy z hz
    apply mem_ball.mpr
    have hy' := mem_closedBall.mp hy
    have hz' := mem_closedBall.mp hz
    dsimp only [R] at hy' hz'
    linarith [dist_triangle z y x]
  obtain ⟨hf, hlim⟩ := h (closedBall x ρ) (isCompact_closedBall _ _) hρU
  have hfB : ∀ᶠ n in atTop, DifferentiableOn ℂ (f n) B := by
    filter_upwards [hf] with n hn
    exact fun y hy => (hn y (ball_subset_closedBall hy)).differentiableWithinAt
  have hlimB : TendstoUniformlyOn f g atTop B := by
    rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
    intro ε hε
    filter_upwards [hlim ε hε] with n hn
    exact fun y hy => hn y (ball_subset_closedBall hy)
  have hpair := complexUniformCauchyOnBall isOpen_ball hR hmargin hfB hlimB
  have hcx : CauchySeq (fun n => fderiv ℂ (f n) x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hpair (ε / 2) (half_pos hε)
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hN i hi j hj x (mem_closedBall_self hR.le)).1
      (half_lt_self hε)
  obtain ⟨D, hD⟩ := cauchySeq_tendsto_of_complete hcx
  suffices hd : HasFDerivAt g D x from hd.differentiableAt.differentiableWithinAt
  rw [hasFDerivAt_iff_isLittleO]
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  let δ := ε / 3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨N, hN⟩ := hpair δ hδ
  obtain ⟨n, hn, hnD, hnf⟩ := ((eventually_ge_atTop N).and
    (((Metric.tendsto_nhds.mp hD) δ hδ).and hf)).exists
  have hdn := (hnf x (mem_closedBall_self hρ.le)).hasFDerivAt
  have hdx : ‖fderiv ℂ (f n) x - D‖ ≤ δ := by
    rw [← dist_eq_norm]
    exact hnD.le
  have hxB : x ∈ B := mem_ball_self hρ
  filter_upwards [closedBall_mem_nhds x hR, hdn.isLittleO.bound hδ] with y hy hny
  have hyB := hmargin y hy (mem_closedBall_self hR.le)
  have herror : ‖(g y - f n y) - (g x - f n x)‖ ≤ δ * ‖y - x‖ := by
    have hty : Tendsto (fun j => f j y - f n y) atTop (𝓝 (g y - f n y)) :=
      (hlimB.tendsto_at hyB).sub tendsto_const_nhds
    have htx : Tendsto (fun j => f j x - f n x) atTop (𝓝 (g x - f n x)) :=
      (hlimB.tendsto_at hxB).sub tendsto_const_nhds
    apply le_of_tendsto (hty.sub htx).norm
    filter_upwards [eventually_ge_atTop N] with j hj
    exact (hN j hj n hn y hy).2
  have hlinear : ‖(fderiv ℂ (f n) x - D) (y - x)‖ ≤ δ * ‖y - x‖ :=
    ((fderiv ℂ (f n) x - D).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hdx (norm_nonneg _))
  change ‖f n y - f n x - fderiv ℂ (f n) x (y - x)‖ ≤ δ * ‖y - x‖ at hny
  change ‖g y - g x - D (y - x)‖ ≤ ε * ‖y - x‖
  have he : g y - g x - D (y - x) =
      ((g y - f n y) - (g x - f n x)) +
      (f n y - f n x - fderiv ℂ (f n) x (y - x)) +
      (fderiv ℂ (f n) x - D) (y - x) := by
    rw [ContinuousLinearMap.sub_apply]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add herror hny)) hlinear).trans ?_
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by dsimp only [δ]; linarith) (norm_nonneg _)

/-- Li–Sheng, proof of Lemma 5.26, line 2205. The normalized coordinate
limits supplied by the compact chart extraction are holomorphic in the
chart variables. No regularity of the limiting field is assumed. -/
theorem chartVelocity_differentiableOn
    {A E : Type*} [TopologicalSpace A] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {g : ℕ → A → A} {r : ℕ → ℝ} {w : OpenPartialHomeomorph A E}
    (hhol : ∀ j, ∀ x ∈ w.source, g j x ∈ w.source →
      DifferentiableAt ℂ (fun y => w (g j (w.symm y))) (w x))
    (hconv : ∀ L : Set A, IsCompact L → L ⊆ w.source →
      (∀ᶠ j in atTop, Set.MapsTo (g j) L w.source) ∧
      TendstoUniformlyOn
        (fun j x => (r j : ℂ)⁻¹ • (w (g j x) - w x))
        (chartVelocity g r w) atTop L) :
    DifferentiableOn ℂ (fun y => chartVelocity g r w (w.symm y)) w.target := by
  let F (j : ℕ) (y : E) := (r j : ℂ)⁻¹ • (w (g j (w.symm y)) - y)
  apply differentiableOn_of_compactComplexLimits (f := F) w.open_target
  intro K hK hKt
  let L := w.symm '' K
  have hL : IsCompact L := hK.image_of_continuousOn
    (w.symm.continuousOn.mono hKt)
  have hLs : L ⊆ w.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact w.map_target (hKt hy)
  obtain ⟨hmap, hlim⟩ := hconv L hL hLs
  have hmem (y : E) (hy : y ∈ K) : w.symm y ∈ L := ⟨y, hy, rfl⟩
  constructor
  · filter_upwards [hmap] with j hj
    intro y hy
    have hd := hhol j (w.symm y) (w.map_target (hKt hy)) (hj (hmem y hy))
    rw [w.right_inv (hKt hy)] at hd
    exact (hd.sub differentiableAt_id).const_smul _
  · rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
    intro ε hε
    filter_upwards [hlim ε hε] with j hj
    intro y hy
    simpa only [F, w.right_inv (hKt hy)] using hj (w.symm y) (hmem y hy)

end ComplexFiberBundle.Geometry.Mabuchi

end

noncomputable section
open Filter Metric TopologicalSpace Set
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.ClosedAutomorphismSubgroupInDiff
namespace ComplexFiberBundle.Geometry.Mabuchi
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

section GenericFlow
variable {A E : Type*} [TopologicalSpace A] [T2Space A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E A] [IsManifold 𝓘(ℝ,E) ∞ A]
local notation "J₀" => 𝓘(ℝ,E)

def coords (X : ∀ x : A, TangentSpace J₀ x) (p : A) (y : E) : E :=
  let z := (chartAt E p).symm y
  fderiv ℝ ((chartAt E p) ∘ (chartAt E z).symm) (chartAt E z z) (X z)

theorem smoothSection {X : ∀ x : A, TangentSpace J₀ x}
    (h : ∀ p, ContDiffOn ℝ ∞ (coords X p) (chartAt E p).target) :
    ContMDiff J₀ ((J₀).prod J₀) ∞ (fun x => (⟨x, X x⟩ : TangentBundle J₀ A)) := by
  intro p
  rw [Bundle.contMDiffAt_section_iff p]
  have hp := mem_chart_source E p
  have hc : ContMDiffAt J₀ J₀ ∞ (chartAt E p) p :=
    (contMDiffOn_chart (I := J₀)).contMDiffAt ((chartAt E p).open_source.mem_nhds hp)
  have hd := (h p).contDiffAt ((chartAt E p).open_target.mem_nhds
    ((chartAt E p).map_source hp))
  apply (hd.contMDiffAt.comp p hc).congr_of_eventuallyEq
  filter_upwards [(chartAt E p).open_source.mem_nhds hp] with z hz
  rw [TangentBundle.trivializationAt_apply]
  simp only [coords, Function.comp_apply, (chartAt E p).left_inv hz,
    mfld_simps, fderivWithin_univ]
  exact congrArg (fun x => fderiv ℝ ((chartAt E p) ∘ (chartAt E z).symm)
    (chartAt E z z) (X x)) ((chartAt E p).left_inv hz).symm

theorem fromModelCurve {X : ∀ x : A, TangentSpace J₀ x} {p : A}
    {s : Set ℝ} {f : ℝ → E} (hm : MapsTo f s (chartAt E p).target)
    (hd : ∀ t ∈ s, HasDerivAt f (coords X p (f t)) t) :
    IsMIntegralCurveOn ((chartAt E p).symm ∘ f) X s := by
  intro t ht
  let z : A := (chartAt E p).symm (f t)
  have h1 : z ∈ (extChartAt J₀ p).source := by
    simpa only [mfld_simps] using (chartAt E p).map_target (hm ht)
  have h2 := mem_extChartAt_source (I := J₀) z
  have h3 : f t ∈ (extChartAt J₀ p).target := by simpa only [mfld_simps] using hm ht
  have h : HasDerivAt f (fderivWithin ℝ (extChartAt J₀ p ∘ (extChartAt J₀ z).symm)
      (range J₀) (extChartAt J₀ z z) (X z)) t := by
    simp only [mfld_simps, fderivWithin_univ]
    exact hd t ht
  rw [← tangentCoordChange_def] at h
  apply HasMFDerivAt.hasMFDerivWithinAt
  refine ⟨((chartAt E p).continuousAt_symm (hm ht)).comp h.continuousAt,
    HasDerivWithinAt.hasFDerivWithinAt ?_⟩
  simp only [mfld_simps]
  apply HasDerivAt.hasDerivWithinAt
  change HasDerivAt ((extChartAt J₀ z ∘ (extChartAt J₀ p).symm) ∘ f) (X z) t
  erw [← tangentCoordChange_self (I := J₀) (x := z) (z := z) (v := X z) h2,
    ← tangentCoordChange_comp (x := p) ⟨⟨h2, h1⟩, h2⟩]
  apply HasFDerivAt.comp_hasDerivAt _ _ h
  apply HasFDerivWithinAt.hasFDerivAt (s := range J₀) _ (by simp only [mfld_simps, univ_mem])
  rw [← (extChartAt J₀ p).right_inv h3]
  exact hasFDerivWithinAt_tangentCoordChange ⟨h1, h2⟩


local notation "P₀" => ModelWithCorners.prod 𝓘(ℝ,ℝ) J₀
theorem localCurve [FiniteDimensional ℝ E] {X : ∀ x : A, TangentSpace J₀ x}
    (h : ∀ p, ContDiffOn ℝ ∞ (coords X p) (chartAt E p).target) (p : A) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ D ∈ 𝓝 p, ∃ f : ℝ × A → A, ∀ y ∈ D,
      f (0,y) = y ∧ IsMIntegralCurveOn (fun t => f (t,y)) X (Ioo (-ε) ε) ∧
      ∀ t ∈ Ioo (-ε) ε, ContMDiffAt P₀ J₀ ∞ f (t,y) := by
  let e := chartAt E p
  have hp : p ∈ e.source := mem_chart_source E p
  obtain ⟨ε, D, ψ, he, ho, hpD, hs, hm, hd, hz⟩ :=
    ComplexFiberBundle.Geometry.HodgeVariation.exists_smooth_autonomous_local_flow
      e.target e.open_target (coords X p) (h p) (e p) (e.map_source hp)
  refine ⟨ε,he,e.source ∩ e ⁻¹' D, inter_mem (e.open_source.mem_nhds hp)
    (e.continuousAt hp (ho.mem_nhds hpD)), fun z => e.symm (ψ (z.1,e z.2)), ?_⟩
  intro y hy
  obtain ⟨h0,h1,_⟩ := hz (e y) hy.2
  refine ⟨by dsimp only; rw [h0, e.left_inv hy.1], fromModelCurve (p := p)
    (f := fun t => ψ (t,e y)) (fun t ht => hm ⟨ht,hy.2⟩) h1, ?_⟩
  intro t ht
  have hf : ContMDiffAt P₀ J₀ ∞ (fun z : ℝ × A => e z.2) (t,y) :=
    ((contMDiffOn_chart (I := J₀) (x := p)).contMDiffAt
      (e.open_source.mem_nhds hy.1)).comp (t,y) contMDiffAt_snd
  have hg : ContMDiffAt P₀ 𝓘(ℝ,ℝ × E) ∞ (fun z : ℝ × A => (z.1,e z.2)) (t,y) :=
    contMDiffAt_fst.prodMk_space hf
  have hψ := hd.contDiffAt ((isOpen_Ioo.prod ho).mem_nhds (x := (t,e y)) ⟨ht,hy.2⟩)
  have hw : ContMDiffAt J₀ J₀ ∞ e.symm (ψ (t,e y)) :=
    (contMDiffOn_chart_symm (I := J₀) (x := p)).contMDiffAt
      (e.open_target.mem_nhds (hm (show (t,e y) ∈ Ioo (-ε) ε ×ˢ D from ⟨ht,hy.2⟩)))
  exact hw.comp (t,y) (hψ.contMDiffAt.comp (t,y) hg)

theorem allTimes {P : ℝ → Prop} (h0 : P 0)
    (hadd : ∀ s t, P s → P t → P (s+t)) (h : ∀ᶠ t in 𝓝 (0 : ℝ), P t)
    (t : ℝ) : P t := by
  have ht : Tendsto (fun n : ℕ => t / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨n,hn,hpos⟩ := ((ht.eventually h).and (eventually_gt_atTop 0)).exists
  have hp : ∀ k : ℕ, P ((k : ℝ) * (t/n)) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih => simpa only [Nat.cast_succ,add_mul,one_mul] using hadd _ _ ih hn
  have hne : (n : ℝ) ≠ 0 := by positivity
  simpa only [mul_div_cancel₀ _ hne] using hp n


/-- Local smooth evolution, the uniform-time lemma and subdivision give a
jointly smooth complete flow on the compact manifold. -/
theorem compactFlow [FiniteDimensional ℝ E] [CompactSpace A]
    {X : ∀ x : A, TangentSpace J₀ x}
    (h : ∀ p, ContDiffOn ℝ ∞ (coords X p) (chartAt E p).target) :
    ∃ Φ : ℝ → A → A, (∀ x, Φ 0 x = x) ∧ (∀ t s x, Φ (t+s) x = Φ t (Φ s x)) ∧
       (∀ x, IsMIntegralCurve (fun t => Φ t x) X) ∧
       (∀ t, ContMDiff J₀ J₀ ∞ (Φ t)) ∧
       ContMDiff P₀ J₀ ∞ (fun z : ℝ × A => Φ z.1 z.2) := by
  classical
  have hv := (smoothSection h).of_le (m := 1) (by simp)
  choose e he D hD f hf using localCurve h
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (D x))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hD x)⟩)
  have small : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p ∈ S, t ∈ Ioo (-e p) (e p) :=
    (eventually_all_finset S).mpr fun p _ => Ioo_mem_nhds (neg_lt_zero.mpr (he p)) (he p)
  obtain ⟨r,hr,hr'⟩ := ((small.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0)).exists
  have cover (x : A) : ∃ p ∈ S, D p ∈ 𝓝 x := by
    obtain ⟨p,hp⟩ := mem_iUnion.mp (hS (mem_univ x))
    obtain ⟨hpS,hx⟩ := mem_iUnion.mp hp
    exact ⟨p,hpS,mem_interior_iff_mem_nhds.mp hx⟩
  have localEx (x : A) : ∃ γ, γ 0 = x ∧ IsMIntegralCurveOn γ X (Ioo (-r) r) := by
    obtain ⟨p,hp,hx⟩ := cover x
    have ⟨h0,hi,_⟩ := hf p x (mem_of_mem_nhds hx)
    exact ⟨fun t => f p (t,x),h0,hi.mono (Ioo_subset_Ioo (neg_le_neg (hr p hp).2.le)
      (hr p hp).2.le)⟩
  choose γ hγ hγ' using exists_isMIntegralCurve_of_isMIntegralCurveOn hv hr' localEx
  let Φ := fun (t : ℝ) (x : A) => γ x t
  have hmul (t s : ℝ) (x : A) : Φ (t+s) x = Φ t (Φ s x) :=
    congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := (0 : ℝ)) hv
      ((hγ' x).comp_add s) (hγ' (Φ s x))
      (by simp only [Function.comp_apply, zero_add, hγ, Φ])) t
  have hsmooth : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y : A,
      ContMDiffAt P₀ J₀ ∞ (fun z : ℝ × A => Φ z.1 z.2) (t,y) := by
    filter_upwards [small] with t ht
    intro y
    obtain ⟨p,hp,hy⟩ := cover y
    apply ((hf p y (mem_of_mem_nhds hy)).2.2 t (ht p hp)).congr_of_eventuallyEq
    filter_upwards [prod_mem_nhds (isOpen_Ioo.mem_nhds (ht p hp)) hy] with z hz
    have ha := hf p z.2 hz.2
    exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := (0 : ℝ))
      ⟨neg_lt_zero.mpr (he p),he p⟩ hv ((hγ' z.2).isMIntegralCurveOn _) ha.2.1
      ((hγ z.2).trans ha.1.symm) hz.1
  have ht (t : ℝ) : ContMDiff J₀ J₀ ∞ (Φ t) := by
    apply allTimes (P := fun t => ContMDiff J₀ J₀ ∞ (Φ t)) _ _ _ t
    · have h0 : Φ 0 = id := funext hγ
      rw [h0]
      exact contMDiff_id
    · intro u v hu hvc
      have hm : Φ (u+v) = Φ u ∘ Φ v := funext (hmul u v)
      rw [hm]
      exact hu.comp hvc
    · filter_upwards [hsmooth] with s hs
      intro y
      have hp : ContMDiffAt J₀ P₀ ∞ (fun x : A => (s,x)) y :=
        contMDiffAt_const.prodMk contMDiffAt_id
      exact (hs y).comp y hp
  refine ⟨Φ,hγ,hmul,hγ',ht,?_⟩
  rintro ⟨t,x⟩
  have hp : ContMDiffAt P₀ P₀ ∞ (fun z : ℝ × A => (z.1-t,Φ t z.2)) (t,x) :=
    (((contDiffAt_id (𝕜 := ℝ) (x := t) (n := ∞)).sub (contDiffAt_const (c := t))).contMDiffAt.comp (t,x) contMDiffAt_fst).prodMk ((ht t x).comp (t,x) contMDiffAt_snd)
  have hz : ContMDiffAt P₀ J₀ ∞ (fun z : ℝ × A => Φ z.1 z.2) (t-t,Φ t x) := by
    rw [sub_self]
    exact hsmooth.self_of_nhds _
  apply (hz.comp (t,x) hp).congr_of_eventuallyEq
  exact Eventually.of_forall fun z => by simp only [Function.comp_apply, ← hmul,sub_add_cancel]

end GenericFlow
end ComplexFiberBundle.Geometry.Mabuchi
end
noncomputable section
open Filter Metric TopologicalSpace Set
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.ClosedAutomorphismSubgroupInDiff
namespace ComplexFiberBundle.Geometry.Mabuchi
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

/-- A moving secant of a strictly differentiable coordinate change has the
expected limit after division by the scale of the displacement. -/
private theorem scaledRealSecant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a v : E} {p q : ℕ → E} {r : ℕ → ℝ} {τ : E → ℝ} {D : E →L[ℝ] ℝ}
    (hτ : HasStrictFDerivAt τ D a)
    (hp : Tendsto p atTop (𝓝 a)) (hr : ∀ n, r n ≠ 0)
    (hzero : Tendsto r atTop (𝓝 0))
    (hv : Tendsto (fun n => (r n)⁻¹ • (q n - p n)) atTop (𝓝 v)) :
    Tendsto q atTop (𝓝 a) ∧
      Tendsto (fun n => (r n)⁻¹ • (τ (q n) - τ (p n))) atTop (𝓝 (D v)) := by
  have hq : Tendsto q atTop (𝓝 a) := by
    have h := (hzero.smul hv).add hp
    rw [zero_smul, zero_add] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change r n • ((r n)⁻¹ • (q n - p n)) + p n = q n
    rw [smul_smul, mul_inv_cancel₀ (hr n), one_smul, sub_add_cancel]
  refine ⟨hq, ?_⟩
  have hsmall : Asymptotics.IsLittleO (𝓝 (a, a))
      (fun z : E × E => τ z.1 - τ z.2 - D (z.1 - z.2))
      (fun z : E × E => z.1 - z.2) := hτ.isLittleO
  have hpair : Tendsto (fun n => (q n, p n)) atTop (𝓝 (a, a)) :=
    hq.prodMk_nhds hp
  let C : ℝ := ‖v‖ + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  have hb : ∀ᶠ n in atTop, ‖(r n)⁻¹ • (q n - p n)‖ < C :=
    hv.norm.eventually (gt_mem_nhds (lt_add_one _))
  have herr : Tendsto (fun n => (r n)⁻¹ •
      (τ (q n) - τ (p n) - D (q n - p n))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ := div_pos hε hC
    filter_upwards [hpair.eventually (hsmall.bound hδ), hb] with n hn hnB
    change ‖τ (q n) - τ (p n) - D (q n - p n)‖ ≤ ε / C * ‖q n - p n‖ at hn
    rw [dist_zero_right, norm_smul]
    calc
      _ ≤ ‖(r n)⁻¹‖ * (ε / C * ‖q n - p n‖) :=
        mul_le_mul_of_nonneg_left hn (norm_nonneg _)
      _ = ε / C * ‖(r n)⁻¹ • (q n - p n)‖ := by
        rw [norm_smul, mul_left_comm]
      _ < ε / C * C := mul_lt_mul_of_pos_left hnB hδ
      _ = ε := div_mul_cancel₀ _ hC.ne'
  have hsum := herr.add (D.continuous.continuousAt.tendsto.comp hv)
  rw [zero_add] at hsum
  refine hsum.congr' (Eventually.of_forall fun n => ?_)
  change (r n)⁻¹ • (τ (q n) - τ (p n) - D (q n - p n)) +
    D ((r n)⁻¹ • (q n - p n)) = (r n)⁻¹ • (τ (q n) - τ (p n))
  rw [map_smul, ← smul_add, sub_add_cancel]
/-- Compactness converts a test along all converging sequences of moving
base points into a uniform eventual assertion. -/
theorem compactSeqTest
    {A : Type*} [TopologicalSpace A] [FirstCountableTopology A]
    {K : Set A} (hK : IsCompact K) {P : ℕ → A → Prop}
    (h : ∀ (j : ℕ → ℕ), Tendsto j atTop atTop →
      ∀ (u : ℕ → A), (∀ n, u n ∈ K) →
      ∀ x ∈ K, Tendsto u atTop (𝓝 x) → ∀ᶠ n in atTop, P (j n) (u n)) :
    ∀ᶠ j in atTop, ∀ x ∈ K, P j x := by
  classical
  by_contra he
  rw [eventually_atTop] at he
  push Not at he
  choose j hj u hu hbad using he
  obtain ⟨x, hx, φ, hφ, hux⟩ := hK.tendsto_subseq hu
  have hj' : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  have hh := h (j ∘ φ) (hj'.comp hφ.tendsto_atTop) (u ∘ φ)
    (fun n => hu (φ n)) x hx hux
  obtain ⟨n, hn⟩ := hh.exists
  exact hbad (φ n) hn

def ConvergesMoving {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (g : ℕ → A → B) (f : A → B) : Prop :=
    ∀ (j : ℕ → ℕ), Tendsto j atTop atTop → ∀ (y : ℕ → A) (x : A),
      Tendsto y atTop (𝓝 x) → Tendsto (fun k => g (j k) (y k)) atTop (𝓝 (f x))

section Euler
variable {A E : Type*} [TopologicalSpace A] [T2Space A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E A] [IsManifold 𝓘(ℝ,E) ∞ A]
local notation "J₀" => 𝓘(ℝ,E)
local notation "P₀" => ModelWithCorners.prod 𝓘(ℝ,ℝ) J₀
variable {Φ : ℝ → A → A} {X : ∀ x : A, TangentSpace J₀ x}
  {g : ℕ → A → A} {r : ℕ → ℝ}

def FirstOrder (g : ℕ → A → A) (r : ℕ → ℝ) (X : ∀ x : A, TangentSpace J₀ x) : Prop :=
  ∀ (j : ℕ → ℕ), Tendsto j atTop atTop → ∀ (y : ℕ → A) (x : A), Tendsto y atTop (𝓝 x) →
    (∀ᶠ k in atTop, g (j k) (y k) ∈ (chartAt E x).source) ∧
    Tendsto (fun k => (r (j k))⁻¹ •
      (chartAt E x (g (j k) (y k)) - chartAt E x (y k))) atTop (𝓝 (X x : E))

theorem testDefect {W : ∀ x : A, TangentSpace J₀ x} (h0 : ∀ x, Φ 0 x = x) (ha : ∀ t s x, Φ (t+s) x = Φ t (Φ s x))
    (hi : ∀ x, IsMIntegralCurve (fun t => Φ t x) W)
    (hs : ContMDiff P₀ J₀ ∞ (fun z : ℝ × A => Φ z.1 z.2))
    (hg : FirstOrder g r W) (hr : ∀ j, 0 < r j) (hz : Tendsto r atTop (𝓝 0))
    {b : A → ℝ} (hb : ContMDiff J₀ 𝓘(ℝ,ℝ) ∞ b)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {u : ℕ → ℝ} {t : ℝ} (hu : Tendsto u atTop (𝓝 t))
    {y : ℕ → A} {x : A} (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun k => (r (j k))⁻¹ •
      (b (Φ (u k) (g (j k) (y k))) - b (Φ (u k + r (j k)) (y k)))) atTop (𝓝 0) := by
  let e := chartAt E x
  let ψ := fun z : ℝ × E => b (Φ z.1 (e.symm z.2))
  let a := (t,e x)
  let D := fderiv ℝ ψ a
  have hx : x ∈ e.source := mem_chart_source E x
  have he : ContMDiffAt J₀ J₀ ∞ e.symm (e x) :=
    (contMDiffOn_chart_symm (I := J₀) (x := x)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hx))
  have hp : ContMDiffAt 𝓘(ℝ,ℝ × E) P₀ ∞ (fun z : ℝ × E => (z.1,e.symm z.2)) a :=
    contDiffAt_fst.contMDiffAt.prodMk (he.comp a contDiffAt_snd.contMDiffAt)
  have hψ : ContDiffAt ℝ ∞ ψ a := ((hb.comp hs).contMDiffAt.comp a hp).contDiffAt
  have hd : HasStrictFDerivAt ψ D a :=
    hψ.hasStrictFDerivAt (hψ.differentiableAt (by simp)).hasFDerivAt (by simp)
  have hX : HasDerivAt (fun s : ℝ => e (Φ s x)) (W x : E) 0 := by
    have h := (hi x 0).2
    simp only [mfld_simps, h0, hasFDerivWithinAt_univ] at h
    have h' : HasDerivAt (fun s : ℝ => e (Φ s x)) (W (Φ 0 x) : E) 0 := h
    rw [show (W (Φ 0 x) : E) = (W x : E) from congrArg (fun v => (W v : E)) (h0 x)] at h'
    exact h'
  have hv : D (-1,(W x : E)) = 0 := by
    have hl : HasDerivAt (fun s : ℝ => t-s) (-1) 0 := by
      exact (hasDerivAt_id' (0 : ℝ)).const_sub t
    have hψ' : HasFDerivAt ψ D (t-0, e (Φ 0 x)) := by
      rw [sub_zero, h0]
      exact hd.hasFDerivAt
    have h := hψ'.comp_hasDerivAt 0 (hl.prodMk hX)
    refine h.unique ((hasDerivAt_const (0 : ℝ) (b (Φ t x))).congr_of_eventuallyEq ?_)
    have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), Φ s x ∈ e.source :=
      (hi x).continuous.continuousAt (e.open_source.mem_nhds (by rw [h0];exact hx))
    filter_upwards [hmem] with s hsm
    simp only [Function.comp_apply,ψ,e.left_inv hsm,← ha,sub_add_cancel]
  obtain ⟨hmap,hlim⟩ := hg j hj y x hy
  have hbase : Tendsto (fun k => (u k + r (j k), e (y k))) atTop (𝓝 a) :=
    (show Tendsto (fun k => u k + r (j k)) atTop (𝓝 t) from by simpa only [Function.comp_def,add_zero] using hu.add (hz.comp hj)).prodMk_nhds
      ((e.continuousAt hx).tendsto.comp hy)
  have hdelta : Tendsto (fun k => (r (j k))⁻¹ •
      ((u k,e (g (j k) (y k))) - (u k + r (j k),e (y k)))) atTop (𝓝 (-1,(W x : E))) := by
    refine (tendsto_const_nhds.prodMk_nhds hlim).congr' (Eventually.of_forall fun k => ?_)
    apply Prod.ext
    · simp [smul_eq_mul, (hr _).ne']
    · rfl
  have hsec := (scaledRealSecant hd hbase (fun k => (hr (j k)).ne') (hz.comp hj)
    (q := fun k => (u k,e (g (j k) (y k)))) hdelta).2
  rw [hv] at hsec
  apply hsec.congr'
  filter_upwards [hmap, hy.eventually (e.open_source.eventually_mem hx)] with k hk hky
  simp only [ψ,e.left_inv hk,e.left_inv hky]

theorem telescope (F : ℝ → A → A) (h0 : ∀ x, F 0 x = x)
    (T r δ : ℝ) (hr : 0 < r) (g : A → A) (b : A → ℝ)
    (hstep : ∀ s ∈ Icc 0 T, ∀ y, dist (b (F s (g y))) (b (F (s+r) y)) ≤ δ*r)
    (x : A) (m : ℕ) (hm : (m:ℝ)*r ≤ T) :
    dist (b (g^[m] x)) (b (F ((m:ℝ)*r) x)) ≤ δ*((m:ℝ)*r) := by
  induction m generalizing x with
  | zero => simp [h0]
  | succ m ih =>
    rw [Nat.cast_succ, add_mul,one_mul] at hm
    rw [Nat.cast_succ,add_mul,one_mul,Function.iterate_succ_apply]
    apply (dist_triangle _ (b (F ((m:ℝ)*r) (g x))) _).trans
    rw [mul_add]
    exact add_le_add (ih (g x) (by linarith))
      (hstep ((m:ℝ)*r) ⟨by positivity,by linarith⟩ x)

theorem eulerPowers [CompactSpace A] [FirstCountableTopology A] [FiniteDimensional ℝ E]
    {W : ∀ x : A, TangentSpace J₀ x}
    (h0 : ∀ x, Φ 0 x = x) (ha : ∀ t s x, Φ (t+s) x = Φ t (Φ s x))
    (hi : ∀ x, IsMIntegralCurve (fun t => Φ t x) W)
    (hs : ContMDiff P₀ J₀ ∞ (fun z : ℝ × A => Φ z.1 z.2))
    (hg : FirstOrder g r W) (hr : ∀ j, 0 < r j) (hz : Tendsto r atTop (𝓝 0))
    {T : ℝ} (hT : 0 ≤ T) :
    ConvergesMoving (fun n => (g n)^[⌊T / r n⌋₊]) (Φ T) := by
  let m := fun n => ⌊T / r n⌋₊
  let τ := fun n => (m n : ℝ) * r n
  have hm (n : ℕ) : τ n ≤ T :=
    (le_div_iff₀ (hr n)).mp (Nat.floor_le (div_nonneg hT (hr n).le))
  have hτ : Tendsto τ atTop (𝓝 T) := by
    have ha' := tendsto_const_nhds (x := T) |>.sub hz
    rw [sub_zero] at ha'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le ha' tendsto_const_nhds _ hm
    intro n
    have h := (div_lt_iff₀ (hr n)).mp (Nat.lt_floor_add_one (T/r n))
    unfold τ m
    linarith
  intro j hj y x hy
  apply tendsto_def.mpr
  intro U hU
  obtain ⟨b,_,hbu⟩ := (SmoothBumpFunction.nhds_basis_support (I := J₀) hU).mem_iff.mp hU
  have blim : Tendsto (fun k => b (Φ (τ (j k)) (y k))) atTop (𝓝 1) := by
    have h := (b.contMDiff.comp hs).continuous.continuousAt.tendsto.comp
      ((hτ.comp hj).prodMk_nhds hy)
    simpa only [Function.comp_def, b.eq_one] using h
  let δ := 1 / (2 * (T+1))
  have hd : 0 < δ := by unfold δ; positivity
  have he : ∀ᶠ n in atTop, ∀ z ∈ Icc 0 T ×ˢ (univ : Set A),
      dist (b (Φ z.1 (g n z.2))) (b (Φ (z.1 + r n) z.2)) ≤ δ*r n := by
    apply compactSeqTest (isCompact_Icc.prod isCompact_univ)
    intro l hl u _ a _ hu
    have h := testDefect h0 ha hi hs hg hr hz b.contMDiff hl hu.fst_nhds hu.snd_nhds
    filter_upwards [Metric.tendsto_nhds.mp h δ hd] with n hn
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg (hr _).le,
      inv_mul_lt_iff₀ (hr _), mul_comm] at hn
    rw [dist_eq_norm]
    exact hn.le
  filter_upwards [hj.eventually he, blim.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))]
    with k hk hbk
  apply hbu
  change b ((g (j k))^[m (j k)] (y k)) ≠ 0
  intro hz'
  have he' := telescope Φ h0 T (r (j k)) δ (hr _) (g (j k)) b
    (fun s hs y => hk (s,y) ⟨hs,mem_univ y⟩) (y k) (m (j k)) (hm _)
  rw [hz',Real.dist_eq,zero_sub,abs_neg] at he'
  have hle : δ*T < 1/2 := by
    unfold δ
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith
  exact (not_lt_of_ge (le_trans (le_abs_self _) (he'.trans
    (mul_le_mul_of_nonneg_left (hm _) hd.le)))) (hle.trans hbk)

end Euler
end ComplexFiberBundle.Geometry.Mabuchi
end
noncomputable section
open Filter Metric TopologicalSpace Set
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.ClosedAutomorphismSubgroupInDiff
namespace ComplexFiberBundle.Geometry.Mabuchi
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

section Hol
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {U : Set E} {F : ℕ → E → E} {f : E → E}

theorem analyticMulti (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U := by
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  letI : IsScalarTower ℝ ℂ E :=
    ⟨fun r c v => by rw [Algebra.smul_def r c]; exact mul_smul (algebraMap ℝ ℂ r) c v⟩
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  exact MultiComplexRegularity.differentiableOn_analyticOnNhd hU hf

def HLimit (F : ℕ → E → E) (f : E → E) (U : Set E) : Prop :=
    ∀ K : Set E, IsCompact K → K ⊆ U →
      (∀ᶠ n in atTop, ∀ y ∈ K, DifferentiableAt ℂ (F n) y) ∧
      TendstoUniformlyOn F f atTop K

theorem HLimit.along (h : HLimit F f U) (hU : IsOpen U)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {x : E} (hx : x ∈ U) {y : ℕ → E} (hy : Tendsto y atTop (𝓝 x)) (n : ℕ) :
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
    Tendsto (fun k => iteratedFDeriv ℝ n (F (j k)) (y k)) atTop (𝓝 (iteratedFDeriv ℝ n f x)) := by
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  letI : IsScalarTower ℝ ℂ E :=
    ⟨fun r c v => by rw [Algebra.smul_def r c]; exact mul_smul (algebraMap ℝ ℂ r) c v⟩
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  letI : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨R,hR,hRu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have ⟨hf,hl⟩ := h _ (isCompact_closedBall x R) hRu
  have ha := analyticMulti hU (differentiableOn_of_compactComplexLimits hU h)
  have hb : ∀ᶠ k in atTop, AnalyticOnNhd ℂ (F k) (ball x R) :=
    hf.mono fun k hk => analyticMulti isOpen_ball fun z hz =>
      (hk z (ball_subset_closedBall hz)).differentiableWithinAt
  have hsmall : ∀ z ∈ ball x (R/2), closedBall z (R/2) ⊆ ball x R := by
    intro z hz q hq
    apply mem_ball.mpr
    linarith [dist_triangle q z x,mem_ball.mp hz,mem_closedBall.mp hq]
  have hd := holomorphicUniformLimitRealDerivatives isOpen_ball (half_pos hR) hsmall hb
    (fun z hz => ha z (hRu (ball_subset_closedBall hz))) (hl.mono ball_subset_closedBall) n
  have hc : ContDiffAt ℝ ∞ f x := (ha x hx).contDiffAt.restrict_scalars ℝ
  have hcomp : TendstoUniformlyOn (fun k => iteratedFDeriv ℝ n (F (j k)))
      (iteratedFDeriv ℝ n f) atTop (ball x (R/2)) := fun u hu => hj.eventually (hd u hu)
  exact hcomp.tendsto_comp
    (hc.continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
    (tendsto_nhdsWithin_iff.mpr ⟨hy,hy.eventually (ball_mem_nhds _ (half_pos hR))⟩)

theorem HLimit.first (h : HLimit F f U) (hU : IsOpen U)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {x : E} (hx : x ∈ U) {y : ℕ → E} (hy : Tendsto y atTop (𝓝 x)) :
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
    Tendsto (fun k => fderiv ℝ (F (j k)) (y k)) atTop (𝓝 (fderiv ℝ f x)) := by
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  have eq (g : E → E) (z : E) :
      continuousMultilinearCurryFin1 ℝ E E (iteratedFDeriv ℝ 1 g z) = fderiv ℝ g z := by
    ext v
    simp [continuousMultilinearCurryFin1_apply,iteratedFDeriv_one_apply]
  have ht := (continuousMultilinearCurryFin1 ℝ E E).continuous.continuousAt.tendsto.comp
    (h.along hU hj hx hy 1)
  simpa only [Function.comp_def,eq] using ht

theorem HLimit.all (h : HLimit F f U) (hU : IsOpen U)
    {K : Set E} (hK : IsCompact K) (hsub : K ⊆ U) :
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
    ∀ n : ℕ, TendstoUniformlyOn (fun k => iteratedFDeriv ℝ n (F k))
       (iteratedFDeriv ℝ n f) atTop K := by
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  letI : IsScalarTower ℝ ℂ E :=
    ⟨fun r c v => by rw [Algebra.smul_def r c]; exact mul_smul (algebraMap ℝ ℂ r) c v⟩
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  intro n
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  apply compactSeqTest hK
  intro j hj y _ x hx hy
  have h' := analyticMulti hU (differentiableOn_of_compactComplexLimits hU h) x (hsub hx)
  have hc : ContDiffAt ℝ ∞ f x := h'.contDiffAt.restrict_scalars ℝ
  have ht := ((hc.continuousAt_iteratedFDeriv (k := n) (by simp)).tendsto.comp hy).dist
    (h.along hU hj (hsub hx) hy n)
  rw [dist_self] at ht
  exact ht.eventually (gt_mem_nhds hε)
end Hol


section Manifold
variable {Y : ComplexManifold}

theorem realAtlas (Y : ComplexManifold) :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := by
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  letI : IsScalarTower ℝ ℂ Y.model :=
    ⟨fun r c v => by rw [Algebra.smul_def r c]; exact mul_smul (algebraMap ℝ ℂ r) c v⟩
  apply isManifold_of_contDiffOn
  intro e w he hw
  have hh := HasGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℂ,Y.model)) he hw
  have hc : ContDiffOn ℂ ∞ (e.symm.trans w) (e.symm.trans w).source := by
    have hc : ContDiffOn ℂ ∞ (𝓘(ℂ,Y.model) ∘ (e.symm.trans w) ∘ 𝓘(ℂ,Y.model).symm)
        (𝓘(ℂ,Y.model).symm ⁻¹' (e.symm.trans w).source ∩ range 𝓘(ℂ,Y.model)) := hh.1
    simpa only [mfld_simps] using hc
  simpa only [mfld_simps] using hc.restrict_scalars ℝ

def HolChart (Y : ComplexManifold) (e : OpenPartialHomeomorph Y.carrier Y.model) : Prop :=
  MDifferentiableOn 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) e e.source ∧
  MDifferentiableOn 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) e.symm e.target

theorem standardChart (Y : ComplexManifold) (p : Y.carrier) : HolChart Y (chartAt Y.model p) :=
  ⟨(contMDiffOn_chart (I := 𝓘(ℂ,Y.model)) (n := ∞)).mdifferentiableOn (by simp),
    (contMDiffOn_chart_symm (I := 𝓘(ℂ,Y.model)) (n := ∞)).mdifferentiableOn (by simp)⟩

def ChartDomain {e w : OpenPartialHomeomorph Y.carrier Y.model}
    (f : Y.carrier → Y.carrier) := e.target ∩ (f ∘ e.symm) ⁻¹' w.source

theorem openChartDomain (e w : OpenPartialHomeomorph Y.carrier Y.model)
    {f : Y.carrier → Y.carrier} (hf : Continuous f) :
    IsOpen (e.target ∩ (f ∘ e.symm) ⁻¹' w.source) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  exact inter_mem (e.open_target.mem_nhds hz.1)
    (((hf.continuousAt).comp (e.continuousAt_symm hz.1)) (w.open_source.mem_nhds hz.2))

theorem chartD {e w : OpenPartialHomeomorph Y.carrier Y.model}
    (he : HolChart Y e) (hw : HolChart Y w)
    {f : Y.carrier → Y.carrier}
    (hf : MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) f)
    {z : Y.model} (hz : z ∈ e.target) (hfz : f (e.symm z) ∈ w.source) :
    DifferentiableAt ℂ (fun y => w (f (e.symm y))) z := by
  have hi := he.2.mdifferentiableAt (e.open_target.mem_nhds hz)
  have ho := hw.1.mdifferentiableAt (w.open_source.mem_nhds hfz)
  exact ((ho.comp (e.symm z) (hf _)).comp z hi).differentiableAt

theorem chartAnalytic {e w : OpenPartialHomeomorph Y.carrier Y.model}
    (he : HolChart Y e) (hw : HolChart Y w)
    {f : Y.carrier → Y.carrier}
    (hf : MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) f)
    {x : Y.carrier} (hx : x ∈ e.source) (hfz : f x ∈ w.source) :
    AnalyticAt ℂ (fun y => w (f (e.symm y))) (e x) := by
  refine analyticMulti (openChartDomain e w hf.continuous)
    (fun _ hz => (chartD he hw hf hz.1 hz.2).differentiableWithinAt)
    _ ⟨e.map_source hx,?_⟩
  simpa only [mem_preimage,Function.comp_apply,e.left_inv hx] using hfz
end Manifold
end ComplexFiberBundle.Geometry.Mabuchi
end
noncomputable section
open Filter Metric TopologicalSpace Set
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.ClosedAutomorphismSubgroupInDiff
namespace ComplexFiberBundle.Geometry.Mabuchi
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

section Diff
universe σ
variable {Y : ComplexManifold.{σ}} {g : ℕ → Diffeos Y} {f : Diffeos Y}

theorem movingOfSmooth [CompactSpace Y.carrier]
    (h : letI : TopologicalSpace (Diffeos Y) := smoothTopology Y
         Tendsto g atTop (𝓝 1)) :
    ConvergesMoving (fun n => (g n).val) (id : Y.carrier → Y.carrier) := by
  letI : TopologicalSpace (Diffeos Y) := smoothTopology Y
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  intro j hj y x hy
  apply tendsto_def.mpr
  intro U hU
  let e := chartAt Y.model x
  have hx : x ∈ e.source := mem_chart_source Y.model x
  have hs : e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    (e.continuousAt_symm (e.map_source hx)) (by rw [e.left_inv hx]; exact hU)
  obtain ⟨V,hV,hVo,hxV⟩ := _root_.mem_nhds_iff.mp hs
  obtain ⟨W,hW,hWo,hxW⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (e.open_source.mem_nhds hx) (e.continuousAt hx (hVo.mem_nhds hxV)))
  obtain ⟨K,hK,hxK,hKW⟩ := exists_compact_subset hWo hxW
  have hgen : {a : Diffeos Y | ∀ z ∈ K, a.val z ∈ e.source ∧ e (a.val z) ∈ V} ∈
      smoothGenerators Y :=
    ⟨x,x,K,hK,fun _ hz => (hW (hKW hz)).1,Or.inr (Or.inl ⟨V,hVo,rfl⟩)⟩
  have hopen := isOpen_generateFrom_of_mem hgen
  have hn := (h.comp hj).eventually (hopen.eventually_mem
    (show (1 : Diffeos Y) ∈ _ from fun z hz => hW (hKW hz)))
  filter_upwards [hn,hy.eventually (eventually_mem_nhds_iff.mpr
    (mem_interior_iff_mem_nhds.mp hxK))] with k hk hky
  have hh := hk (y k) (mem_of_mem_nhds hky)
  have hv := hV hh.2
  rw [mem_preimage,e.left_inv hh.1] at hv
  exact hv

theorem mapAndValue {A E : Type*} [TopologicalSpace A] [FirstCountableTopology A]
    [NormedAddCommGroup E] {a : ℕ → A → A} (h : ConvergesMoving a id)
    (e : OpenPartialHomeomorph A E) {K : Set A} (hK : IsCompact K) (hs : K ⊆ e.source) :
    (∀ᶠ n in atTop, MapsTo (a n) K e.source) ∧
    TendstoUniformlyOn (fun n x => e (a n x)) e atTop K := by
  constructor
  · apply compactSeqTest hK
    intro j hj y _ x hx hy
    exact (h j hj y x hy).eventually (e.open_source.eventually_mem (hs hx))
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    apply compactSeqTest hK
    intro j hj y _ x hx hy
    have h1 := (e.continuousAt (hs hx)).tendsto.comp hy
    have h2 := (e.continuousAt (hs hx)).tendsto.comp (h j hj y x hy)
    have hd := h1.dist h2
    rw [dist_self] at hd
    exact hd.eventually (gt_mem_nhds hε)

theorem movingHolLimit (p q : Y.carrier)
    (h : ConvergesMoving (fun n => (g n).val) f.val)
    (hh : ∀ n, g n ∈ automorphisms Y) (hc : Continuous f.val) :
    HLimit (fun n => inCharts Y p q (g n).val) (inCharts Y p q f.val)
      ((chartAt Y.model p).target ∩ (f.val ∘ (chartAt Y.model p).symm) ⁻¹'
        (chartAt Y.model q).source) := by
  let e := chartAt Y.model p
  let w := chartAt Y.model q
  intro K hK hs
  constructor
  · apply compactSeqTest hK
    intro j hj y _ x hx hy
    have ha := (e.continuousAt_symm (hs hx).1).tendsto.comp hy
    have hb := h j hj _ _ ha
    filter_upwards [hb.eventually (w.open_source.eventually_mem (hs hx).2),
      hy.eventually (e.open_target.eventually_mem (hs hx).1)] with k hk hky
    exact chartD (standardChart Y p) (standardChart Y q) (hh _).1 hky hk
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    apply compactSeqTest hK
    intro j hj y _ x hx hy
    have ha := (e.continuousAt_symm (hs hx).1).tendsto.comp hy
    have hb := h j hj _ _ ha
    have hd := ((w.continuousAt (hs hx).2).tendsto.comp
      (hc.continuousAt.tendsto.comp ha)).dist ((w.continuousAt (hs hx).2).tendsto.comp hb)
    rw [dist_self] at hd
    exact hd.eventually (gt_mem_nhds hε)

theorem smoothOfMoving (h : ConvergesMoving (fun n => (g n).val) f.val)
    (hh : ∀ n, g n ∈ automorphisms Y) (hc : Continuous f.val) :
    letI : TopologicalSpace (Diffeos Y) := smoothTopology Y
    Tendsto g atTop (𝓝 f) := by
  letI : TopologicalSpace (Diffeos Y) := smoothTopology Y
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  apply tendsto_nhds_generateFrom_iff.mpr
  rintro W ⟨p,q,K,hK,hsub,hW⟩ hmem
  let e := chartAt Y.model p
  let w := chartAt Y.model q
  have hlim := movingHolLimit p q h hh hc
  have hu := openChartDomain e w hc
  have test {L : Type σ} [TopologicalSpace L] (d : Diffeos Y → Y.carrier → L)
      (ht : ChartTest Y q K d W)
      (hd : ∀ (j : ℕ → ℕ), Tendsto j atTop atTop → ∀ (y : ℕ → Y.carrier) (x : Y.carrier),
        x ∈ K → f.val x ∈ w.source → Tendsto y atTop (𝓝 x) →
        Tendsto (fun k => d (g (j k)) (y k)) atTop (𝓝 (d f x))) :
      g ⁻¹' W ∈ atTop := by
    obtain ⟨V,hV,rfl⟩ := ht
    apply compactSeqTest hK
    intro j hj y _ x hx hy
    have ⟨hw,hv⟩ := hmem x hx
    exact ((h j hj y x hy).eventually (w.open_source.eventually_mem hw)).and
      ((hd j hj y x hx hw hy).eventually (hV.eventually_mem hv))
  have hyx (x : Y.carrier) (hx : x ∈ K) (hfx : f.val x ∈ w.source) :
      e x ∈ e.target ∩ (f.val ∘ e.symm) ⁻¹' w.source :=
    ⟨e.map_source (hsub hx), by simpa only [mem_preimage,Function.comp_apply,e.left_inv (hsub hx)] using hfx⟩
  rcases hW with hW|hW|⟨n,hW⟩
  · apply test _ hW
    intro j hj y x hx hfx hy
    exact hlim.first hu hj (hyx x hx hfx) ((e.continuousAt (hsub hx)).tendsto.comp hy)
  · apply test _ hW
    intro j hj y x hx hfx hy
    exact (w.continuousAt hfx).tendsto.comp (h j hj y x hy)
  · apply test _ hW
    intro j hj y x hx hfx hy
    exact hlim.along hu hj (hyx x hx hfx) ((e.continuousAt (hsub hx)).tendsto.comp hy) (n+2)

end Diff
end ComplexFiberBundle.Geometry.Mabuchi
end
noncomputable section
open Filter Metric TopologicalSpace Set
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.ClosedAutomorphismSubgroupInDiff
namespace ComplexFiberBundle.Geometry.Mabuchi
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

section Velocity
variable {Y : ComplexManifold} {g : ℕ → Diffeos Y}

/-- Components dz(X) in any holomorphic coordinate system, using the
preferred chart at the point as the model for its tangent space. -/
def component (Y : ComplexManifold) (X : Y.carrier → Y.model)
    (e : OpenPartialHomeomorph Y.carrier Y.model) (z : Y.model) : Y.model :=
  let x := e.symm z
  fderiv ℂ (fun y => e ((chartAt Y.model x).symm y)) (chartAt Y.model x x) (X x)

def difference (g : ℕ → Diffeos Y) (r : ℕ → ℝ) (e : OpenPartialHomeomorph Y.carrier Y.model)
    (j : ℕ) (z : Y.model) : Y.model :=
  (r j : ℂ)⁻¹ • (e ((g j).val (e.symm z)) - z)

def Velocity (g : ℕ → Diffeos Y) (r : ℕ → ℝ) (X : Y.carrier → Y.model) : Prop :=
  ∀ e : OpenPartialHomeomorph Y.carrier Y.model, HolChart Y e →
    DifferentiableOn ℂ (component Y X e) e.target ∧
    ∀ K : Set Y.carrier, IsCompact K → K ⊆ e.source →
      (∀ᶠ n in atTop, MapsTo (g n).val K e.source) ∧
      TendstoUniformlyOn (difference g r e) (component Y X e) atTop (e '' K) ∧
      (letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
       ∀ n : ℕ, TendstoUniformlyOn (fun k => iteratedFDeriv ℝ n (difference g r e k))
         (iteratedFDeriv ℝ n (component Y X e)) atTop (e '' K))

theorem extractVelocity [CompactSpace Y.carrier] (hh : ∀ j, g j ∈ automorphisms Y)
    (ht : letI : TopologicalSpace (Diffeos Y) := smoothTopology Y
          Tendsto g atTop (𝓝 1))
    (hne : ∀ n, g n ≠ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      ∃ X : Y.carrier → Y.model, (∃ x, X x ≠ 0) ∧ Velocity (g ∘ φ) r X := by
  let a := fun n : ℕ => ((g n).val : Y.carrier → Y.carrier)
  have hc := movingOfSmooth ht
  have hn (n : ℕ) : a n ≠ id := by
    intro h
    apply hne n
    exact Subtype.ext (Equiv.ext (congrFun h))
  obtain ⟨φ,hφ,r,hr,hz,hx,hv⟩ := existsNonzeroChartVelocity (E := Y.model) a
    (fun p q _ hp hq => chartAnalytic (standardChart Y p) (standardChart Y q)
      mdifferentiable_id hp hq)
    (fun n => (hh n).1.continuous) hn
    (fun p n _ hp hq => chartAnalytic (standardChart Y p) (standardChart Y p) (hh n).1 hp hq)
    (fun p _ hK hsub => (mapAndValue hc (chartAt Y.model p) hK hsub).1)
    (fun p _ hK hsub => (mapAndValue hc (chartAt Y.model p) hK hsub).2)
  let X := fun x : Y.carrier => chartVelocity (a ∘ φ) r (chartAt Y.model x) x
  refine ⟨φ,hφ,r,hr,hz,X,hx,?_⟩
  intro e he
  obtain ⟨hL,htrans⟩ := hv e (fun p _ hp hq => chartAnalytic (standardChart Y p) he
    mdifferentiable_id hp hq)
  have H : HLimit (difference (g ∘ φ) r e) (component Y X e) e.target := by
    intro K hK hsub
    have hK' := hK.image_of_continuousOn (e.symm.continuousOn.mono hsub)
    have hs : e.symm '' K ⊆ e.source := by
      rintro _ ⟨z,hz,rfl⟩
      exact e.map_target (hsub hz)
    obtain ⟨hm,hl⟩ := hL _ hK' hs
    constructor
    · filter_upwards [hm] with n hn
      intro z hzk
      exact ((chartD he he (hh (φ n)).1 (hsub hzk) (hn ⟨z,hzk,rfl⟩)).sub
        differentiableAt_id).const_smul _
    · rw [Metric.tendstoUniformlyOn_iff] at hl ⊢
      intro ε hε
      filter_upwards [hl ε hε] with n hn
      intro z hzk
      have h := hn (e.symm z) ⟨z,hzk,rfl⟩
      rw [htrans _ (e.map_target (hsub hzk)),e.right_inv (hsub hzk)] at h
      exact h
  refine ⟨differentiableOn_of_compactComplexLimits e.open_target H,?_⟩
  intro K hK hsub
  have hc' := hK.image_of_continuousOn (e.continuousOn.mono hsub)
  have hs' : e '' K ⊆ e.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact e.map_source (hsub hz)
  exact ⟨(hL K hK hsub).1,(H _ hc' hs').2,H.all e.open_target hc' hs'⟩

theorem velocityReal [CompactSpace Y.carrier] {X : Y.carrier → Y.model} {r : ℕ → ℝ} (hv : Velocity g r X) :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    let W : ∀ x : Y.carrier, TangentSpace 𝓘(ℝ,Y.model) x := fun x => X x
    (∀ p : Y.carrier, ContDiffOn ℝ ∞ (coords W p) (chartAt Y.model p).target) ∧
    FirstOrder (fun n => (g n).val) r W := by
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  letI : IsScalarTower ℝ ℂ Y.model :=
    ⟨fun r c v => by rw [Algebra.smul_def r c]; exact mul_smul (algebraMap ℝ ℂ r) c v⟩
  letI : CompleteSpace Y.model := FiniteDimensional.completeSpace ℂ Y.model
  let W : ∀ x : Y.carrier, TangentSpace 𝓘(ℝ,Y.model) x := fun x => X x
  have hcoord (p : Y.carrier) : EqOn (coords W p) (component Y X (chartAt Y.model p))
      (chartAt Y.model p).target := by
    intro z hz
    let x := (chartAt Y.model p).symm z
    have hd := (chartAnalytic (standardChart Y x) (standardChart Y p) mdifferentiable_id
      (mem_chart_source Y.model x) ((chartAt Y.model p).map_target hz)).differentiableAt
    have hd' : DifferentiableAt ℂ ((chartAt Y.model p) ∘ (chartAt Y.model x).symm)
        (chartAt Y.model x x) := hd
    unfold coords
    dsimp only
    rw [(hd'.hasFDerivAt.restrictScalars ℝ).fderiv]
    rfl
  constructor
  · intro p
    have hh := analyticMulti (chartAt Y.model p).open_target (hv _ (standardChart Y p)).1
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    apply ((hh z hz).contDiffAt.restrict_scalars ℝ).congr_of_eventuallyEq
    exact ((chartAt Y.model p).open_target.eventually_mem hz).mono fun _ hm => hcoord p hm
  intro j hj y x hy
  let e := chartAt Y.model x
  have hx : x ∈ e.source := mem_chart_source Y.model x
  obtain ⟨K,hK,hxK,hsub⟩ := exists_compact_subset e.open_source hx
  obtain ⟨ha,hb⟩ := hv e (standardChart Y x)
  obtain ⟨hm,hlim,_⟩ := hb K hK hsub
  have hky : ∀ᶠ k in atTop, y k ∈ K := hy (mem_interior_iff_mem_nhds.mp hxK)
  refine ⟨?_,?_⟩
  · filter_upwards [hj.eventually hm,hky] with k hk hky' using hk hky'
  have comp : TendstoUniformlyOn (fun k => difference g r e (j k)) (component Y X e)
      atTop (e '' K) := fun u hu => hj.eventually (hlim u hu)
  have h1 := (e.continuousAt hx).tendsto.comp hy
  have h2 : Tendsto (e ∘ y) atTop (𝓝[e '' K] (e x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h1,hky.mono fun k hk => ⟨y k,hk,rfl⟩⟩
  have ht := comp.tendsto_comp
    (ha.differentiableAt (e.open_target.mem_nhds (e.map_source hx))).continuousAt.continuousWithinAt h2
  have hc : component Y X e (e x) = X x := by
    simp only [component,e.left_inv hx,e]
    have hid : (fun z => chartAt Y.model x ((chartAt Y.model x).symm z)) =ᶠ[𝓝 (e x)] id :=
      (e.open_target.eventually_mem (e.map_source hx)).mono fun _ hz => e.right_inv hz
    rw [hid.fderiv_eq, fderiv_id]
    rfl
  rw [hc] at ht
  apply ht.congr'
  filter_upwards [hky] with k hk
  simp only [difference,Function.comp_apply,e.left_inv (hsub hk),← Complex.ofReal_inv]
  rfl

end Velocity
end ComplexFiberBundle.Geometry.Mabuchi
end
noncomputable section
open Filter Metric TopologicalSpace Set
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.ClosedAutomorphismSubgroupInDiff
namespace ComplexFiberBundle.Geometry.Mabuchi
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

theorem autOfG {Y : ComplexManifold} {G : Subgroup (Diffeos Y)}
    (hG : (G : Set (Diffeos Y)) ⊆ autZero Y)
    {f : Diffeos Y} (hf : f ∈ G) : f ∈ automorphisms Y := by
  obtain ⟨k,_,rfl⟩ := hG hf
  exact k.property

theorem diffPow_apply {Y : ComplexManifold} (g : Diffeos Y) (m : ℕ) (x : Y.carrier) :
    (g ^ m).val x = (g.val)^[m] x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ,Function.iterate_succ_apply]
    exact ih (g.val x)

/-- Li–Sheng Lemma 5.26. A sequence of nonidentity elements of the relatively
closed subgroup converging to the identity admits a nonzero infinitesimal
limit. Its integral curves give a smooth one-parameter group inside G.
All coordinate convergence is in the same compact-open derivatives used
in the definition of the topology on Diffeos. -/
theorem smallAutomorphismsYieldGroupFlow (Y : ComplexManifold) [CompactSpace Y.carrier]
    (G : Subgroup (Diffeos Y)) (hG : (G : Set (Diffeos Y)) ⊆ autZero Y)
    (hclosed : letI : TopologicalSpace (Diffeos Y) := smoothTopology Y
               IsClosed ((Subtype.val : ↥(autZero Y) → Diffeos Y) ⁻¹' (G : Set (Diffeos Y))))
    (g : ℕ → Diffeos Y) (hg : ∀ j, g j ∈ G) (hne : ∀ j, g j ≠ 1)
    (ht : letI : TopologicalSpace (Diffeos Y) := smoothTopology Y
          Tendsto g atTop (𝓝 1)) :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    letI : IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := realAtlas Y
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ r : ℕ → ℝ, (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0) ∧
      ∃ X : ∀ x : Y.carrier, TangentSpace 𝓘(ℝ,Y.model) x, (∃ x, X x ≠ 0) ∧
        ContMDiff 𝓘(ℝ,Y.model) (𝓘(ℝ,Y.model).prod 𝓘(ℝ,Y.model)) ∞
          (fun x => (⟨x,X x⟩ : TangentBundle 𝓘(ℝ,Y.model) Y.carrier)) ∧
        Velocity (g ∘ φ) r (fun x => X x) ∧
        ∃ Φ : ℝ → Diffeos Y, Φ 0 = 1 ∧ (∀ t s, Φ (t+s) = Φ t * Φ s) ∧
          (∀ x, IsMIntegralCurve (fun t => (Φ t).val x) X) ∧
          ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Y.model)) 𝓘(ℝ,Y.model) ∞
             (fun z : ℝ × Y.carrier => (Φ z.1).val z.2) ∧
          ∀ t, Φ t ∈ G := by
  letI : TopologicalSpace (Diffeos Y) := smoothTopology Y
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  letI : IsScalarTower ℝ ℂ Y.model :=
    ⟨fun r c v => by rw [Algebra.smul_def r c]; exact mul_smul (algebraMap ℝ ℂ r) c v⟩
  letI : FiniteDimensional ℝ Y.model := FiniteDimensional.trans ℝ ℂ Y.model
  letI : IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := realAtlas Y
  obtain ⟨φ,hφ,r,hr,hz,X,hx,hv⟩ := extractVelocity (fun j => autOfG hG (hg j)) ht hne
  let W : ∀ x : Y.carrier, TangentSpace 𝓘(ℝ,Y.model) x := fun x => X x
  obtain ⟨hd,hfo⟩ := velocityReal hv
  obtain ⟨F,h0,ha,hi,hdF,hs⟩ := compactFlow (X := W) hd
  let Φ : ℝ → Diffeos Y := fun t =>
    ⟨{ toFun := F t
       invFun := F (-t)
       left_inv := fun x => by rw [← ha,neg_add_cancel,h0]
       right_inv := fun x => by rw [← ha,add_neg_cancel,h0] },hdF t,hdF (-t)⟩
  have hpos (t : ℝ) (ht : 0 ≤ t) : Φ t ∈ G := by
    let a := fun k => g (φ k) ^ ⌊t / r k⌋₊
    have hag (k : ℕ) : a k ∈ G := G.pow_mem (hg (φ k)) _
    have hm : ConvergesMoving (fun k => (a k).val) (Φ t).val := by
      have he : (fun k => ((a k).val : Y.carrier → Y.carrier)) =
          (fun k => ((g (φ k)).val)^[⌊t / r k⌋₊]) :=
        funext (fun k => funext (fun x => diffPow_apply _ _ x))
      rw [he]
      exact eulerPowers h0 ha hi hs hfo hr hz ht
    have hc := smoothOfMoving hm (fun k => autOfG hG (hag k)) (hdF t).continuous
    exact (isClosed_in_diff Y G hG hclosed).mem_of_tendsto hc (Eventually.of_forall hag)
  refine ⟨φ,hφ,r,hr,hz,W,hx,smoothSection hd,hv,Φ,Subtype.ext (Equiv.ext h0),
    fun t s => Subtype.ext (Equiv.ext (ha t s)),hi,hs,?_⟩
  intro t
  rcases le_total 0 t with ht|ht
  · exact hpos t ht
  · have he : Φ t = (Φ (-t))⁻¹ := by
      apply Subtype.ext
      apply Equiv.ext
      intro x
      change F t x = F (- -t) x
      rw [neg_neg]
    rw [he]
    exact G.inv_mem (hpos _ (neg_nonneg.mpr ht))

end ComplexFiberBundle.Geometry.Mabuchi
end
