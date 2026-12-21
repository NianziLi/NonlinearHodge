import NonlinearBKNMorphism.Cohomology.Transgression.GlobalPushforward

/-!
# Constant and positive fiber volumes

A closed degree-zero pushforward is locally constant. For a surjective
map, a partition weight is positive somewhere on every fiber. When
the coefficient agrees with the reference orientation, the corresponding
integral is positive and all the others are nonnegative.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.FiberAtlas

open MeasureTheory Set Filter Coupling.Global SubmersionAtlas
open scoped Topology ContDiff Manifold

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]
    [MeasurableSpace B] [MeasurableSpace V] [BorelSpace V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [MeasurableSpace X]
    [TopologicalSpace S] [ChartedSpace B S] {k : ℕ}
    {f : X → S} {O α : Subfibrations.TwoForm (B × V) X}
    {e : Module.Basis (Fin (2*k)) ℝ V}
    (A : FiberAtlas f e O)

omit [FiniteDimensional ℝ B] [MeasurableSpace B] in
private theorem zero_form_derivative {T : B → B [⋀^Fin 0]→L[ℝ] ℝ} {y : B}
    (hs : DifferentiableAt ℝ T y) (hd : extDeriv T y = 0) (v : Fin 0 → B) :
    DifferentiableAt ℝ (fun z => T z v) y ∧ fderiv ℝ (fun z => T z v) y = 0 := by
  refine ⟨(ContinuousAlternatingMap.apply ℝ B ℝ v).differentiableAt.comp y hs, ?_⟩
  apply ContinuousLinearMap.ext
  intro u
  have h := extDeriv_apply hs ![u]
  rw [hd, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul,
    show (0 : Fin 1).removeNth ![u] = v from Subsingleton.elim _ _] at h
  exact h.symm

/-- Closedness of the degree-zero pushforward gives a volume constant
on each connected component. -/
theorem volume_locallyConstant_of_zero (hα : Subfibrations.SmoothTwo α)
    (hd : ∀ s y, y ∈ (A.q s).target →
      extDeriv ((A.atlas s).chartPush (l := 0) e O (powerField α k)) y = 0) :
    IsLocallyConstant (A.volume α) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro s
  let c := A.q s
  let T := (A.atlas s).chartPush (l := 0) e O (powerField α k)
  let v : Fin 0 → B := fun i => i.elim0
  have hT := (A.orients s).chartPush_smooth (l := 0) (A.regular_power hα k s)
  have h (y : B) (hy : y ∈ c.target) :
      DifferentiableAt ℝ (fun z => T z v) y ∧ fderiv ℝ (fun z => T z v) y = 0 :=
    zero_form_derivative ((hT.contDiffAt (c.open_target.mem_nhds hy)).differentiableAt
      (by simp)) (hd s y hy) v
  have he (t : S) (ht : t ∈ c.source) : A.volume α t = T (c t) v := by
    have hp := A.volume_chart hα s (c t) (c.map_source ht)
    rw [show (A.q s).symm (c t) = t from c.left_inv ht, fiberVolume_eq] at hp
    exact hp.trans ((A.orients s).chartPush_apply v (A.regular_power hα k s)
      (c.map_source ht)).symm
  have hs := A.mem s
  obtain ⟨r, hr, hu⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds (c.map_source hs))
  have hD : DifferentiableOn ℝ (fun z => T z v) (Metric.ball (c s) r) :=
    fun y hy => (h y (hu hy)).1.differentiableWithinAt
  have hz : EqOn (fderiv ℝ (fun z => T z v)) 0 (Metric.ball (c s) r) :=
    fun y hy => (h y (hu hy)).2
  filter_upwards [c.open_source.mem_nhds hs, (c.continuousAt hs).preimage_mem_nhds
    (Metric.ball_mem_nhds (c s) hr)] with t ht ht'
  rw [he t ht, he s hs]
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero
    (convex_ball (c s) r).isPreconnected hD hz ht' (Metric.mem_ball_self hr)

theorem volume_constant_of_zero [PreconnectedSpace S] (hα : Subfibrations.SmoothTwo α)
    (hd : ∀ s y, y ∈ (A.q s).target →
      extDeriv ((A.atlas s).chartPush (l := 0) e O (powerField α k)) y = 0)
    (s t : S) : A.volume α s = A.volume α t :=
  (A.volume_locallyConstant_of_zero hα hd).apply_eq_of_preconnectedSpace s t

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] [ChartedSpace B S] in
private theorem positive_integral {μ : Measure X} {τ : Measure B} {ν : Measure V}
    [ν.IsAddHaarMeasure] {q : OpenPartialHomeomorph S B}
    (P : SubmersionAtlas μ τ ν f q) (surj : Function.Surjective f)
    {h : Fin P.count → B × V → ℝ} (hr : P.RegularCoeff h)
    (s : S) (hs : s ∈ q.source)
    (hp : ∀ i z, (q s, z) ∈ (P.patch i).chart.target → 0 < h i (q s, z)) :
    0 < P.fiberIntegral h (q s) := by
  have hn (i : Fin P.count) (z : V) : 0 ≤ P.localize h i (q s, z) := by
    let c := (P.patch i).chart
    by_cases ht : (q s, z) ∈ c.target
    · have hw : P.cutoff i (q s, z) = P.weight i (c.symm (q s, z)) := by
        simpa only [show (P.patch i).chart (c.symm (q s, z)) = (q s, z) from c.right_inv ht]
          using P.cutoff_eq i _ (c.map_target ht)
      rw [localize, hw]
      exact mul_nonneg (P.nonneg _ _) (hp i z ht).le
    · exact le_of_eq (not_not.mp fun hn =>
        ht ((P.localize_supported h i).2 (subset_tsupport _ hn))).symm
  obtain ⟨x, hx⟩ := surj s
  have hpart := P.partition x (by rw [hx]; exact hs)
  obtain ⟨j, hj⟩ : ∃ j, 0 < P.weight j x := by
    by_contra! hle
    have hsum := Finset.sum_nonpos (s := Finset.univ) fun i _ => hle i
    rw [hpart] at hsum
    exact not_le_of_gt zero_lt_one hsum
  have hm := P.support j (subset_tsupport _ hj.ne')
  let z := ((P.patch j).chart x).2
  have he : (P.patch j).chart x = (q s, z) :=
    Prod.ext ((P.projects j x hm).trans (by rw [hx])) rfl
  have ht : (q s, z) ∈ (P.patch j).chart.target := he ▸ (P.patch j).chart.map_source hm
  have hv : 0 < P.localize h j (q s, z) := by
    have hw := P.cutoff_eq j x hm
    rw [he] at hw
    rw [localize, hw]
    exact mul_pos hj (hp j z ht)
  have hc : Continuous fun w => P.localize h j (q s, w) := by
    apply continuous_iff_continuousAt.mpr
    intro w
    exact (hr.localize j (q s, w) (q.map_source hs)).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)
  unfold fiberIntegral integrate slice
  refine Finset.sum_pos' (fun i _ => integral_nonneg (hn i)) ⟨j, Finset.mem_univ _, ?_⟩
  exact integral_pos_of_integrable_nonneg_ne_zero hc
    ((P.localize_supported h).integrable hr.localize (q.map_source hs) j) (hn j) hv.ne'

/-- Positivity for any other smooth form with the same vertical orientation. -/
theorem volume_pos_of_compatible (surj : Function.Surjective f)
    (hα : Subfibrations.SmoothTwo α)
    (hsign : ∀ s i t, t ∈ ((A.atlas s).patch i).chart.target → t.1 ∈ (A.q s).target →
      (A.atlas s).orientation e α i t = (A.atlas s).orientation e O i t) (s : S) :
    0 < A.volume α s := by
  rw [A.volume_apply hα s]
  refine positive_integral (A.atlas s) surj ((A.orients s).volume_regular hα)
    s (A.mem s) ?_
  intro i z ht
  have hy := (A.q s).map_source (A.mem s)
  have hs := hsign s i _ ht hy
  have hn := (A.orients s).2 i _ ht hy
  unfold volumeCoeff
  rw [← hs]
  unfold orientation at hs ⊢
  rcases lt_trichotomy ((A.atlas s).verticalCoeff e α i (A.q s s, z)) 0 with h | h | h
  · rw [Real.sign_of_neg h, neg_one_mul]
    exact neg_pos.mpr h
  · rw [h, Real.sign_zero] at hs
    rcases lt_or_gt_of_ne hn with hh | hh
    · rw [Real.sign_of_neg hh] at hs
      norm_num at hs
    · rw [Real.sign_of_pos hh] at hs
      norm_num at hs
  · rw [Real.sign_of_pos h, one_mul]
    exact h

theorem volume_nonzero_of_compatible (surj : Function.Surjective f)
    (hα : Subfibrations.SmoothTwo α)
    (hsign : ∀ s i t, t ∈ ((A.atlas s).patch i).chart.target → t.1 ∈ (A.q s).target →
      (A.atlas s).orientation e α i t = (A.atlas s).orientation e O i t) (s : S) :
    A.volume α s ≠ 0 :=
  (A.volume_pos_of_compatible surj hα hsign s).ne'

/-- A surjective submersion has positive volume for its orienting form. -/
theorem volume_pos (surj : Function.Surjective f) (s : S) : 0 < A.volume O s :=
  A.volume_pos_of_compatible surj (A.orients s).1 (fun _ _ _ _ _ => rfl) s

end NonlinearBKNMorphism.Bochner.FiberAtlas

