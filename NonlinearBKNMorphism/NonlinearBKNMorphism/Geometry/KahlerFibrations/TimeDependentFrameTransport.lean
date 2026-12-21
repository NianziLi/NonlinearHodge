import NonlinearBKNMorphism.Geometry.KahlerFibrations.HamiltonianLogLaw

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {ι : Type*} {H : LineAtlas n Y ι}


/-- Logarithmic velocity in each frame, already evaluated at the moving
endpoint. No time extension is imposed at either end of the isotopy. -/
structure FrameSpeed (H : LineAtlas n Y ι) (a : ℝ → Bihol n Y)
    (A : ι → Y → ℝ → ℂ) : Prop where
  regular : ∀ i (c : Patch n Y) x, x ∈ c.dom → ∀ t ∈ Icc (0 : ℝ) 1,
    (a t).e (c.param x) ∈ H.U i →
    ContDiffWithinAt ℝ ∞ (fun p : Coord n × ℝ => A i (c.param p.1) p.2)
       (univ ×ˢ Icc (0 : ℝ) 1) (x,t) ∧
    DifferentiableAt ℂ (fun z => A i (c.param z) t) x
  change : ∀ i j y t, t ∈ Icc (0 : ℝ) 1 → (a t).e y ∈ H.U i → (a t).e y ∈ H.U j →
    HasDerivWithinAt (fun s => H.τ i j ((a s).e y))
      ((A j y t - A i y t) * H.τ i j ((a t).e y)) (Icc 0 1) t

namespace FrameSpeed

private lemma primitive {G : Coord n → ℝ → ℂ} {U : Set (Coord n)} {u v : ℝ}
    (ho : IsOpen U)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry G) (U ×ˢ uIcc u v))
    (hh : ∀ t ∈ uIcc u v, ∀ x ∈ U, DifferentiableAt ℂ (fun y => G y t) x) :
    ContDiffOn ℂ ∞ (fun y => ∫ r in u..v, G y r) U := by
  have hd : ContinuousOn (fun p : Coord n × ℝ => fderiv ℂ (fun y => G y p.2) p.1)
      (U ×ˢ uIcc u v) := by
    let R := ContinuousLinearMap.restrictScalarsIsometry ℂ (Coord n) ℂ ℝ ℝ
    apply R.isEmbedding.isInducing.continuousOn_iff.mpr
    apply (ContDiffOn.fderiv_left (f := G) (n := 0) ho (hs.of_le (by simp))).continuousOn.congr
    intro p hp
    exact (hh _ hp.2 _ hp.1).fderiv_restrictScalars ℝ |>.symm
  apply NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_contDiffOn_complex ho
  intro x hx
  have d := hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := MeasureTheory.volume) (F := G) (𝕜 := ℂ) (ho.mem_nhds hx)
    (k := uIcc u v) (s := Ioc (min u v) (max u v)) isCompact_uIcc
    measurableSet_Ioc measure_Ioc_lt_top.ne Ioc_subset_Icc_self hs.continuousOn
    (fun t ht y hy => (hh t ht y hy).differentiableWithinAt) hd
  rcases le_total u v with h|h
  · simp only [min_eq_left h, max_eq_right h] at d
    simp only [intervalIntegral.integral_of_le h]
    exact d.differentiableAt.differentiableWithinAt
  · simp only [min_eq_right h, max_eq_left h] at d
    simp only [intervalIntegral.integral_of_ge h]
    exact d.neg.differentiableAt.differentiableWithinAt

variable {a : ℝ → Bihol n Y} {A : ι → Y → ℝ → ℂ}
  {i j : ι} {y : Y} {u v : ℝ}

private def expInt (A : ι → Y → ℝ → ℂ) (u v : ℝ) (i : ι) (y : Y) :=
  Complex.exp (∫ s in u..v, A i y s)

private lemma expInt_diff (G : ℝ → ℂ) (h : ContinuousOn G (uIcc u v))
    {r : ℝ} (hr : r ∈ uIcc u v) :
    HasDerivWithinAt (fun t => Complex.exp (∫ s in u..t, G s))
      (Complex.exp (∫ s in u..r, G s) * G r) (uIcc u v) r := by
  let : Fact (r ∈ uIcc u v) := ⟨hr⟩
  exact (intervalIntegral.integral_hasDerivWithinAt_right
    ((h.mono (uIcc_subset_uIcc left_mem_uIcc hr)).intervalIntegrable)
    (h.stronglyMeasurableAtFilter_nhdsWithin measurableSet_uIcc r) (h r hr)).cexp

private lemma gauge_integral (P G K : ℝ → ℂ)
    (hg : ContinuousOn G (uIcc u v)) (hk : ContinuousOn K (uIcc u v))
    (hp : ∀ r ∈ uIcc u v, HasDerivWithinAt P ((K r - G r) * P r) (uIcc u v) r) :
    P v * Complex.exp (∫ s in u..v, G s) = Complex.exp (∫ s in u..v, K s) * P u := by
  let F := fun t => (P t * Complex.exp (∫ s in u..t, G s)) / Complex.exp (∫ s in u..t, K s)
  have hF : ∀ r ∈ uIcc u v, HasFDerivWithinAt F (0 : ℝ →L[ℝ] ℂ) (uIcc u v) r := by
    intro r hr
    have hd : HasDerivWithinAt F 0 (uIcc u v) r := by
      have h := ((hp r hr).mul (expInt_diff G hg hr)).div
        (expInt_diff K hk hr) (Complex.exp_ne_zero _)
      convert h using 1
      simp only [Pi.mul_apply]
      ring
    simpa using hd.hasFDerivWithinAt
  have hn := (convex_uIcc (𝕜 := ℝ) u v).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fun _ => (0 : ℝ →L[ℝ] ℂ)) hF (C := 0) (fun _ _ => le_of_eq norm_zero)
    left_mem_uIcc right_mem_uIcc
  rw [zero_mul] at hn
  have h := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))
  simp only [F,intervalIntegral.integral_same, Complex.exp_zero, mul_one, div_one] at h
  rw [mul_comm _ (P u)]
  exact (div_eq_iff (Complex.exp_ne_zero _)).mp h

variable [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [BorelSpace Y]

private def covered (H : LineAtlas n Y ι) (a : ℝ → Bihol n Y)
    (u v : ℝ) (i : ι) (y : Y) := ∀ r ∈ uIcc u v, (a r).e y ∈ H.U i

private lemma time_cont (h : FrameSpeed H a A) (hc : uIcc u v ⊆ Icc (0 : ℝ) 1)
    (hi : covered H a u v i y) : ContinuousOn (A i y) (uIcc u v) := by
  obtain ⟨c, _, hy⟩ := smoothPatchCover (n := n) y
  obtain ⟨hx, he, _⟩ := readSpec c hy
  rw [← he] at hi ⊢
  intro r hr
  exact (h.regular i c _ hx r (hc hr) (hi r hr)).1.continuousWithinAt.comp
    (f := fun s => (reader c y,s)) (continuous_const.prodMk continuous_id).continuousWithinAt
    (fun _ hs => ⟨mem_univ _, hc hs⟩)

private lemma gauge (h : FrameSpeed H a A) (hc : uIcc u v ⊆ Icc (0 : ℝ) 1)
    (hi : covered H a u v i y) (hj : covered H a u v j y) :
    H.τ i j ((a v).e y) * expInt A u v i y =
      expInt A u v j y * H.τ i j ((a u).e y) :=
  gauge_integral (fun r => H.τ i j ((a r).e y)) (A i y) (A j y)
    (h.time_cont hc hi) (h.time_cont hc hj)
    (fun r hr => (h.change i j y r (hc hr) (hi r hr) (hj r hr)).mono hc)

omit [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [BorelSpace Y] in
private lemma regular_exp (h : FrameSpeed H a A) (hc : uIcc u v ⊆ Icc (0 : ℝ) 1)
    (c : Patch n Y) {x : Coord n} (hx : x ∈ c.dom)
    (hi : ∀ᶠ z in 𝓝 (c.param x), covered H a u v i z) :
    ContDiffAt ℂ ∞ (expInt A u v i ∘ c.param) x := by
  obtain ⟨U, hu, ho, he⟩ := mem_nhds_iff.mp
    ((c.openDom.eventually_mem hx).and ((c.hol _ hx).continuousAt.eventually hi))
  let G := fun z => A i (c.param z)
  have hh := primitive (G := G) (u := u) (v := v) ho
    (fun p hp => (h.regular i c _ (hu hp.1).1 _ (hc hp.2)
      ((hu hp.1).2 _ hp.2)).1.mono (Set.prod_mono (subset_univ _) hc))
    (fun t ht z hz => (h.regular i c z (hu hz).1 _ (hc ht) ((hu hz).2 _ ht)).2)
  exact (hh.contDiffAt (ho.mem_nhds he)).cexp

omit [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [BorelSpace Y] in
private lemma frames [CompactSpace Y] (H : LineAtlas n Y ι)
    (ha : ContinuousOn (fun p : ℝ × Y => (a p.1).e p.2) (Icc 0 1 ×ˢ univ))
    (hu : u ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ v in 𝓝[Icc (0 : ℝ) 1] u, ∀ y, ∃ i, ∀ᶠ z in 𝓝 y, covered H a u v i z := by
  have L : ∀ y, ∃ (i : ι) (B : Set Y), IsOpen B ∧ y ∈ B ∧
      ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] u, ∀ z ∈ B, (a s).e z ∈ H.U i := by
    intro y
    obtain ⟨i,hi⟩ := H.cover ((a u).e y)
    have he : ∀ᶠ p : ℝ × Y in 𝓝[Icc 0 1 ×ˢ univ] (u,y), (a p.1).e p.2 ∈ H.U i :=
      (ha (u,y) ⟨hu,mem_univ _⟩).eventually ((H.isOpen i).eventually_mem hi)
    rw [nhdsWithin_prod_eq, nhdsWithin_univ] at he
    obtain ⟨S,hS,U,hU,h⟩ := mem_prod_iff.mp he
    obtain ⟨B,hB,ho,hy⟩ := mem_nhds_iff.mp hU
    exact ⟨i,B,ho,hy, Filter.mem_of_superset hS (fun t ht z hz => @h (t,z) ⟨ht,hB hz⟩)⟩
  choose i B ho hy h using L
  obtain ⟨s,hcov⟩ := isCompact_univ.elim_finite_subcover B ho
    (fun y _ => Set.mem_iUnion.mpr ⟨y,hy y⟩)
  have he : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] u, ∀ j ∈ s, ∀ z ∈ B j, (a t).e z ∈ H.U (i j) :=
    (eventually_all_finset s).mpr (fun j _ => h j)
  obtain ⟨r,hr,h'⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [isOpen_Ioo.eventually_mem
    (show u ∈ Ioo (u-r) (u+r) from ⟨by linarith,by linarith⟩)] with v hv hv' y
  obtain ⟨j,hj,hB⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ y))
  refine ⟨i j,?_⟩
  filter_upwards [(ho j).eventually_mem hB] with z hz
  intro t ht
  have htv := Set.OrdConnected.uIcc_subset (s := Ioo (u-r) (u+r)) inferInstance
    (x := u) ⟨by linarith,by linarith⟩ hv ht
  exact h' (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [htv.1,htv.2] : dist t u < r)
    (Set.OrdConnected.uIcc_subset inferInstance hu hv' ht) j hj z hz

private lemma transport (h : FrameSpeed H a A) (hc : uIcc u v ⊆ Icc (0 : ℝ) 1)
    (hf : ∀ y, ∃ i, ∀ᶠ z in 𝓝 y, covered H a u v i z)
    (hu : ∃ L, HolLift H (a u) L) : ∃ L, HolLift H (a v) L := by
  obtain ⟨L,hl⟩ := hu
  choose k hk using hf
  let B := fun i j l y =>
    H.τ l j ((a v).e y) * expInt A u v l y * L i l y
  let N := fun i j y => B i j (k y) y
  have same : ∀ i j l y, y ∈ H.U i → (a v).e y ∈ H.U j → covered H a u v l y →
      N i j y = B i j l y := by
    intro i j l y hi hj hl'
    have hy := (hk y).self_of_nhds
    have ht := hl.2.2 i l i (k y) y hi (hl' _ left_mem_uIcc) hi (hy _ left_mem_uIcc)
    rw [LineFlow.diag hi,mul_one] at ht
    dsimp only [N,B]
    rw [ht, ← mul_assoc, mul_assoc _ (expInt _ _ _ _ _),
      ← h.gauge hc hl' hy, ← mul_assoc, H.cocycle l _ _ _ (hl' _ right_mem_uIcc)
        (hy _ right_mem_uIcc) hj]
  refine ⟨N,?_,?_,?_⟩
  · intro i j y hi hj
    have hy := (hk y).self_of_nhds
    exact mul_ne_zero (mul_ne_zero (H.nonzero _ _ _ (hy _ right_mem_uIcc) hj)
      (Complex.exp_ne_zero _)) (hl.1 i _ y hi (hy _ left_mem_uIcc))
  · intro i j c x hx hi hj
    have hq := hk (c.param x)
    have hy := hq.self_of_nhds
    have hs : ContDiffAt ℂ ∞ (B i j (k (c.param x)) ∘ c.param) x :=
      ((H.hol _ _ (move (a v) c) x hx (hy _ right_mem_uIcc) hj).mul
        (h.regular_exp hc c hx hq)).mul (hl.2.1 _ _ c x hx hi (hy _ left_mem_uIcc))
    apply hs.congr_of_eventuallyEq
    have hp := (c.hol _ hx).continuousAt
    filter_upwards [hp.eventually hq, hp.eventually ((H.isOpen i).eventually_mem hi),
      ((a v).e.continuous.continuousAt.comp hp).eventually ((H.isOpen j).eventually_mem hj)]
      with z hz hzi hzj
    exact same _ _ _ _ hzi hzj hz
  · intro i j i' j' y hi hj hi' hj'
    have hy := (hk y).self_of_nhds
    have ht := hl.2.2 i (k y) i' (k y) y hi (hy _ left_mem_uIcc) hi' (hy _ left_mem_uIcc)
    rw [LineFlow.diag (hy _ left_mem_uIcc), one_mul] at ht
    dsimp only [N,B]
    rw [mul_assoc _ (L _ _ _), ht, ← mul_assoc, ← mul_assoc,
      H.cocycle _ _ _ _ (hy _ right_mem_uIcc) hj hj']

omit [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [BorelSpace Y] in
private lemma start (H : LineAtlas n Y ι) (h0 : ∀ y, (a 0).e y = y) :
    ∃ L, HolLift H (a 0) L := by
  refine ⟨H.τ, ?_, ?_, ?_⟩
  · intro i j y hi hj
    rw [h0] at hj
    exact H.nonzero i j y hi hj
  · intro i j c x hx hi hj
    rw [h0] at hj
    exact H.hol i j c x hx hi hj
  · intro i j i' j' y hi hj hi' hj'
    rw [h0] at hj hj' ⊢
    rw [H.cocycle i i' j' _ hi hi' hj', H.cocycle i j j' _ hi hj hj']

/-- Transport on overlapping short subintervals. Each step glues the
local exponential multipliers before continuing to the next interval. -/
theorem lift [CompactSpace Y] (h : FrameSpeed H a A) (h0 : ∀ y, (a 0).e y = y)
    (ha : ContinuousOn (fun p : ℝ × Y => (a p.1).e p.2) (Icc 0 1 ×ˢ univ)) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∃ L, HolLift H (a t) L := by
  let J := Icc (0:ℝ) 1
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let P := fun t => ∃ L, HolLift H (a t) L
  have loc (u : J) : ∀ᶠ v : J in 𝓝 u, P u.val ↔ P v.val := by
    have ht : Tendsto (Subtype.val : J → ℝ) (𝓝 u) (𝓝[J] u.val) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
        Eventually.of_forall Subtype.property⟩
    filter_upwards [ht.eventually (frames H ha u.property)] with v hv
    have hs : uIcc u.val v.val ⊆ J :=
      Set.OrdConnected.uIcc_subset (s := Icc (0:ℝ) 1) inferInstance u.property v.property
    refine ⟨h.transport hs hv, h.transport ?_ ?_⟩
    · rw [uIcc_comm]; exact hs
    · unfold covered at hv ⊢
      rw [uIcc_comm]; exact hv
  let s : Set J := {t | P t.val}
  have op : IsOpen s := isOpen_iff_mem_nhds.mpr fun u hu =>
    (loc u).mono fun _ eq => eq.mp hu
  have cp : IsOpen sᶜ := isOpen_iff_mem_nhds.mpr fun u hu =>
    (loc u).mono fun _ eq hv => hu (eq.mpr hv)
  have all : s = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp cp,op⟩
    ⟨⟨0,left_mem_Icc.mpr zero_le_one⟩,start H h0⟩
  intro r hr
  show (⟨r,hr⟩ : J) ∈ s
  rw [all]
  exact mem_univ _

end FrameSpeed

end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
