import ComplexFiberBundle.Geometry.Mabuchi.StripPullDifferential
import ComplexFiberBundle.Geometry.Mabuchi.StripSumUniform
import ComplexFiberBundle.Geometry.Mabuchi.StripOverlap
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open Filter Set Metric
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

namespace StripPull

open StripSum

private theorem uniform_map {E V H : Type} [MetricSpace E] [NormedAddCommGroup V]
    [NormedAddCommGroup H] {K : Set E} {f : E → V} {u : ℕ → E → V}
    (hK : IsCompact K) (h : TendstoUniformlyOn u f atTop K)
    (hc : ∀ j, ContinuousOn (u j) K) (P : E × V → H)
    (hP : ∀ x ∈ K, ContinuousAt P (x,f x)) :
    TendstoUniformlyOn (fun j x => P (x,u j x)) (fun x => P (x,f x)) atTop K := by
  have hf := h.continuousOn (Eventually.of_forall hc).frequently
  have hm : Moves K (fun j x => P (x,u j x)) (fun x => P (x,f x)) := by
    intro j hj x p hp hx ht
    exact (hP p hp).tendsto.comp (ht.prodMk_nhds (uniform_moves h hc j hj x p hp hx ht))
  exact hm.uniform hK fun p hp =>
    (hP p hp).comp_continuousWithinAt (f := fun x => (x,f x))
      (continuousWithinAt_id.prodMk (hf p hp))

variable {n : ℕ} {g : Coord n → Coord n} {p : StripPoint n}
    {A B : Coord n → Bilinear n} {f : StripPoint n → ℝ}
    {F : ℕ → StripPoint n → ℝ} {D K : Set (Coord n)}

theorem first (h : LocalApproximation A f D F) (hK : IsCompact K)
    (hg : ∀ z ∈ K, ContDiffAt ℝ ∞ g z) (hm : MapsTo g K D)
    (hdf : ∀ q ∈ Icc (0:ℝ) 1 ×ˢ D,
      HasFDerivWithinAt f (stripD f q) (Icc (0:ℝ) 1 ×ˢ (univ : Set (Coord n))) q) :
    TendstoUniformlyOn (fun j => fderiv ℝ (F j ∘ lift g)) (stripD (f ∘ lift g)) atTop
      (Icc (0:ℝ) 1 ×ˢ K) := by
  have hmap : MapsTo (lift g) (Icc (0:ℝ) 1 ×ˢ K) (Icc (0:ℝ) 1 ×ˢ D) :=
    fun _ hp => ⟨hp.1,hm hp.2⟩
  have hc (j : ℕ) : ContinuousOn (fderiv ℝ (F j) ∘ lift g) (Icc (0:ℝ) 1 ×ˢ K) :=
    fun p hp => ((smoothD (h.smooth j _ (hmap hp))).continuousAt.comp
      (smooth_lift (hg p.2 hp.2)).continuousAt).continuousWithinAt
  let P : StripPoint n × (StripPoint n →L[ℝ] ℝ) → (StripPoint n →L[ℝ] ℝ) :=
    fun w => w.2.comp (fderiv ℝ (lift g) w.1)
  have ht := uniform_map (isCompact_Icc.prod hK) ((h.first.comp (lift g)).mono hmap) hc P
    (fun p hp => continuousAt_snd.clm_comp
      ((smoothD (smooth_lift (hg p.2 hp.2))).continuousAt.comp continuousAt_fst))
  refine (ht.congr_right ?_).congr (Eventually.of_forall fun j p hp => ?_)
  · intro p hp
    exact (stripD_lift hp.1 (hg p.2 hp.2) (hdf _ (hmap hp))).symm
  · exact (fderiv_comp p ((h.smooth j _ (hmap hp)).differentiableAt (by simp))
      ((smooth_lift (hg p.2 hp.2)).differentiableAt (by simp))).symm

abbrev EndData (n : ℕ) :=
  (StripPoint n →L[ℝ] ℝ) × (Coord n →L[ℝ] Coord n →L[ℝ] ℝ)

def endMap (g : Coord n → Coord n) (w : Coord n × EndData n) :
    Coord n →L[ℝ] Coord n →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ (Coord n) (Coord n) ℝ
    (w.2.1.comp (ContinuousLinearMap.inr ℝ ℝ (Coord n)))).comp
      (fderiv ℝ (fderiv ℝ g) w.1) +
    w.2.2.bilinearComp (fderiv ℝ g w.1) (fderiv ℝ g w.1)

theorem endMap_apply (w : Coord n × EndData n) (a b : Coord n) :
    endMap g w a b =
      w.2.1 (0,fderiv ℝ (fderiv ℝ g) w.1 a b) +
      w.2.2 (fderiv ℝ g w.1 a) (fderiv ℝ g w.1 b) := rfl

theorem endMap_cont {z : Coord n} (hg : ContDiffAt ℝ ∞ g z) (v : EndData n) :
    ContinuousAt (endMap g) (z,v) := by
  apply continuousAt_clm_apply.mpr
  intro a
  apply continuousAt_clm_apply.mpr
  intro b
  simp only [endMap_apply]
  have h₁ : ContinuousAt (fun w : Coord n × EndData n => fderiv ℝ g w.1) (z,v) :=
    (smoothD hg).continuousAt.comp continuousAt_fst
  have h₂ : ContinuousAt (fun w : Coord n × EndData n => fderiv ℝ (fderiv ℝ g) w.1) (z,v) :=
    (smoothD (smoothD hg)).continuousAt.comp continuousAt_fst
  exact ((continuousAt_fst.comp continuousAt_snd).clm_apply
    (continuousAt_const.prodMk ((h₂.clm_apply continuousAt_const).clm_apply continuousAt_const))).add
    (((continuousAt_snd.comp continuousAt_snd).clm_apply
      (h₁.clm_apply continuousAt_const)).clm_apply (h₁.clm_apply continuousAt_const))

theorem ends (h : LocalApproximation A f D F) (hK : IsCompact K)
    (hg : ∀ z ∈ K, ContDiffAt ℝ ∞ g z) (hm : MapsTo g K D)
    (hdf : ∀ q ∈ Icc (0:ℝ) 1 ×ˢ D,
      HasFDerivWithinAt f (stripD f q) (Icc (0:ℝ) 1 ×ˢ (univ : Set (Coord n))) q)
    (hend : ∀ t, endTime t → ∀ z ∈ D, ContDiffAt ℝ ∞ (fun w => f (t,w)) z)
    (t : ℝ) (ht : endTime t) :
    TendstoUniformlyOn (fun j z => sliceH (F j ∘ lift g) (t,z))
      (fun z => sliceH (f ∘ lift g) (t,z)) atTop K := by
  have h₀ : t ∈ Icc (0:ℝ) 1 := by rcases ht with rfl | rfl <;> simp
  have hmap : MapsTo (fun z => (t,g z)) K (Icc (0:ℝ) 1 ×ˢ D) :=
    fun _ hz => ⟨h₀,hm hz⟩
  have hu := ((h.first.comp _).mono hmap).prodMk (((h.ends t ht).comp g).mono hm)
  have hc (j : ℕ) : ContinuousOn (fun z => (fderiv ℝ (F j) (t,g z),sliceH (F j) (t,g z))) K := by
    intro z hz
    have hs : ContDiffAt ℝ ∞ (F j) (t,g z) := h.smooth j _ (hmap hz)
    have hg' := (hg z hz).continuousAt
    exact (((smoothD hs).continuousAt.comp (f := fun w => (t,g w)) (continuousAt_const.prodMk hg')).prodMk
      ((smoothD (smoothD (slice_smooth hs))).continuousAt.comp (f := g) hg')).continuousWithinAt
  have hu' : TendstoUniformlyOn
      (fun j z => (fderiv ℝ (F j) (t,g z),sliceH (F j) (t,g z)))
      (fun z => (stripD f (t,g z),sliceH f (t,g z))) atTop K :=
    fun U hU => (hu U hU).diag_of_prod
  have hh := uniform_map hK hu' hc (endMap g) (fun z hz => endMap_cont (hg z hz) _)
  refine (hh.congr_right ?_).congr (Eventually.of_forall fun j z hz => ?_)
  · intro z hz
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    have he := second_smooth (hg z hz) (hend t ht (g z) (hm hz)) a b
    rw [stripD_space h₀ (hdf _ (hmap hz))] at he
    exact he.symm
  · apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    exact (slice_second (p := (t,z)) (hg z hz) (h.smooth j _ (hmap hz)) a b).symm

private theorem smooth_second_bound {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {u : E → H} {S : Set E}
    (hS : IsCompact S) (hu : ∀ x ∈ S, ContDiffAt ℝ ∞ u x) :
    ∃ C : ℝ, ∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C := by
  have hc : ContinuousOn (fderiv ℝ (fderiv ℝ u)) S :=
    fun x hx => (smoothD (smoothD (hu x hx))).continuousAt.continuousWithinAt
  exact hS.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ u)) hc

theorem bound (h : LocalApproximation A f D F) (hK : IsCompact K)
    (hg : ∀ z ∈ K, ContDiffAt ℝ ∞ g z) (hm : MapsTo g K D) :
    ∃ C : ℝ, ∀ j, ∀ p ∈ Icc (0:ℝ) 1 ×ˢ K,
      ‖fderiv ℝ (fderiv ℝ (F j ∘ lift g)) p‖ ≤ C := by
  have hmap : MapsTo (lift g) (Icc (0:ℝ) 1 ×ˢ K) (Icc (0:ℝ) 1 ×ˢ D) :=
    fun _ hp => ⟨hp.1,hm hp.2⟩
  have hc (j : ℕ) : ContinuousOn (fderiv ℝ (F j) ∘ lift g) (Icc (0:ℝ) 1 ×ˢ K) :=
    fun p hp => ((smoothD (h.smooth j _ (hmap hp))).continuousAt.comp
      (smooth_lift (hg p.2 hp.2)).continuousAt).continuousWithinAt
  have h₁ : ContinuousOn (fderiv ℝ (lift g)) (Icc (0:ℝ) 1 ×ˢ K) :=
    fun p hp => (smoothD (smooth_lift (hg p.2 hp.2))).continuousAt.continuousWithinAt
  have hT : IsCompact (Icc (0:ℝ) 1 ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨C,hC⟩ := StripSum.uniform_bound ((h.first.comp (lift g)).mono hmap) hT hc
  obtain ⟨R,hR⟩ := h.bound
  obtain ⟨M,hM⟩ := hT.exists_bound_of_continuousOn h₁
  obtain ⟨N,hN⟩ := smooth_second_bound (u := lift g) hT fun q hq => smooth_lift (hg q.2 hq.2)
  refine ⟨|C| * |N| + |R| * |M| * |M|,fun j p hp => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
  intro a b
  rw [second_smooth (smooth_lift (hg p.2 hp.2)) (h.smooth j _ (hmap hp))]
  refine (norm_add_le _ _).trans ?_
  have hu : ‖fderiv ℝ (F j) (lift g p)‖ ≤ |C| := (hC j p hp).trans (le_abs_self _)
  have hv := (hR j _ (hmap hp)).trans (le_abs_self _)
  have hs := (hM p hp).trans (le_abs_self _)
  have ht := (hN p hp).trans (le_abs_self _)
  calc
    _ ≤ |C| * (|N| * ‖a‖ * ‖b‖) + |R| * (|M| * ‖a‖) * (|M| * ‖b‖) :=
      add_le_add (ContinuousLinearMap.le_of_opNorm_le_of_le _ hu
        (ContinuousLinearMap.le_of_opNorm₂_le_of_le _ ht le_rfl le_rfl))
        (ContinuousLinearMap.le_of_opNorm₂_le_of_le _ hv
          (ContinuousLinearMap.le_of_opNorm_le _ hs a)
          (ContinuousLinearMap.le_of_opNorm_le _ hs b))
    _ = _ := by ring

open ComplexFiberBundle.Geometry.Mabuchi.MongeAmpere
open private complexLinearDerivative secondChain from
  ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry
open private stripChange change_first change_second complex_change_second from ComplexFiberBundle.Geometry.Mabuchi.StripOverlap

/-- The coordinate Hessian terms from the transition cancel when evaluated
on the two real directions forming the complex line. -/
theorem mixed (hg : ContDiffAt ℂ ∞ g p.2) (hf : ContDiffAt ℝ ∞ f (lift g p))
    (hB : ∀ a b, B p.2 a b = A (g p.2) (fderiv ℝ g p.2 a) (fderiv ℝ g p.2 b))
    (r s : ℝ) (w : Coord n) :
    mixedValue B (f ∘ lift g) p r s w =
      mixedValue A f (lift g p) r s (fderiv ℝ g p.2 w) := by
  have hgc := hg.restrict_scalars ℝ
  have h₁ : ContDiffAt ℂ 1 g p.2 := hg.of_le (by simp)
  have hh : ∀ᶠ x in 𝓝 p.2, DifferentiableAt ℂ g x :=
    (h₁.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by simp)
  have ht : ContDiffAt ℝ ∞ (stripChange g) p := smooth_lift hgc
  have hs : ContDiffAt ℝ ∞ f (stripChange g p) := hf
  have hneg : ((0:ℝ), -fderiv ℝ (fderiv ℝ g) p.2 w w) =
      - ((0:ℝ), fderiv ℝ (fderiv ℝ g) p.2 w w) := by simp
  change mixedValue B (f ∘ stripChange g) p r s w =
      mixedValue A f (stripChange g p) r s (fderiv ℝ g p.2 w)
  unfold mixedValue
  rw [secondChain f (stripChange g) p hs ht,secondChain f (stripChange g) p hs ht,
    change_first (hgc.differentiableAt (by simp)),change_first (hgc.differentiableAt (by simp)),
    change_second hgc,change_second hgc,complex_change_second hgc hh,hneg,map_neg,
    hB,complexLinearDerivative (hg.differentiableAt (by simp))]
  unfold stripChange
  ring

private theorem rescale {ε M : ℝ} (he : 0 < ε) (r s : ℝ) (w : Coord n)
    (u : Coord n →L[ℝ] Coord n) (hu : ‖u‖ ≤ M) :
    ε / (M^2 + 1) * (r^2 + s^2 + ‖u w‖^2) ≤ ε * (r^2 + s^2 + ‖w‖^2) := by
  have h₁ := u.le_of_opNorm_le hu w
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  have h₃ : r^2 + s^2 + ‖u w‖^2 ≤ (M^2 + 1) * (r^2 + s^2 + ‖w‖^2) := by
    nlinarith only [h₂,sq_nonneg (M*r),sq_nonneg (M*s),sq_nonneg ‖w‖]
  have h₄ : 0 < M^2 + 1 := by positivity
  refine (mul_le_mul_of_nonneg_left h₃ (div_nonneg he.le h₄.le)).trans ?_
  rw [← mul_assoc,div_mul_cancel₀ _ h₄.ne']

theorem lower (h : LocalApproximation A f D F) (hK : IsCompact K)
    (hg : ∀ z ∈ K, ContDiffAt ℂ ∞ g z) (hm : MapsTo g K D)
    (hB : ∀ z ∈ K, ∀ a b, B z a b = A (g z) (fderiv ℝ g z a) (fderiv ℝ g z b))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ p ∈ Icc (0:ℝ) 1 ×ˢ K, ∀ (r s : ℝ) (w : Coord n),
      -(ε * (r^2 + s^2 + ‖w‖^2)) ≤ mixedValue B (F j ∘ lift g) p r s w := by
  have hc : ContinuousOn (fderiv ℝ g) K :=
    fun z hz => (smoothD ((hg z hz).restrict_scalars ℝ)).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hc
  filter_upwards [h.lower (ε / (M^2 + 1)) (by positivity)] with j hj
  intro p hp r s w
  have hx : lift g p ∈ Icc (0:ℝ) 1 ×ˢ D := ⟨hp.1,hm hp.2⟩
  rw [mixed (hg p.2 hp.2) (h.smooth j _ hx) (hB p.2 hp.2)]
  exact (neg_le_neg (rescale he r s w _ (hM p.2 hp.2))).trans (hj _ hx r s _)

end StripPull

/-- The closed-strip approximation estimates transport to every compact
part of an overlapping holomorphic chart, including the one-sided first
derivatives, endpoint spatial Hessians and interior pointwise tests. -/
theorem LocalApproximation.pull {n : ℕ}
    {A B : Coord n → Bilinear n} {f : StripPoint n → ℝ}
    {F : ℕ → StripPoint n → ℝ} {D K : Set (Coord n)}
    (h : LocalApproximation A f D F) (hK : IsCompact K) {g : Coord n → Coord n}
    (hg : ∀ z ∈ K, ContDiffAt ℂ ∞ g z) (hg' : MapsTo g K D)
    (hB : ∀ z ∈ K, ∀ a b, B z a b = A (g z) (fderiv ℝ g z a) (fderiv ℝ g z b))
    (hgInv : ∀ z ∈ K, ∃ k : Coord n → Coord n, ContDiffAt ℂ ∞ k (g z) ∧ k (g z) = z ∧
      ∀ᶠ y in 𝓝 (g z), g (k y) = y)
    (hdf : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ D, HasFDerivWithinAt f (stripD f p)
      (Icc (0:ℝ) 1 ×ˢ (univ : Set (Coord n))) p)
    (hD : IsOpen D)
    (hend : ∀ t, endTime t → ∀ z ∈ D, ContDiffAt ℝ ∞ (fun w => f (t,w)) z) :
    LocalApproximation B (fun p => f (p.1,g p.2)) K (fun j p => F j (p.1,g p.2)) := by
  have hr (z) (hz : z ∈ K) := (hg z hz).restrict_scalars ℝ
  have hm : MapsTo (StripPull.lift g) (Icc (0:ℝ) 1 ×ˢ K) (Icc (0:ℝ) 1 ×ˢ D) :=
    fun _ hp => ⟨hp.1,hg' hp.2⟩
  exact ⟨fun j p hp => (h.smooth j _ (hm hp)).comp p (StripPull.smooth_lift (hr p.2 hp.2)),
    (h.value.comp _).mono hm, StripPull.first h hK hr hg' hdf,
    StripPull.bound h hK hr hg', StripPull.ends h hK hr hg' hdf hend,
    fun p hp => StripPull.space h hp.1 (hr p.2 hp.2) (hg' hp.2) (hgInv p.2 hp.2) hdf hD,
    StripPull.lower h hK hg hg' hB⟩

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
