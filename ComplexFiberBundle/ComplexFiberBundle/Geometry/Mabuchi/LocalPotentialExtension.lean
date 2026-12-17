import ComplexFiberBundle.Geometry.Mabuchi.StripApproximationData
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexRegularity
import ComplexFiberBundle.Geometry.Mabuchi.PotentialTimeCalculus
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Metric Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
open IntegralTransport MongeAmpere PotentialConnection
open private secondChain from ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

private theorem local_germ_cutoff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K D : Set E}
    (hK : IsCompact K) (hD : IsOpen D) (h : K ⊆ D) (f : E → ℝ)
    (hf : ∀ z ∈ D, ContDiffAt ℝ ∞ f z) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ D ∧
      ∀ z ∈ K, g =ᶠ[𝓝 z] f := by
  obtain ⟨r,hr,hsub⟩ := hK.exists_cthickening_subset_open hD h
  obtain ⟨χ,hχ,_,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_thickening (δ := r) (E := K)) (isClosed_cthickening (δ := r/2) (E := K))
    (cthickening_subset_thickening' hr (by linarith) K)
  have hc : tsupport χ ⊆ cthickening r K := by
    rw [tsupport,hs]
    exact closure_thickening_subset_cthickening _ _
  have ht : tsupport (χ * f) ⊆ tsupport χ := by
    apply closure_mono
    intro x hx
    exact fun h0 => hx (by simp [show χ x = 0 from h0])
  have hcp : HasCompactSupport χ := hK.cthickening.of_isClosed_subset (isClosed_tsupport χ) hc
  refine ⟨χ * f,contDiff_iff_contDiffAt.mpr ?_,hcp.mul_right,ht.trans (hc.trans hsub),?_⟩
  · intro x
    by_cases hx : x ∈ D
    · exact hχ.contDiffAt.mul (hf x hx)
    have h0 : x ∉ tsupport χ := fun a => hx (hsub (hc a))
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds h0] with y hy
    simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport χ from hy)]
  · intro x hx
    filter_upwards [closedBall_mem_nhds x (half_pos hr)] with y hy
    rw [Pi.mul_apply,(he y).mp (closedBall_subset_cthickening hx _ hy),one_mul]

private theorem strip_patch_germ (c : Patch n Y) {K D : Set (StripPoint n)}
    (hK : IsCompact K) (hD : IsOpen D) (h : K ⊆ D)
    (hs : ∀ p ∈ D, p.2 ∈ c.dom) (f : StripPoint n → ℝ)
    (hf : ∀ p ∈ D, ContDiffAt ℝ ∞ f p) :
    ∃ F : ℝ → Y → ℝ, SmoothAlong (n := n) univ F ∧
      ∀ p ∈ K, localPath c F =ᶠ[𝓝 p] f := by
  classical
  obtain ⟨g,hg,hc,ht,he⟩ := local_germ_cutoff hK hD h f hf
  let F := fun t y => if y ∈ chartSet c then g (t, reader c y) else 0
  let B := c.param '' (Prod.snd '' tsupport g)
  have hb : IsCompact B := by
    apply (hc.image continuous_snd).image_of_continuousOn
    rintro _ ⟨p,hp,rfl⟩
    exact (c.hol _ (hs p (ht hp))).continuousAt.continuousWithinAt
  have hbc : B ⊆ chartSet c :=
    image_mono (by rintro _ ⟨p,hp,rfl⟩; exact hs p (ht hp))
  have h0 (t : ℝ) (y : Y) (hy : y ∉ B) : F t y = 0 := by
    unfold F
    split
    · rename_i ha
      apply image_eq_zero_of_notMem_tsupport
      exact fun hx => hy ⟨_,⟨(t,reader c y),hx,rfl⟩,(readSpec c ha).2.1⟩
    · rfl
  refine ⟨F,?_,?_⟩
  · intro d p hp
    have hd : ContinuousAt (fun q : StripPoint n => d.param q.2) p :=
      (d.hol _ hp.2).continuousAt.comp continuousAt_snd
    apply ContDiffAt.contDiffWithinAt
    by_cases hy : d.param p.2 ∈ chartSet c
    · have hu : ContDiffAt ℝ ∞ (changeParam d c) p.2 := by
        apply contDiffAt_of_eventually_differentiableAt
        filter_upwards [d.openDom.mem_nhds hp.2,(d.hol _ hp.2).continuousAt.tendsto
          (c.openImage.mem_nhds hy)] with y hy₁ hy₂
        exact (transition_data d c hy₁ hy₂).2.1
      have hj : ContDiffAt ℝ ∞ (fun q : StripPoint n => (q.1,changeParam d c q.2)) p :=
        contDiffAt_fst.prodMk (hu.comp p contDiffAt_snd)
      apply (hg.contDiffAt.comp p hj).congr_of_eventuallyEq
      filter_upwards [hd.tendsto (c.openImage.mem_nhds hy)] with q hq
      have hqy : d.param q.2 ∈ chartSet c := hq
      simp only [F,hqy,↓reduceIte,Function.comp_apply,changeParam]
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hd.tendsto (hb.isClosed.isOpen_compl.mem_nhds (show d.param p.2 ∉ B from fun h => hy (hbc h)))] with q hq
      exact h0 _ _ hq
  · intro p hp
    refine EventuallyEq.trans ?_ (he p hp)
    have hm : ContinuousAt (Prod.snd : StripPoint n → Coord n) p := continuousAt_snd
    filter_upwards [hm.tendsto (c.openDom.mem_nhds (hs p (h hp)))] with q hq
    have hy : c.param q.2 ∈ chartSet c := ⟨q.2,hq,rfl⟩
    have hr : reader c (c.param q.2) = q.2 := (Classical.choose_spec (patchInverse c)).1 _ hq
    simp only [localPath,F,hy,↓reduceIte,hr]

variable [CompactSpace Y] [BorelSpace Y]

theorem extend_local_smooth (c : Patch n Y) (K : Set (Coord n))
    (hK : IsCompact K) {D : Set (Coord n)} (hD : IsOpen D)
    (hsub : K ⊆ D) (hs : D ⊆ c.dom)
    (f : Coord n → ℝ) (hf : ∀ z ∈ D, ContDiffAt ℝ ∞ f z) :
    ∃ F : Y → ℝ, SmoothPotential (n := n) F ∧ ∀ x ∈ K, F ∘ c.param =ᶠ[𝓝 x] f := by
  obtain ⟨F,hF,he⟩ := strip_patch_germ c
    ((isCompact_singleton (x := (0:ℝ))).prod hK)
    (isOpen_univ.prod hD) (fun _ hp => ⟨mem_univ _,hsub hp.2⟩)
    (fun _ hp => hs hp.2) (fun p => f p.2)
    (fun p hp => (hf _ hp.2).comp p contDiffAt_snd)
  refine ⟨F 0,smoothSlice hF univ_mem,?_⟩
  intro x hx
  have h : Tendsto (fun z => ((0:ℝ),z)) (𝓝 x) (𝓝 ((0:ℝ),x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact h.eventually (he (0,x) ⟨rfl,hx⟩)

private theorem mixed_affine_nonneg (H : StripPoint n → ℝ)
    {j : StripPoint n → StripPoint n} {L : StripPoint n →L[ℝ] StripPoint n}
    {d : ℝ} (hj : ContDiff ℝ ∞ j)
    (hj' : fderiv ℝ j = fun _ => L)
    (hL : ∀ a w, L (a,w) = (d*a,w)) {p : StripPoint n}
    (h : ContDiffAt ℝ ∞ H (j p) ∧ ∀ a b w, 0 ≤ mixedValue 0 H (j p) a b w)
    {G : StripPoint n → ℝ} (hg : G =ᶠ[𝓝 p] H ∘ j)
    (a b : ℝ) (w : Coord n) : 0 ≤ mixedValue 0 G p a b w := by
  unfold mixedValue
  rw [hg.fderiv.fderiv_eq,secondChain H j p h.1 hj.contDiffAt,
    secondChain H j p h.1 hj.contDiffAt,hj',fderiv_fun_const]
  simpa only [hL,Pi.zero_apply,zero_apply,map_zero,zero_add,mixedValue]
    using h.2 (d*a) (d*b) w

omit [BorelSpace Y] [CompactSpace Y] in
theorem extend_local_strip (c : Patch n Y) (K : Set (Coord n)) (hK : IsCompact K)
    {D : Set (Coord n)} (hD : IsOpen D) (hsub : K ⊆ D) (hs : D ⊆ c.dom)
    (H : ℝ × Coord n → ℝ)
    (hh : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ D, ContDiffAt ℝ ∞ H p ∧
      ∀ a b w, 0 ≤ mixedValue 0 H p a b w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ℝ → Y → ℝ, SmoothAlong (n := n) univ F ∧
      ∀ p ∈ Icc (0:ℝ) 1 ×ˢ K, |F p.1 (c.param p.2) - H p| ≤ ε ∧
        ∀ a b w, 0 ≤ mixedValue 0 (localPath c F) p a b w := by
  let B := Icc (0:ℝ) 1 ×ˢ K
  have hb : IsCompact B := isCompact_Icc.prod hK
  have hc : ContinuousOn H B := fun p hp =>
    (hh p ⟨hp.1,hsub hp.2⟩).1.continuousAt.continuousWithinAt
  obtain ⟨δ,hδ,he⟩ := Metric.uniformContinuousOn_iff.mp
    (hb.uniformContinuousOn_of_continuous hc) ε hε
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hδ (by norm_num : (0:ℝ) < 1/2))
  have hr₂ := (lt_min_iff.mp hr').2
  have hrδ := (lt_min_iff.mp hr').1
  let d := 1-2*r
  let L : StripPoint n →L[ℝ] StripPoint n :=
    (d • ContinuousLinearMap.fst ℝ ℝ (Coord n)).prod (ContinuousLinearMap.snd ℝ ℝ (Coord n))
  let j := fun p => L p + (r,0)
  have hj : ContDiff ℝ ∞ j := L.contDiff.add contDiff_const
  have hj' : fderiv ℝ j = fun _ => L := by
    funext p
    exact (L.hasFDerivAt.add_const (r,0)).fderiv
  have hL (a : ℝ) (w : Coord n) : L (a,w) = (d*a,w) := rfl
  have hje (p : StripPoint n) : j p = (d*p.1+r,p.2) := by
    change (d*p.1+r,p.2+0) = _
    rw [add_zero]
  have htime (p : StripPoint n) (hp : p ∈ B) : d*p.1+r ∈ Ioo (0:ℝ) 1 := by
    have hd : 0 < d := by dsimp [d]; linarith
    have hlo := mul_nonneg hd.le hp.1.1
    have hhi := mul_le_mul_of_nonneg_left hp.1.2 hd.le
    exact ⟨by linarith, by dsimp [d] at hhi ⊢; linarith⟩
  let V := j ⁻¹' (Ioo (0:ℝ) 1 ×ˢ D)
  have ho : IsOpen V := (isOpen_Ioo.prod hD).preimage hj.continuous
  have hinc : B ⊆ V := by
    intro p hp
    change j p ∈ Ioo (0:ℝ) 1 ×ˢ D
    rw [hje]
    exact ⟨htime p hp,hsub hp.2⟩
  have hdom (p : StripPoint n) (hp : p ∈ V) : p.2 ∈ c.dom := by
    change j p ∈ Ioo (0:ℝ) 1 ×ˢ D at hp
    rw [hje] at hp
    exact hs hp.2
  have hV (p : StripPoint n) (hp : p ∈ V) : j p ∈ Icc (0:ℝ) 1 ×ˢ D :=
    ⟨Ioo_subset_Icc_self hp.1,hp.2⟩
  obtain ⟨F,hF,hg⟩ := strip_patch_germ c hb ho hinc hdom (H ∘ j)
    (fun p hp => (hh _ (hV p hp)).1.comp p hj.contDiffAt)
  refine ⟨F,hF,fun p hp => ⟨?_,mixed_affine_nonneg H hj hj' hL
    (hh _ (hV p (hinc hp))) (hg p hp)⟩⟩
  have hmem : j p ∈ B := by
    rw [hje]
    exact ⟨Ioo_subset_Icc_self (htime p hp),hp.2⟩
  have hd : dist (j p) p < δ := by
    rw [hje,Prod.dist_eq]
    change max (dist (d*p.1+r) p.1) (dist p.2 p.2) < δ
    rw [dist_self,Real.dist_eq]
    refine max_lt (abs_lt.mpr ?_) hδ
    dsimp [d]
    constructor <;> nlinarith [hp.1.1,hp.1.2]
  change |localPath c F p - H p| ≤ ε
  rw [(hg p hp).eq_of_nhds, Function.comp_apply, ← Real.dist_eq]
  exact (he _ hmem p hp hd).le

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
