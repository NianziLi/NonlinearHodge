import ComplexFiberBundle.Geometry.PeriodMaps.DegreeOneHodgeComparison
import ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitiveDistributionalLimit

noncomputable section

open Filter Topology Set
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology

set_option maxHeartbeats 2700000


private def realX : Coord 1 →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.proj 0)

private def realY : Coord 1 →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.proj 0)

private def planeArea : Bilinear 1 :=
  realX.smulRight realY - realY.smulRight realX

private lemma area_apply (a b : Coord 1) : planeArea a b =
    (a 0).re * (b 0).im - (a 0).im * (b 0).re := rfl

private lemma area_rotate (a b : Coord 1) :
    planeArea (Complex.I • a) (Complex.I • b) = planeArea a b := by
  simp only [area_apply,Pi.smul_apply,smul_eq_mul,Complex.I_mul_re,Complex.I_mul_im]
  ring

private lemma coord_eq (a : Coord 1) : a = (a 0) • (1 : Coord 1) := by
  funext i
  rw [Subsingleton.elim i (0:Fin 1)]
  simp

private lemma area_pos {a : Coord 1} (ha : a ≠ 0) :
    0 < planeArea a (Complex.I • a) := by
  have h : a 0 ≠ 0 := by
    intro h
    apply ha
    rw [coord_eq a,h,zero_smul]
  simpa [area_apply,Complex.normSq_apply] using Complex.normSq_pos.mpr h

private lemma area_change (L : Coord 1 →L[ℂ] Coord 1) (a b : Coord 1) :
    planeArea (L a) (L b) = Complex.normSq (L 1 0) * planeArea a b := by
  have ha : L a = a 0 • L 1 := by rw [← map_smul, ← coord_eq a]
  have hb : L b = b 0 • L 1 := by rw [← map_smul, ← coord_eq b]
  rw [ha,hb]
  simp only [area_apply,Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring


private lemma area_cycle (L : Coord 1 →L[ℝ] ℝ) (a b c : Coord 1) :
    L a * planeArea b c + L b * planeArea c a + L c * planeArea a b = 0 := by
  have h : planeArea b c • a + planeArea c a • b + planeArea a b • c = 0 := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    apply Complex.ext <;>
      simp only [Pi.add_apply,Pi.smul_apply,Pi.zero_apply,Complex.add_re,Complex.add_im,
        Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.zero_re,
        Complex.zero_im,area_apply] <;> ring
  have e := congrArg L h
  simpa only [map_add,map_smul,smul_eq_mul,map_zero,mul_comm] using e

private lemma area_closed {A : Coord 1 → Bilinear 1} {u : Coord 1 → ℝ}
    {z : Coord 1} (hu : ContDiffAt ℝ ∞ u z)
    (he : A =ᶠ[𝓝 z] fun t => u t • planeArea) (a b c : Coord 1) :
    fderiv ℝ A z a b c + fderiv ℝ A z b c a + fderiv ℝ A z c a b = 0 := by
  let _ : IsBoundedSMul ℝ (Bilinear 1) := NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := Bilinear 1)
  have h : HasFDerivAt (fun y => u y • planeArea) ((fderiv ℝ u z).smulRight planeArea) z :=
    HasFDerivAt.smul_const (hu.differentiableAt (by simp)).hasFDerivAt planeArea
  rw [he.fderiv_eq, h.fderiv]
  exact area_cycle (fderiv ℝ u z) a b c


private def jacSize (g : Coord 1 → Coord 1) (x : Coord 1) : ℝ :=
  Complex.normSq (fderiv ℂ g x 1 0)

private lemma jac_comp {g k l : Coord 1 → Coord 1} {x : Coord 1}
    (hg : DifferentiableAt ℂ g x) (hk : DifferentiableAt ℂ k (g x))
    (he : l =ᶠ[𝓝 x] k ∘ g) :
    jacSize l x = jacSize k (g x) * jacSize g x := by
  unfold jacSize
  rw [he.fderiv_eq, fderiv_comp x hk hg, ContinuousLinearMap.comp_apply]
  have e : fderiv ℂ k (g x) (fderiv ℂ g x 1) =
      (fderiv ℂ g x 1 0) • fderiv ℂ k (g x) 1 := by
    rw [← map_smul, ← coord_eq]
  rw [e,Pi.smul_apply,smul_eq_mul,map_mul,mul_comm]

variable {C : Type} [TopologicalSpace C] [ChartedSpace (Coord 1) C] [MeasurableSpace C]

variable [IsManifold 𝓘(ℂ, Coord 1) ∞ C]

private lemma jac_pos (c d : Patch 1 C) {x : Coord 1}
    (hx : x ∈ c.dom) (hi : c.param x ∈ chartSet d) :
    0 < jacSize (changeParam c d) x := by
  obtain ⟨hy,hg,he⟩ := transition_data c d hx hi
  have hv : d.param (changeParam c d x) ∈ chartSet c := ⟨x,hx,he.self_of_nhds⟩
  have hk := (transition_data d c hy hv).2.1
  have eq : id =ᶠ[𝓝 x] (changeParam d c) ∘ changeParam c d := by
    filter_upwards [c.openDom.mem_nhds hx,he] with y hy' he'
    change y = reader c (d.param (changeParam c d y))
    rw [← he']
    exact ((Classical.choose_spec (patchInverse c)).1 y hy').symm
  have e := jac_comp hg hk eq
  have h1 : jacSize id x = 1 := by simp [jacSize]
  exact lt_of_le_of_ne (Complex.normSq_nonneg _) (fun hz => by
    rw [h1, ← hz, mul_zero] at e
    exact one_ne_zero e)


private lemma jac_smooth {g : Coord 1 → Coord 1} {x : Coord 1}
    (hg : ContDiffAt ℂ ∞ g x) : ContDiffAt ℝ ∞ (jacSize g) x := by
  have ht : ContDiffAt ℂ ∞ (fun z => fderiv ℂ g z (1 : Coord 1)) x :=
    (hg.fderiv_right (by simp)).clm_apply contDiffAt_const
  let proj : Coord 1 →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  have hd : ContDiffAt ℝ ∞ (fun z => fderiv ℂ g z (1 : Coord 1) 0) x :=
    (proj.contDiff.contDiffAt.comp x ht).restrict_scalars ℝ
  unfold jacSize
  simpa only [Complex.normSq_eq_norm_sq] using hd.norm_sq ℂ


private def factor (A : AtlasPartition 1 C) (c : Patch 1 C) (z : Coord 1) : ℝ :=
  ∑ p, A.weight p (c.param z) * jacSize (changeParam c (A.chart p)) z

private lemma factor_pos (A : AtlasPartition 1 C) (c : Patch 1 C) {x : Coord 1}
    (hx : x ∈ c.dom) : 0 < factor A c x := by
  unfold factor
  refine Finset.sum_pos' (fun p _ => mul_nonneg (A.nonneg p _) (Complex.normSq_nonneg _)) ?_
  have hne : ∑ p, A.weight p (c.param x) ≠ 0 := by rw [A.partition]; exact one_ne_zero
  obtain ⟨p,hp,hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hi : c.param x ∈ chartSet (A.chart p) := by
    by_contra h
    exact hw (A.supp p _ h)
  exact ⟨p,hp,mul_pos (lt_of_le_of_ne (A.nonneg p _) (Ne.symm hw)) (jac_pos c _ hx hi)⟩

private lemma factor_law (A : AtlasPartition 1 C) (c d : Patch 1 C)
    {x : Coord 1} {g : Coord 1 → Coord 1}
    (hy : g x ∈ d.dom) (hg : DifferentiableAt ℂ g x)
    (he : ∀ᶠ z in 𝓝 x, c.param z = d.param (g z)) :
    factor A c x = factor A d (g x) * jacSize g x := by
  unfold factor
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [he.self_of_nhds]
  by_cases h : d.param (g x) ∈ chartSet (A.chart p)
  · have ea : changeParam c (A.chart p) =ᶠ[𝓝 x] changeParam d (A.chart p) ∘ g := by
      filter_upwards [he] with t ht using congrArg (reader (A.chart p)) ht
    rw [jac_comp hg (transition_data d (A.chart p) hy h).2.1 ea, mul_assoc]
  · rw [A.supp p _ h,zero_mul,zero_mul,zero_mul]

omit [IsManifold 𝓘(ℂ, Coord 1) ∞ C] in
private lemma weight_vanish [T2Space C] (A : AtlasPartition 1 C) (p : A.points)
    (y : C) (hy : y ∉ chartSet (A.chart p)) :
    ∀ᶠ y' in 𝓝 y, A.weight p y' = 0 := by
  let d := A.chart p
  let L := tsupport (d.dom.indicator (A.weight p ∘ d.param))
  have hL : IsCompact L := (A.local_spec p).2.1.isCompact
  have hi : L ⊆ d.dom := (A.local_spec p).2.2
  have hk : IsCompact (d.param '' L) :=
    hL.image_of_continuousOn fun z hz => (d.hol z (hi hz)).continuousAt.continuousWithinAt
  have hout : y ∉ d.param '' L := fun h => hy (image_mono hi h)
  filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hout] with w hw
  by_cases h : w ∈ chartSet d
  · obtain ⟨t,ht,rfl⟩ := h
    have hn : t ∉ L := fun h' => hw ⟨t,h',rfl⟩
    have he := image_eq_zero_of_notMem_tsupport hn
    simpa only [indicator_of_mem ht,Function.comp_apply] using he
  exact A.supp p w h

variable [T2Space C] [BorelSpace C]

private lemma factor_smooth (A : AtlasPartition 1 C) (c : Patch 1 C) {x : Coord 1}
    (hx : x ∈ c.dom) : ContDiffAt ℝ ∞ (factor A c) x := by
  unfold factor
  apply ContDiffAt.sum
  intro p _
  by_cases h : c.param x ∈ chartSet (A.chart p)
  · exact ((A.smooth p c (allPatchesSmooth c)).contDiffAt (c.openDom.mem_nhds hx)).mul
      (jac_smooth (overlap_transition (allPatchesSmooth c) (A.smooth_chart p) hx h))
  apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
  filter_upwards [(c.hol x hx).continuousAt (weight_vanish A p _ h)] with t ht
  exact mul_eq_zero_of_left ht _


/-- Every compact complex curve admits a Kähler form. In each
holomorphic chart, the coefficient is the sum of the partition weights
times the squared norms of the complex transition derivatives. -/
theorem curve_kahler (C : Type) [TopologicalSpace C] [ChartedSpace (Coord 1) C]
    [IsManifold 𝓘(ℂ, Coord 1) ∞ C] [CompactSpace C] [T2Space C]
    [MeasurableSpace C] [BorelSpace C] : ∃ om : Forms 1 C, Kahler om := by
  classical
  let _ : IsBoundedSMul ℝ (Bilinear 1) := NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := Bilinear 1)
  obtain ⟨A⟩ := finiteAtlasPartition 1 C
  let om : Forms 1 C := fun c => c.dom.indicator ((fun z => factor A c z • planeArea))
  have near (c : Patch 1 C) {x : Coord 1} (hx : x ∈ c.dom) :
      om c =ᶠ[𝓝 x] (fun z => factor A c z • planeArea) := by
    filter_upwards [c.openDom.mem_nhds hx] with z hz using indicator_of_mem hz _
  have eval (c : Patch 1 C) {x : Coord 1} (hx : x ∈ c.dom) (a b : Coord 1) :
      om c x a b = factor A c x * planeArea a b := by
    rw [(near c hx).self_of_nhds]
    rfl
  refine ⟨om,fun c => ?_,fun c d x g hx hy hg he a b => ?_⟩
  · refine ⟨fun x hx => ?_,fun z hz => indicator_of_notMem hz _,fun x hx => ?_⟩
    · have h : ContDiffAt ℝ ∞ (fun z => factor A c z • planeArea) x :=
        (factor_smooth A c hx).smul contDiffAt_const
      exact (h.congr_of_eventuallyEq (near c hx)).contDiffWithinAt
    · refine ⟨fun a => ?_,fun a b => ?_,fun a ha => ?_,?_⟩
      · rw [eval c hx,area_apply,mul_comm (a 0).re,sub_self,mul_zero]
      · rw [eval c hx,eval c hx,area_rotate]
      · rw [eval c hx]
        exact mul_pos (factor_pos A c hx) (area_pos ha)
      · exact area_closed (factor_smooth A c hx) (near c hx)
  · rw [eval c hx,eval d hy, factor_law A c d hy hg he]
    rw [(hg.hasFDerivAt.restrictScalars ℝ).fderiv]
    change _ = factor A d (g x) * planeArea (fderiv ℂ g x a) (fderiv ℂ g x b)
    rw [area_change,mul_assoc]
    rfl

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
