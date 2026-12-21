import NonlinearBKNMorphism.Geometry.Mabuchi.KahlerFrameDeterminant
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral

noncomputable section
open Filter MeasureTheory Set Metric
open scoped ContDiff Topology BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport

/- Differentiation on compact coordinate sets, and the infinitesimal
   change-of-variables identity obtained from translations. -/

section Calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma lineD {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) :
    HasDerivAt (fun s : ℝ => f (x+s • v)) (fderiv ℝ f x v) 0 := by
  have hl : HasDerivAt (fun s : ℝ => x+s • v) v 0 := affineLineD x v 0
  have hd : HasFDerivAt f (fderiv ℝ f x) (x+(0 : ℝ) • v) := by
    rw [zero_smul,add_zero]
    exact hf.hasFDerivAt
  exact curveCompD (fun s => x+s • v) f hl hd

lemma partialD {f : ℝ × E → F} {x : E} {t : ℝ}
    (hf : DifferentiableAt ℝ f (t,x)) :
    HasDerivAt (fun s => f (s,x)) (fderiv ℝ f (t,x) (1,0)) t := by
  have he : (fun r : ℝ => ((0 : ℝ),x) + r • ((1 : ℝ),(0 : E))) =
      (fun r => (r,x)) := by
    funext r
    apply Prod.ext
    · change 0 + r * (1 : ℝ) = r
      simp
    · change x + r • (0 : E) = x
      simp
  have hl : HasDerivAt (fun r : ℝ => (r,x)) ((1 : ℝ),(0 : E)) t := by
    rw [← he]
    exact affineLineD ((0 : ℝ),x) ((1 : ℝ),(0 : E)) t
  exact curveCompD (fun r => (r,x)) f hl hf.hasFDerivAt

lemma dirMul {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun y => f y * g y) x v = fderiv ℝ f x v * g x + f x * fderiv ℝ g x v := by
  have h := (lineD (hf.mul hg) v).unique ((lineD hf v).mul (lineD hg v))
  simp only [zero_smul,add_zero] at h
  exact h

lemma dirSub {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun y => f y - g y) x v = fderiv ℝ f x v - fderiv ℝ g x v :=
  (lineD (hf.sub hg) v).unique ((lineD hf v).sub (lineD hg v))

lemma sliceSmooth {f : ℝ × E → F} {x : E} {t : ℝ}
    (hf : ContDiffAt ℝ ∞ f (t,x)) : ContDiffAt ℝ ∞ (fun y => f (t,y)) x := by
  have hi : ContDiffAt ℝ ∞ (fun y : E => (t,y)) x := contDiffAt_const.prodMk contDiffAt_id
  exact hf.comp x hi

lemma dirSmooth {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) (v : E) :
    ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y v) x :=
  (dSmooth hf).clm_apply contDiffAt_const

lemma zeroFD {f : E → ℝ} {x : E} (he : f =ᶠ[𝓝 x] fun _ => (0 : ℝ)) :
    fderiv ℝ f x = 0 := by
  rw [he.fderiv_eq]
  simp

end Calculus

lemma supportIntegral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) {S : Set X} (hs : MeasurableSet S) (h : ∀ x ∉ S, f x = 0) :
    (∫ x in S, f x ∂μ) = ∫ x, f x ∂μ := by
  rw [← integral_indicator hs]
  have he : S.indicator f = f := by
    funext x
    by_cases hx : x ∈ S
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,h x hx]
  rw [he]

lemma integralSubset {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) {S K : Set X} (hs : MeasurableSet S) (hk : MeasurableSet K)
    (hsub : K ⊆ S) (h : ∀ x ∈ S, x ∉ K → f x = 0) :
    (∫ x in S, f x ∂μ) = ∫ x in K, f x ∂μ := by
  rw [← integral_indicator hs, ← integral_indicator hk]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx,indicator_of_mem (hsub hx)]
    · rw [indicator_of_notMem hx]
      by_cases hy : x ∈ S
      · rw [indicator_of_mem hy,h x hy hx]
      · rw [indicator_of_notMem hy]

variable {n : ℕ}

/-- Compactness supplies one bound for the partial derivative on a closed
    time neighborhood times the integration set. -/
theorem compactTimeD {t : ℝ} {T : Set ℝ} {K : Set (RealCoord n)}
    (ht : T ∈ 𝓝 t) (hk : IsCompact K) (F : ℝ × RealCoord n → ℝ)
    (hF : ∀ s ∈ T, ∀ x ∈ K, ContDiffAt ℝ ∞ F (s,x)) :
    HasDerivAt (fun s => ∫ x in K, F (s,x))
      (∫ x in K, fderiv ℝ F (t,x) (1,0)) t := by
  obtain ⟨r,hr,hrT⟩ := Metric.mem_nhds_iff.mp ht
  let B := Metric.closedBall t (r/2)
  have hb : B ∈ 𝓝 t := Metric.closedBall_mem_nhds _ (half_pos hr)
  have hbt : B ⊆ T := fun x hx => hrT (Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hx).trans_lt (half_lt_self hr)))
  have ht' : t ∈ T := mem_of_mem_nhds ht
  let D := fun p : ℝ × RealCoord n => fderiv ℝ F p (1,0)
  have hd (s) (hs : s ∈ T) (x) (hx : x ∈ K) : ContDiffAt ℝ ∞ D (s,x) :=
    dirSmooth (hF s hs x hx) _
  have hL : IsCompact (B ×ˢ K) := (isCompact_closedBall _ _).prod hk
  have hc : ContinuousOn (fun p => ‖D p‖) (B ×ˢ K) :=
    fun p hp => (hd _ (hbt hp.1) _ hp.2).continuousAt.norm.continuousWithinAt
  obtain ⟨C,hC⟩ := (hL.image_of_continuousOn hc).bddAbove
  letI : IsFiniteMeasure ((volume : Measure (RealCoord n)).restrict K) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact hk.measure_lt_top⟩
  have hi (s) (hs : s ∈ T) : Integrable (fun x => F (s,x)) (volume.restrict K) := by
    have h : ContinuousOn (fun x => F (s,x)) K :=
      fun x hx => (sliceSmooth (hF s hs x hx)).continuousAt.continuousWithinAt
    exact h.integrableOn_compact hk
  have hi' : Integrable (fun x => D (t,x)) (volume.restrict K) := by
    have h : ContinuousOn (fun x => D (t,x)) K :=
      fun x hx => (sliceSmooth (hd t ht' x hx)).continuousAt.continuousWithinAt
    exact h.integrableOn_compact hk
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x => F (s,x)) (volume.restrict K) := by
    filter_upwards [ht] with s hs
    exact (hi s hs).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂(volume.restrict K), ∀ s ∈ B, ‖D (s,x)‖ ≤ C := by
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    intro s hs
    exact hC ⟨(s,x),⟨hs,hx⟩,rfl⟩
  have hdiff : ∀ᵐ x ∂(volume.restrict K), ∀ s ∈ B,
      HasDerivAt (fun q => F (q,x)) (D (s,x)) s := by
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    intro s hs
    exact partialD ((hF s (hbt hs) x hx).differentiableAt (by simp))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict K) (F := fun s x => F (s,x))
    (F' := fun s x => D (s,x)) (bound := fun _ => C)
    hb hm (hi t ht') hi'.aestronglyMeasurable hbound (integrable_const C) hdiff).2

private lemma translationD {K : Set (RealCoord n)} (hk : IsCompact K)
    (G : RealCoord n → ℝ) (hg : ∀ x, ContDiffAt ℝ ∞ G x)
    (hz : ∀ x ∉ K, G x = 0) (v : RealCoord n) :
    (∫ x in K, fderiv ℝ G x v) = 0 := by
  let B := Set.Icc (-1 : ℝ) 1
  have hb : B ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  let L := (fun p : ℝ × RealCoord n => p.2 - p.1 • v) '' (B ×ˢ K)
  have hL : IsCompact L := (isCompact_Icc.prod hk).image
    (continuous_snd.sub (continuous_fst.smul continuous_const))
  have hkl : K ⊆ L := by
    intro x hx
    exact ⟨(0,x),⟨mem_of_mem_nhds hb,hx⟩,by simp⟩
  let F := fun p : ℝ × RealCoord n => G (p.2+p.1 • v)
  have hF (p : ℝ × RealCoord n) : ContDiffAt ℝ ∞ F p := by
    have h : ContDiffAt ℝ ∞ (fun q : ℝ × RealCoord n => q.2+q.1 • v) p :=
      contDiffAt_snd.add (contDiffAt_fst.smul contDiffAt_const)
    exact (hg _).comp p h
  have hd := compactTimeD hb hL F (fun s _ x _ => hF (s,x))
  have he : (fun s => ∫ x in L, F (s,x)) =ᶠ[𝓝 (0 : ℝ)] fun _ => ∫ x, G x := by
    filter_upwards [hb] with s hs
    calc
      _ = ∫ x, G (x+s • v) := by
        apply supportIntegral volume (fun x => G (x+s • v)) hL.measurableSet
        intro x hx
        apply hz
        intro h
        exact hx ⟨(s,x+s • v),⟨hs,h⟩,by simp⟩
      _ = _ := integral_add_right_eq_self G (s • v)
  have h0 := (hd.congr_of_eventuallyEq he.symm).unique
    (hasDerivAt_const (0 : ℝ) (∫ x, G x))
  have hl : (fun x => fderiv ℝ F (0,x) (1,0)) = (fun x => fderiv ℝ G x v) := by
    funext x
    exact (partialD ((hF (0,x)).differentiableAt (by simp))).unique
      (lineD ((hg x).differentiableAt (by simp)) v)
  rw [hl] at h0
  have hv (x) (hx : x ∉ K) : fderiv ℝ G x v = 0 := by
    have h : G =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact hz y hy
    rw [zeroFD h]
    rfl
  rw [supportIntegral volume _ hL.measurableSet (fun x hx => hv x (fun h => hx (hkl h)))] at h0
  rw [supportIntegral volume _ hk.measurableSet hv]
  exact h0

def projectionR (i : AxisIndex n) : RealCoord n →L[ℝ] ℝ := ContinuousLinearMap.proj i

def divR (W : RealCoord n → RealCoord n) (x : RealCoord n) : ℝ :=
  ∑ i : AxisIndex n, fderiv ℝ (fun y => W y i) x (basisRay i)

lemma divMul {G : RealCoord n → ℝ} {W : RealCoord n → RealCoord n} {x : RealCoord n}
    (hg : DifferentiableAt ℝ G x) (hw : DifferentiableAt ℝ W x) :
    divR (fun y => G y • W y) x = fderiv ℝ G x (W x) + G x * divR W x := by
  have hp (i : AxisIndex n) : DifferentiableAt ℝ (fun y => W y i) x :=
    ((projectionR i).hasFDerivAt.comp x hw.hasFDerivAt).differentiableAt
  have he := congrArg (fderiv ℝ G x) (expandReal (W x))
  simp only [map_sum,map_smul,smul_eq_mul] at he
  unfold divR
  calc
    _ = ∑ i : AxisIndex n, (W x i * fderiv ℝ G x (basisRay i) +
          G x * fderiv ℝ (fun y => W y i) x (basisRay i)) := by
      apply Finset.sum_congr rfl
      intro i _
      change fderiv ℝ (fun y => G y * W y i) x (basisRay i) = _
      rw [dirMul hg (hp i),mul_comm _ (W x i)]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, he]

/-- The integral of the divergence of a compactly supported vector field
    in an open coordinate domain vanishes in every real dimension. -/
theorem integral_divergence {U K : Set (RealCoord n)} (hu : IsOpen U) (hk : IsCompact K)
    (hku : K ⊆ U) (Z : RealCoord n → RealCoord n)
    (hs : ∀ x ∈ U, ContDiffAt ℝ ∞ Z x) (hz : ∀ x ∈ U, x ∉ K → Z x = 0) :
    (∫ x in K, divR Z x) = 0 := by
  classical
  let f := fun (i : AxisIndex n) (x : RealCoord n) => Z x i
  let D := fun (i : AxisIndex n) (x : RealCoord n) => fderiv ℝ (f i) x (basisRay i)
  have hf (i) (x) (hx : x ∈ U) : ContDiffAt ℝ ∞ (f i) x :=
    (clmAt (projectionR i) _).comp x (hs x hx)
  have hd (i) (x) (hx : x ∈ K) : ContDiffAt ℝ ∞ (D i) x :=
    dirSmooth (hf i x (hku hx)) _
  have hi (i) : (∫ x in K, D i x) = 0 := by
    let G := U.indicator (f i)
    have he (x) (hx : x ∈ U) : G =ᶠ[𝓝 x] f i := by
      filter_upwards [hu.mem_nhds hx] with y hy
      exact indicator_of_mem hy _
    have hzero (x) (hx : x ∉ K) : G x = 0 := by
      by_cases h : x ∈ U
      · change U.indicator (f i) x = 0
        rw [indicator_of_mem h]
        change Z x i = 0
        rw [hz x h hx]
        rfl
      · exact indicator_of_notMem h _
    have hg (x) : ContDiffAt ℝ ∞ G x := by
      by_cases hx : x ∈ U
      · exact (hf i x hx).congr_of_eventuallyEq (he x hx)
      · have hn : x ∉ K := fun h => hx (hku h)
        have hc : ContDiffAt ℝ ∞ (fun _ : RealCoord n => (0 : ℝ)) x := contDiffAt_const
        apply hc.congr_of_eventuallyEq
        filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hn] with y hy
        exact hzero y hy
    refine Eq.trans ?_ (translationD hk G hg hzero (basisRay i))
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    change fderiv ℝ (f i) x (basisRay i) = fderiv ℝ G x (basisRay i)
    rw [(he x (hku hx)).fderiv_eq]
  have hint (s : Finset (AxisIndex n)) : IntegrableOn (fun x => ∑ i ∈ s, D i x) K := by
    have hc : ContinuousOn (fun x => ∑ i ∈ s, D i x) K := by
      intro x hx
      exact (smoothSum s D (fun i => hd i x hx)).continuousAt.continuousWithinAt
    exact hc.integrableOn_compact hk
  suffices ∀ s : Finset (AxisIndex n), (∫ x in K, ∑ i ∈ s, D i x) = 0 from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hmem ih =>
    have hii : IntegrableOn (D i) K := by
      have hc : ContinuousOn (D i) K := fun x hx => (hd i x hx).continuousAt.continuousWithinAt
      exact hc.integrableOn_compact hk
    simp only [Finset.sum_insert hmem]
    rw [integral_add hii (hint s), hi, ih, add_zero]

end ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
end
