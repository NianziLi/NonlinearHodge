import NonlinearBKNMorphism.Geometry.Mabuchi.LaplacianTestAverages
import NonlinearBKNMorphism.Geometry.Mabuchi.PotentialClassKernel
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
open Filter MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
namespace ComplexFiberBundle.Geometry.Mabuchi.LocalPoisson

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000
variable {n : ℕ}

/- The discrepancy between the weighted mean and the value at the
center is controlled by the local Laplacian. Using two different radii
then compares any two nearby values of a nonnegative function. -/

private lemma estimate_mean (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ B : ℝ, 0 < B ∧ ∀ f : Coord n → ℝ, ContDiff ℝ ∞ f →
      ∀ z : Coord n, ∀ R : ℝ, 0 ≤ R →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ region n r, |flatLaplace f (z + t • x)| ≤ R) →
      |mean r f z 1 - (∫ x, kernel r x ∂chartLebesgue n) * f z| ≤ B * R := by
  let a := ∫ x in region n r, weight r x ∂chartLebesgue n
  refine ⟨|a| + 1, by positivity, ?_⟩
  intro f hf z R hR hbound
  rw [← mean_laplace_identity hr hf, correction_laplace r hf, ← Real.norm_eq_abs]
  have hrem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖remainder r (flatLaplace f) z t‖ ≤ a * R := by
    unfold a
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le
    · exact (((weight_smooth n r).continuous.mul continuous_const).continuousOn.integrableOn_compact
        (region_compact n r))
    filter_upwards [ae_restrict_mem (region_compact n r).measurableSet] with x hx
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ weight r x from
      expNegInvGlue.nonneg _),abs_of_nonneg ht.1]
    apply mul_le_mul_of_nonneg_left _ (expNegInvGlue.nonneg _)
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hbound t ht x hx)
  have h := norm_integral_le_of_norm_le_const (μ := volume.restrict (Icc (0:ℝ) 1))
    (f := remainder r (flatLaplace f) z) (C := a * R)
    ((ae_restrict_mem measurableSet_Icc).mono hrem)
  rw [Measure.real,Measure.restrict_apply_univ,← Measure.real,Real.volume_real_Icc,
    sub_zero,max_eq_left zero_le_one,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) hR)

private lemma kernel_nonneg (r : ℝ) (x : Coord n) : 0 ≤ kernel r x :=
  mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))

private lemma mean_integral {r : ℝ} (hr : 0 < r) (f : Coord n → ℝ) (z : Coord n) :
    mean r f z 1 = ∫ x, kernel r x * f (z+x) ∂chartLebesgue n := by
  simp only [mean,one_smul]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [(kernel_support hr hx).2, zero_mul]

private lemma compare_means {r s A : ℝ} (hr : 0 < r) (hs : 0 < s)
    {f : Coord n → ℝ} (hf : Continuous f) (hp : ∀ x, 0 ≤ f x)
    {z w : Coord n} (h : ∀ x : Coord n, kernel s (x + (z-w)) ≤ A * kernel r x) :
    mean s f w 1 ≤ A * mean r f z 1 := by
  rw [mean_integral hs, mean_integral hr, ← integral_const_mul,
    ← integral_add_right_eq_self (μ := chartLebesgue n)
      (fun x => kernel s x * f (w+x)) (z-w)]
  apply integral_mono_of_nonneg
  · exact ae_of_all _ (fun x => mul_nonneg (kernel_nonneg _ _) (hp _))
  · have hc : Continuous (fun x => kernel r x * f (z+x)) :=
      (kernel_smooth n r).continuous.mul (hf.comp (continuous_const.add continuous_id))
    exact ((hc.continuousOn.integrableOn_compact (region_compact n r)).integrable_of_forall_notMem_eq_zero
      (fun x hx => by rw [(kernel_support hr hx).2,zero_mul])).const_mul A
  refine ae_of_all _ fun x => ?_
  dsimp
  rw [show w + (x + (z-w)) = z+x by abel,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x) (hp _)

private lemma nested_kernels (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ s d A : ℝ, 0 < s ∧ s ≤ r ∧ 0 < d ∧ 0 < A ∧
      ∀ x v : Coord n, ‖v‖ ≤ d → kernel s (x+v) ≤ A * kernel r x := by
  have hp : 0 < kernel r (0 : Coord n) := by
    simp only [kernel,sqRadius,map_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,Finset.sum_const_zero,sub_zero]
    exact mul_pos (by norm_num) (mul_pos (pow_pos (inv_pos.mpr (pow_pos hr _)) _)
      (expNegInvGlue.pos_of_pos (pow_pos hr _)))
  let a := kernel r (0 : Coord n) / 2
  have ha : 0 < a := half_pos hp
  have hn : ∀ᶠ x in 𝓝 (0 : Coord n), a < kernel r x :=
    (kernel_smooth n r).continuous.continuousAt (Ioi_mem_nhds (half_lt_self hp))
  obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  let s := min r (δ/2/frameBound n)
  have hs : 0 < s := lt_min hr (div_pos (half_pos hδ) (frameBound_pos n))
  have hsize : frameBound n * s ≤ δ/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (frameBound_pos n)).mp (min_le_right _ _)
  obtain ⟨D,hD⟩ := (region_compact n s).exists_bound_of_continuousOn
    (kernel_smooth n s).continuous.continuousOn
  let A := (|D|+1)/a
  have hA : 0 < A := div_pos (by positivity) ha
  refine ⟨s,δ/2,A,hs,min_le_left _ _,half_pos hδ,hA,?_⟩
  intro x v hv
  by_cases hx : x+v ∈ region n s
  · have h1 : ‖x+v‖ ≤ δ/2 := (mem_closedBall_zero_iff.mp hx).trans hsize
    have h2 : ‖x‖ ≤ δ := by
      have ht := norm_sub_le (x+v) v
      rw [add_sub_cancel_right] at ht
      linarith
    have h3 : a < kernel r x := hsub (mem_closedBall_zero_iff.mpr h2)
    calc
      kernel s (x+v) ≤ D := (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hD _ hx)
      _ ≤ |D|+1 := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
      _ = A * a := (div_mul_cancel₀ _ ha.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h3.le hA.le
  rw [(kernel_support hs hx).2]
  exact mul_nonneg hA.le (kernel_nonneg _ _)

private lemma local_comparison (p : Coord n) {b : ℝ} (hb : 0 < b) :
    ∃ d C : ℝ, 0 < d ∧ d ≤ b ∧ 0 < C ∧
      ∀ f : Coord n → ℝ, ContDiff ℝ ∞ f → (∀ x, 0 ≤ f x) →
      ∀ R : ℝ, 0 ≤ R → (∀ x ∈ closedBall p b, |flatLaplace f x| ≤ R) →
      ∀ z ∈ ball p d, ∀ w ∈ ball p d, f w ≤ C * (f z + R) := by
  let r := b / 2 / frameBound n
  have hr := div_pos (half_pos hb) (frameBound_pos n)
  have he : frameBound n * r = b/2 := by
    rw [mul_comm,div_mul_cancel₀ _ (frameBound_pos n).ne']
  obtain ⟨s,δ,A,hs,hsr,hδ,hA,hkern⟩ := nested_kernels n hr
  obtain ⟨B,hB,hbig⟩ := estimate_mean n hr
  obtain ⟨D,hD,hsmall⟩ := estimate_mean n hs
  let m := ∫ x, kernel r x ∂chartLebesgue n
  let k := ∫ x, kernel s x ∂chartLebesgue n
  have hm : 0 < m := kernel_mass hr n
  have hk : 0 < k := kernel_mass hs n
  let d := min (b/2) (δ/2)
  let C := (A*m + (A*B+D))/k
  have hd : 0 < d := lt_min (half_pos hb) (half_pos hδ)
  have hd' : d ≤ b/2 := min_le_left _ _
  refine ⟨d,C,hd,hd'.trans (half_lt_self hb).le,div_pos (by positivity) hk,?_⟩
  intro f hf hf' R hR hbound z hz w hw
  have hbnd (y : Coord n) (hy : y ∈ ball p d) (q : ℝ) (hq : q ≤ r)
      (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x : Coord n) (hx : x ∈ region n q) :
      |flatLaplace f (y + t • x)| ≤ R := by
    apply hbound
    have hts : ‖t • x‖ ≤ b/2 := by
      have htn : ‖t‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg ht.1]; exact ht.2
      rw [norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg x) htn).trans ?_
      exact (mem_closedBall_zero_iff.mp hx).trans
        ((mul_le_mul_of_nonneg_left hq (frameBound_pos n).le).trans he.le)
    apply mem_closedBall.mpr
    have ht1 := dist_triangle (y + t • x) y p
    rw [show dist (y + t • x) y = ‖t • x‖ by rw [dist_eq_norm,add_sub_cancel_left]] at ht1
    linarith only [ht1,hts,hd',mem_ball.mp hy]
  have hv : ‖z-w‖ ≤ δ := by
    rw [← dist_eq_norm]
    linarith only [dist_triangle_right z w p,mem_ball.mp hz,mem_ball.mp hw,
      show d ≤ δ/2 from min_le_right _ _]
  have ht := compare_means hr hs hf.continuous hf' (z := z) (w := w)
    (fun x => hkern x _ hv)
  have hu : mean r f z 1 - m * f z ≤ B*R :=
    (abs_le.mp (hbig f hf z R hR (hbnd z hz r le_rfl))).2
  have hl : -(D*R) ≤ mean s f w 1 - k * f w :=
    (abs_le.mp (hsmall f hf w R hR (hbnd w hw s hsr))).1
  apply (mul_le_mul_iff_right₀ hk).mp
  rw [← mul_assoc,show k * C = A*m+(A*B+D) from mul_div_cancel₀ _ hk.ne']
  linarith only [ht,hl,mul_le_mul_of_nonneg_left hu hA.le,
    mul_nonneg (mul_pos hA hm).le hR, mul_nonneg (add_pos (mul_pos hA hB) hD).le (hf' z)]

private lemma flatLaplace_congr {g f : Coord n → ℝ} {z : Coord n}
    (h : f =ᶠ[𝓝 z] g) : flatLaplace f z = flatLaplace g z := by
  apply Finset.sum_congr rfl
  intro i _
  have he : direction (realFrame n i) f =ᶠ[𝓝 z] direction (realFrame n i) g :=
    h.fderiv.mono (fun _ e => DFunLike.congr_fun e _)
  exact DFunLike.congr_fun he.fderiv_eq _

private lemma comparison_on_open {U : Set (Coord n)} (ho : IsOpen U)
    (p : Coord n) (hp : p ∈ U) :
    ∃ (K : Set (Coord n)) (d C : ℝ), IsCompact K ∧ K ⊆ U ∧
      0 < d ∧ ball p d ⊆ K ∧ 0 < C ∧
      ∀ g : Coord n → ℝ, ContDiffOn ℝ ∞ g U → (∀ x, 0 ≤ g x) →
      ∀ R : ℝ, 0 ≤ R → (∀ x ∈ K, |flatLaplace g x| ≤ R) →
      ∀ z ∈ ball p d, ∀ w ∈ ball p d, g w ≤ C * (g z + R) := by
  obtain ⟨a,ha,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hp)
  let b := a/4
  have hb : 0 < b := by unfold b; positivity
  have hab : b < a / 2 := by unfold b; linarith
  obtain ⟨d,C,hd,hdb,hC,h⟩ := local_comparison p hb
  have hsmall : ball p d ⊆ closedBall p b := fun _ hx =>
    mem_closedBall.mpr ((mem_ball.mp hx).le.trans hdb)
  refine ⟨closedBall p b,d,C,isCompact_closedBall _ _,
    (closedBall_subset_closedBall (hab.le.trans (half_lt_self ha).le)).trans hsub,
    hd,hsmall,hC,?_⟩
  intro g hg hpos R hR hbound z hz w hw
  let β : ContDiffBump p := ⟨a/2,a,half_pos ha,half_lt_self ha⟩
  let f := fun x => β x * g x
  have hf : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hmem : x ∈ U
    · exact β.contDiff.contDiffAt.mul (hg.contDiffAt (ho.mem_nhds hmem))
    have ht : x ∉ tsupport (β : Coord n → ℝ) := by
      rw [β.tsupport_eq]
      exact fun hx => hmem (hsub hx)
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with y hy
    exact mul_eq_zero_of_left hy _
  have hfg (x : Coord n) (hx : x ∈ closedBall p b) : f =ᶠ[𝓝 x] g := by
    have hmem : x ∈ ball p (a/2) := mem_ball.mpr ((mem_closedBall.mp hx).trans_lt hab)
    filter_upwards [isOpen_ball.mem_nhds hmem] with y hy
    exact (congrArg (fun s => s * g y) (β.one_of_mem_closedBall
      (ball_subset_closedBall hy))).trans (one_mul _)
  have hr := h f hf (fun x => mul_nonneg β.nonneg (hpos x)) R hR
    (fun x hx => by rw [flatLaplace_congr (hfg x hx)]; exact hbound x hx) z hz w hw
  rwa [(hfg z (hsmall hz)).eq_of_nhds, (hfg w (hsmall hw)).eq_of_nhds] at hr

section
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

private abbrev Block (n : ℕ) (Y : Type*) [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] := Patch n Y × Set (Coord n)

private def Valid (F : Finset (Block n Y)) : Prop :=
  ∀ i ∈ F, IsCompact i.2 ∧ i.2 ⊆ i.1.dom

private def Bound (F : Finset (Block n Y)) (u : Y → ℝ) (R : ℝ) : Prop :=
  ∀ i ∈ F, ∀ z ∈ i.2, |flatLaplace (u ∘ i.1.param) z| ≤ R

private def Controls (F : Finset (Block n Y)) (C : ℝ) (x y : Y) : Prop :=
  ∀ u : Y → ℝ, SmoothPotential (n := n) u → (∀ v, 0 ≤ u v) →
  ∀ R : ℝ, 0 ≤ R → Bound F u R → u y ≤ C * (u x + R)

private lemma patch_control (x : Y) :
    ∃ (U : Set Y) (F : Finset (Block n Y)) (C : ℝ),
      U ∈ 𝓝 x ∧ Valid F ∧ 0 < C ∧ ∀ z ∈ U, ∀ w ∈ U, Controls F C z w := by
  obtain ⟨c,hx⟩ := patchCover (n := n) x
  obtain ⟨hp,_,hd⟩ := readSpec c hx
  let p := reader c x
  obtain ⟨K,d,C,hK,hsub,hpos,hb,hC,h⟩ := comparison_on_open c.openDom p hp
  let U := c.param '' ball p d
  have hU : U ∈ 𝓝 x := by
    filter_upwards [c.openImage.mem_nhds hx,
      hd.continuousAt.tendsto (ball_mem_nhds p hpos)] with y hy hy'
    exact ⟨_,hy',(readSpec c hy).2.1⟩
  refine ⟨U,{(c,K)},C,hU,?_,hC,?_⟩
  · intro i hi
    rw [Finset.mem_singleton.mp hi]
    exact ⟨hK,hsub⟩
  rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ u hu hu' R hR hB
  exact h (u ∘ c.param) (hu.2 c) (fun v => hu' _) R hR
    (hB (c,K) (Finset.mem_singleton_self _)) z hz w hw

omit [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
private lemma combine_control {x y b : Y} {F G : Finset (Block n Y)} {C D : ℝ}
    (hy : Controls F C x y) (hb : Controls G D y b) (hD : 0 < D) :
    ∀ H : Finset (Block n Y), F ⊆ H → G ⊆ H → Controls H (D * (C + 1)) x b := by
  intro H hF hG u hu hu' R hR hL
  have h1 := hy u hu hu' R hR (fun i hi => hL i (hF hi))
  have h2 := hb u hu hu' R hR (fun i hi => hL i (hG hi))
  rw [mul_assoc]
  apply h2.trans
  apply mul_le_mul_of_nonneg_left _ hD.le
  linarith only [h1,hu' x]

private lemma point_control [ConnectedSpace Y] (b : Y) :
    ∀ x : Y, ∃ (U : Set Y) (F : Finset (Block n Y)) (C : ℝ),
      U ∈ 𝓝 x ∧ Valid F ∧ 0 < C ∧ ∀ z ∈ U, Controls F C z b := by
  classical
  let S := {x : Y | ∃ (F : Finset (Block n Y)) (C : ℝ), Valid F ∧ 0 < C ∧ Controls F C x b}
  have hlocal (x : Y) (hx : x ∈ closure S) :
      ∃ (U : Set Y) (F : Finset (Block n Y)) (C : ℝ),
        U ∈ 𝓝 x ∧ Valid F ∧ 0 < C ∧ ∀ z ∈ U, Controls F C z b := by
    obtain ⟨U,F,C,hU,hF,hC,h⟩ := patch_control (n := n) x
    obtain ⟨y,hy,⟨G,D,hG,hD,hb⟩⟩ := mem_closure_iff_nhds.mp hx U hU
    refine ⟨U,F ∪ G,D * (C+1),hU,?_,by positivity,?_⟩
    · intro i hi
      exact (Finset.mem_union.mp hi).elim (hF i) (hG i)
    · exact fun z hz => combine_control (h z hz y hy) hb hD _ Finset.subset_union_left
        Finset.subset_union_right
  have hnear (x : Y) (hx : x ∈ closure S) : S ∈ 𝓝 x := by
    obtain ⟨U,F,C,hU,hF,hC,h⟩ := hlocal x hx
    exact mem_of_superset hU (fun z hz => ⟨F,C,hF,hC,h z hz⟩)
  have hs : IsClopen S := by
    have hclosed := isClosed_of_closure_subset (s := S)
      (fun x hx => mem_of_mem_nhds (hnear x hx))
    have hopen : IsOpen S := isOpen_iff_mem_nhds.mpr
      (fun x hx => hnear x (subset_closure hx))
    exact ⟨hclosed,hopen⟩
  have hb : b ∈ S := by
    obtain ⟨U,F,C,hU,hF,hC,h⟩ := patch_control (n := n) b
    have hmem := mem_of_mem_nhds hU
    exact ⟨F,C,hF,hC,h b hmem b hmem⟩
  intro x
  apply hlocal
  rw [hs.eq_univ ⟨b,hb⟩,closure_univ]
  exact mem_univ _

private lemma uniform_control [ConnectedSpace Y] [CompactSpace Y] (b : Y) :
    ∃ (F : Finset (Block n Y)) (C : ℝ), Valid F ∧ 0 < C ∧ ∀ x, Controls F C x b := by
  classical
  choose U F C hU hF hC h using point_control (n := n) b
  obtain ⟨t,_,hcover⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ => hU x)
  refine ⟨t.biUnion F,1 + ∑ x ∈ t, C x,?_,?_,?_⟩
  · intro i hi
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hi
    exact hF x i hx
  · exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun x _ => (hC x).le)
  intro x u hu hu' R hR hB
  obtain ⟨y,hyt,hxy⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
  have hle : C y ≤ 1 + ∑ z ∈ t, C z := (Finset.single_le_sum (f := C)
    (fun z _ => (hC z).le) hyt).trans (le_add_of_nonneg_left zero_le_one)
  exact (h y x hxy u hu hu' R hR
    (fun i hi => hB i (Finset.mem_biUnion.mpr ⟨y,hyt,hi⟩))).trans
      (mul_le_mul_of_nonneg_right hle (add_nonneg (hu' x) hR))

private lemma laplace_shift (f : Coord n → ℝ) (c : ℝ) (z : Coord n) :
    flatLaplace (fun y => c - f y) z = -flatLaplace f z := by
  have hd (v : Coord n) : direction v (fun y => c - f y) = -direction v f := by
    funext y
    unfold direction
    rw [fderiv_const_sub]
    rfl
  have hd' (v : Coord n) (g : Coord n → ℝ) : direction v (-g) z = -direction v g z := by
    unfold direction
    rw [fderiv_neg]
    rfl
  simp only [flatLaplace, hd, hd',Finset.sum_neg_distrib]

omit [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
private lemma subtract_from_constant {F : Finset (Block n Y)} {u : Y → ℝ} {R : ℝ}
    (hu : SmoothPotential (n := n) u) (hB : Bound F u R) (c : ℝ) :
    SmoothPotential (n := n) (fun x => c - u x) ∧ Bound F (fun x => c - u x) R := by
  refine ⟨⟨continuous_const.sub hu.1,fun i => contDiffOn_const.sub (hu.2 i)⟩,?_⟩
  intro i hi z hz
  change |flatLaplace (fun w => c - (u ∘ i.1.param) w) z| ≤ R
  rw [laplace_shift,abs_neg]
  exact hB i hi z hz

omit [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
private lemma upper_control [CompactSpace Y] {b : Y} {F : Finset (Block n Y)}
    {C R : ℝ} (h : ∀ x, Controls F C x b) {u : Y → ℝ}
    (hu : SmoothPotential (n := n) u) (hb : u b = 0) (hR : 0 ≤ R) (hB : Bound F u R) :
    ∀ y, u y ≤ C * R := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn ⟨b,mem_univ _⟩ hu.1.continuousOn
  obtain ⟨hv,hv'⟩ := subtract_from_constant hu hB (u x)
  have he := h x _ hv (fun y => sub_nonneg.mpr (hx (mem_univ y))) R hR hv'
  simp only [hb,sub_zero,sub_self,zero_add] at he
  exact fun y => (hx (mem_univ y)).trans he

/-- On a compact connected fiber, finitely many chart Laplacians
control the sup norm of a potential anchored at a prescribed point.
The constant and the compact chart sets are independent of the potential.
This is used for smooth families in the full Kähler class in Prop. 5.27. -/
theorem anchored_potential_estimate [CompactSpace Y] [ConnectedSpace Y] (b : Y) :
    ∃ F : Finset (Patch n Y × Set (Coord n)),
      (∀ i ∈ F, IsCompact i.2 ∧ i.2 ⊆ i.1.dom) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ u : Y → ℝ, SmoothPotential (n := n) u → u b = 0 →
        ∀ R : ℝ, 0 ≤ R →
        (∀ i ∈ F, ∀ z ∈ i.2, |flatLaplace (u ∘ i.1.param) z| ≤ R) →
        ∀ y, |u y| ≤ C * R := by
  obtain ⟨F,C,hF,hC,h⟩ := uniform_control (n := n) b
  refine ⟨F,hF,C,hC,?_⟩
  intro u hu hb R hR hB y
  obtain ⟨hv,hv'⟩ := subtract_from_constant hu (F := F) (R := R) hB 0
  have hlo := upper_control h hv (by simp [hb]) hR hv' y
  exact abs_le.mpr ⟨by linarith only [hlo],upper_control h hu hb hR hB y⟩

end
end ComplexFiberBundle.Geometry.Mabuchi.LocalPoisson
end
