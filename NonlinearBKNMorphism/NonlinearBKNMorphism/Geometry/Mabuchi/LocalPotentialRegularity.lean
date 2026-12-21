import NonlinearBKNMorphism.Geometry.Mabuchi.LaplacianTestAverages
import NonlinearBKNMorphism.Geometry.Mabuchi.SmoothMapsOnCompact
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Filter MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.Mabuchi.LocalPoisson

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [CompactSpace Y]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma scaled_shift {p z w : Coord n} {t b r : ℝ}
    (hs : frameBound n * r ≤ b) (hz : z ∈ ball p b)
    (ht : t ∈ Ioo (-2 : ℝ) 2) (hw : w ∈ region n r) :
    z + t • w ∈ ball p (3*b) := by
  have hw' : ‖w‖ ≤ b := (mem_closedBall_zero_iff.mp hw).trans hs
  have ht' : ‖t‖ ≤ 2 := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨ht.1.le,ht.2.le⟩
  have hs' : ‖t • w‖ ≤ 2*b := by
    rw [norm_smul]
    exact mul_le_mul ht' hw' (norm_nonneg _) (by norm_num)
  apply mem_ball.mpr
  refine (dist_triangle _ z _).trans_lt ?_
  rw [dist_comm (z + t • w),dist_self_add_right]
  linarith [mem_ball.mp hz]

private lemma enlarged_interval : Icc (0:ℝ) 1 ⊆ Ioo (-2:ℝ) 2 :=
  fun _ ht => ⟨lt_of_lt_of_le (by norm_num) ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩

private lemma flatLaplace_germ {f g : Coord n → ℝ} {z : Coord n}
    (he : f =ᶠ[𝓝 z] g) : flatLaplace f z = flatLaplace g z := by
  apply Finset.sum_congr rfl
  intro i _
  let v := realFrame n i
  have h : direction v f =ᶠ[𝓝 z] direction v g := by
    filter_upwards [he.eventually_nhds] with x hx
    exact congrArg (fun D : Coord n →L[ℝ] ℝ => D v) (show f =ᶠ[𝓝 x] g from hx).fderiv_eq
  exact congrArg (fun D : Coord n →L[ℝ] ℝ => D v) h.fderiv_eq

/-- The test identity only uses the germ of the potential on an enlarged ball. -/
private lemma local_test_identity {p z : Coord n} {a b r : ℝ} {U : Set (Coord n)}
    {f : Coord n → ℝ} (ho : IsOpen U) (hu : closedBall p a ⊆ U)
    (hb : 0 < b) (hba : 3*b < a) (hr : 0 < r) (hs : frameBound n * r ≤ b)
    (hz : z ∈ ball p b) (hf : ContDiffOn ℝ ∞ f U) :
    correction r (flatLaplace f) z =
      mean r f z 1 - (∫ x, kernel r x ∂chartLebesgue n) * f z := by
  let χ : ContDiffBump p := ⟨3*b,a,by positivity,hba⟩
  let g := fun w => χ w * f w
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro w
    by_cases hw : w ∈ U
    · exact χ.contDiff.contDiffAt.mul (hf.contDiffAt (ho.mem_nhds hw))
    have hn : w ∉ tsupport (χ : Coord n → ℝ) := by
      rw [χ.tsupport_eq]
      exact fun h => hw (hu h)
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
    exact mul_eq_zero_of_left hy _
  have he : EqOn g f (ball p (3*b)) := by
    intro y hy
    exact (congrArg (· * f y) (χ.one_of_mem_closedBall (ball_subset_closedBall hy))).trans
      (one_mul _)
  have hc : correction r (flatLaplace g) z = correction r (flatLaplace f) z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (region_compact n r).measurableSet] with w hw
    have hy := scaled_shift hs hz (enlarged_interval ht) hw
    rw [flatLaplace_germ (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy))]
  have hm : mean r g z 1 = mean r f z 1 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (region_compact n r).measurableSet] with w hw
    rw [he (scaled_shift hs hz (enlarged_interval ⟨zero_le_one, le_rfl⟩) hw)]
  have hz' : z ∈ ball p (3*b) := ball_subset_ball (by linarith : b ≤ 3*b) hz
  rw [← hc, ← correction_laplace r hg, mean_laplace_identity hr hg,hm,he hz']

private lemma correction_regular {p : Coord n} {r b : ℝ} {U : Set (Coord n)}
    {W : Set X} {F : X → Coord n → ℝ} (ho : IsOpen W)
    (hu : closedBall p (3*b) ⊆ U) (hs : frameBound n * r ≤ b)
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (W ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun q : X × Coord n => correction r (F q.1) q.2)
      (W ×ˢ ball p b) := by
  let V := W ×ˢ ball p b
  let T := Ioo (-2:ℝ) 2
  let A := fun (q : (X × Coord n) × ℝ) (w : Coord n) =>
    weight r w * (q.2 * F q.1.1 (q.1.2 + q.2 • w))
  have hV : IsOpen V := ho.prod isOpen_ball
  have hA : ContDiffOn ℝ ∞ (Function.uncurry A) ((V ×ˢ T) ×ˢ region n r) := by
    let g := fun q : ((X × Coord n) × ℝ) × Coord n =>
      (q.1.1.1, q.1.1.2 + q.1.2 • q.2)
    have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
    have hgm : MapsTo g ((V ×ˢ T) ×ˢ region n r) (W ×ˢ U) := by
      intro q hq
      exact ⟨hq.1.1.1, hu (ball_subset_closedBall (scaled_shift hs hq.1.1.2 hq.1.2 hq.2))⟩
    exact ((weight_smooth n r).comp contDiff_snd).contDiffOn.mul
      ((contDiff_snd.comp contDiff_fst).contDiffOn.mul (hF.comp hg.contDiffOn hgm))
  have hA' := ContDiffOn.parametric_integral (μ := chartLebesgue n)
    (f := A) (hV.prod isOpen_Ioo) (region_compact n r) (Set.Subset.refl _) hA
    (region_compact n r).measure_lt_top.ne
  exact ContDiffOn.parametric_integral (μ := volume)
    (f := fun (q : X × Coord n) (t : ℝ) => remainder r (F q.1) q.2 t)
    hV isCompact_Icc (Set.Subset.refl _)
    (hA'.mono (Set.prod_mono (Set.Subset.refl _) enlarged_interval))
    isCompact_Icc.measure_lt_top.ne

private def compactIntegral {K : Type} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (μ : Measure K) [IsFiniteMeasure μ] :
    C(K,ℝ) →L[ℝ] ℝ := by
  have hi : ∀ f : C(K,ℝ), Integrable f μ :=
    fun f => f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  let I : C(K,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ w, f w ∂μ
      map_add' := fun f g => integral_add (hi f) (hi g)
      map_smul' := fun c f => integral_const_mul c f }
  apply I.mkContinuous (μ.real univ)
  intro f
  rw [mul_comm]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ f.norm_coe_le_norm)

private lemma mean_fixed_region {p z : Coord n} {b r : ℝ}
    (hr : 0 < r) (hs : frameBound n * r ≤ b) (hz : z ∈ ball p b)
    (f : Coord n → ℝ) :
    mean r f z 1 =
      ∫ w in closedBall p (3*b), kernel r (w-z) * f w ∂chartLebesgue n := by
  unfold mean
  simp only [one_smul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [(kernel_support hr hx).2,zero_mul])]
  have hn : ∀ w ∉ closedBall p (3*b), kernel r (w-z) * f w = 0 := by
    intro w hw
    have h : w-z ∉ region n r := by
      intro h
      have he := scaled_shift hs hz (enlarged_interval ⟨zero_le_one,le_rfl⟩) h
      apply hw
      apply ball_subset_closedBall
      simpa only [one_smul,add_sub_cancel] using he
    rw [(kernel_support hr h).2,zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hn]
  rw [← integral_add_right_eq_self (μ := chartLebesgue n)
    (fun y => kernel r (y-z) * f y) z]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp only [add_comm x z,add_sub_cancel_left]

/-- Move the cut-off instead of translating the potential. Restriction to the
    fixed compact ball and integration there are continuous linear operators. -/
private lemma mean_regular {p : Coord n} {r b : ℝ} {W : Set X}
    {u : X → C(Y,ℝ)} (c : Patch n Y)
    (hu : ContDiffOn ℝ ∞ u W) (hk : closedBall p (3*b) ⊆ c.dom)
    (hr : 0 < r) (hs : frameBound n * r ≤ b) :
    ContDiffOn ℝ ∞ (fun q : X × Coord n => mean r (u q.1 ∘ c.param) q.2 1)
      (W ×ˢ ball p b) := by
  let K := closedBall p (3*b)
  have hc : IsCompact K := isCompact_closedBall _ _
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp hc
  let μ := (chartLebesgue n).comap (Subtype.val : ↥K → Coord n)
  let : IsFiniteMeasure μ := by
    constructor
    unfold μ
    rw [Measure.comap_apply _ Subtype.val_injective
      (MeasurableEmbedding.subtype_coe hc.measurableSet).measurableSet_image'
      _ MeasurableSet.univ,Set.image_univ,Subtype.range_coe]
    exact hc.measure_lt_top
  let j : C(↥K,Y) := ⟨fun w => c.param w,
    continuous_iff_continuousAt.mpr (fun w =>
      (c.hol _ (hk w.property)).continuousAt.comp continuous_subtype_val.continuousAt)⟩
  let R := ContinuousMap.compCLM ℝ ℝ j
  let B := fun z : Coord n =>
    (⟨fun w : ↥K => kernel r (w.val-z),
      (kernel_smooth n r).continuous.comp (continuous_subtype_val.sub continuous_const)⟩ :
      C(↥K,ℝ))
  have hB : ContDiffOn ℝ ∞ B (ball p b) :=
    smoothMapsOnCompact isOpen_ball isOpen_univ (Set.subset_univ K)
      (f := fun z w => kernel r (w-z))
      ((kernel_smooth n r).comp (contDiff_snd.sub contDiff_fst)).contDiffOn
      (F := B) (fun _ _ _ => rfl)
  have hR : ContDiffOn ℝ ∞ (fun q : X × Coord n => R (u q.1)) (W ×ˢ ball p b) :=
    R.contDiff.comp_contDiffOn (hu.comp contDiff_fst.contDiffOn (fun _ hq => hq.1))
  have hP : ContDiffOn ℝ ∞ (fun q : X × Coord n => B q.2 * R (u q.1)) (W ×ˢ ball p b) :=
    (hB.comp (s := W ×ˢ ball p b) contDiff_snd.contDiffOn (fun _ hq => hq.2)).mul hR
  apply ((compactIntegral μ).contDiff.comp_contDiffOn hP).congr
  intro q hq
  rw [mean_fixed_region hr hs hq.2]
  exact (integral_subtype_comap (μ := chartLebesgue n) hc.measurableSet
    (fun w => kernel r (w-q.2) * u q.1 (c.param w))).symm

/-- Joint interior regularity for a smooth family in the uniform norm with
    jointly smooth flat Laplacians in holomorphic coordinates. -/
theorem local_potential_regularity {u : X → C(Y,ℝ)} {W : Set X}
    (ho : IsOpen W) (hu : ContDiffOn ℝ ∞ u W)
    (hs : ∀ x ∈ W, SmoothPotential (n := n) (u x))
    (hf : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun q : X × Coord n => flatLaplace (u q.1 ∘ c.param) q.2) (W ×ˢ c.dom))
    (c : Patch n Y) :
    ContDiffOn ℝ ∞ (fun q : X × Coord n => u q.1 (c.param q.2)) (W ×ˢ c.dom) := by
  intro q hq
  obtain ⟨a,ha,hu'⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (c.openDom.mem_nhds hq.2)
  let b := a/5
  have hb : 0 < b := by unfold b; positivity
  have hba : 3*b < a := by unfold b; linarith
  have hk := (closedBall_subset_closedBall hba.le).trans hu'
  obtain ⟨r,hr,hsz,hm,_⟩ := test_mean_formula (p := q.2) hb
  let m := ∫ w, kernel r w ∂chartLebesgue n
  have hc := correction_regular (F := fun x => flatLaplace (u x ∘ c.param))
    ho hk hsz (hf c)
  have hμ := mean_regular c hu hk hr hsz
  have H : ContDiffOn ℝ ∞ (fun y : X × Coord n => u y.1 (c.param y.2))
      (W ×ˢ ball q.2 b) := by
    apply ((contDiffOn_const (c := m⁻¹)).mul (hμ.sub hc)).congr
    intro y hy
    rw [local_test_identity c.openDom hu' hb hba hr hsz hy.2 ((hs _ hy.1).2 c),
      sub_sub_cancel]
    exact (inv_mul_cancel_left₀ hm.ne' _).symm
  exact (H.contDiffAt ((ho.prod isOpen_ball).mem_nhds
    ⟨hq.1,mem_ball_self hb⟩)).contDiffWithinAt

end ComplexFiberBundle.Geometry.Mabuchi.LocalPoisson
