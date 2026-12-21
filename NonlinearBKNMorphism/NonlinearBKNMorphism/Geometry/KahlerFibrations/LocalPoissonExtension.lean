import NonlinearBKNMorphism.Geometry.Mabuchi.SmoothPotentialFamilies
import NonlinearBKNMorphism.Geometry.KahlerFibrations.ChernMetricWithUnitaryLifts

noncomputable section

open Set Filter Topology
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.Mabuchi.LocalPoisson
open ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.Orbit
open ComplexFiberBundle.Geometry.Mabuchi.InducedOrbit
open ComplexFiberBundle.Geometry.Mabuchi.PotentialConnection
open MeasureTheory Metric

/-! The parameter set on which the potential equation holds need not be
open. To extend potentials, first extend each bounded evaluation functional
on the graph of finitely many Laplacian observations. Off the prescribed
set this provides bounded samples, with no continuity in the spatial
variable. An extension of integration on continuous functions then gives
smooth regularized averages. -/

private structure Sample (K : Type) where
  val : K

private instance (K : Type) : TopologicalSpace (Sample K) := ⊥
private instance (K : Type) : DiscreteTopology (Sample K) := ⟨rfl⟩

private abbrev Values (K : Type) := BoundedContinuousFunction (Sample K) ℝ

section
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {G : Type*} [AddCommGroup G] [Module ℝ G] {K : Type}

private lemma extend_along (P : G →ₗ[ℝ] U) (hi : Function.Injective P)
    (L : G →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ g, ‖L g‖ ≤ C * ‖P g‖) :
    ∃ T : U →L[ℝ] ℝ, ‖T‖ ≤ C ∧ ∀ g, T (P g) = L g := by
  let e := LinearEquiv.ofInjective P hi
  let R := L.comp e.symm.toLinearMap
  have h : ∀ x : LinearMap.range P, ‖R x‖ ≤ C * ‖x‖ := by
    intro x
    have hx : P (e.symm x) = x.val := LinearEquiv.ofInjective_symm_apply _ _
    change ‖L (e.symm x)‖ ≤ C * ‖x.val‖
    simpa only [hx] using hb (e.symm x)
  let B := R.mkContinuous C h
  obtain ⟨T,hT,hn⟩ := exists_extension_norm_eq (LinearMap.range P) B
  refine ⟨T,hn.le.trans (B.opNorm_le_bound hC h),fun g => ?_⟩
  refine (hT (e g)).trans ?_
  exact congrArg L (e.symm_apply_apply g)

private def collect (L : K → U →L[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i, ‖L i‖ ≤ C) :
    U →L[ℝ] Values K := by
  have h (u : U) (i : Sample K) : ‖L i.val u‖ ≤ C * ‖u‖ :=
    ((L i.val).le_opNorm u).trans (mul_le_mul_of_nonneg_right (hb i.val) (norm_nonneg u))
  let T : U →ₗ[ℝ] Values K :=
    { toFun := fun u => BoundedContinuousFunction.ofNormedAddCommGroup
        (fun i => L i.val u) continuous_of_discreteTopology _ (h u)
      map_add' := fun u v => BoundedContinuousFunction.ext (fun i => map_add (L i.val) u v)
      map_smul' := fun r u => BoundedContinuousFunction.ext (fun i => map_smul (L i.val) r u) }
  exact T.mkContinuous C (fun u => (BoundedContinuousFunction.norm_le
    (mul_nonneg hC (norm_nonneg u))).mpr (h u))

private lemma bounded_samples {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (P : Submodule ℝ (U × C(Y,ℝ))) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ p ∈ P, ‖p.2‖ ≤ C * ‖p.1‖) (j : K → Y) :
    ∃ T : U →L[ℝ] Values K, ∀ p ∈ P, ∀ i : Sample K, T p.1 i = p.2 (j i.val) := by
  let A := (LinearMap.fst ℝ U C(Y,ℝ)).comp P.subtype
  have ha : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro p hp
    have h := hb p.val p.property
    change p.val.1 = 0 at hp
    rw [hp,norm_zero,mul_zero] at h
    exact Subtype.ext (Prod.ext hp (norm_le_zero_iff.mp h))
  let L := fun i => (ContinuousMap.evalCLM ℝ (M := ℝ) (j i)).toLinearMap.comp
    ((LinearMap.snd ℝ U C(Y,ℝ)).comp P.subtype)
  choose R hr he using fun i => extend_along A ha (L i) hC
    (fun p => (p.val.2.norm_coe_le_norm (j i)).trans (hb p.val p.property))
  exact ⟨collect R hC hr,fun p hp i => he i.val ⟨p,hp⟩⟩

variable [TopologicalSpace K] [CompactSpace K]

private def sample : C(K,ℝ) →L[ℝ] Values K :=
  collect (fun i => ContinuousMap.evalCLM ℝ i) zero_le_one (fun i =>
    (ContinuousMap.evalCLM ℝ (M := ℝ) i).opNorm_le_bound zero_le_one
      (fun f => by rw [one_mul]; exact f.norm_coe_le_norm i))

private lemma extend_integral (I : C(K,ℝ) →L[ℝ] ℝ) :
    ∃ J : Values K →L[ℝ] ℝ, ∀ f : C(K,ℝ), J (sample f) = I f := by
  have hs : Function.Injective (sample (K := K)) := by
    intro f g h
    exact ContinuousMap.ext fun x => congrArg (fun a : Values K => a ⟨x⟩) h
  have hn (f : C(K,ℝ)) : ‖f‖ ≤ ‖sample f‖ :=
    (f.norm_le (norm_nonneg _)).mpr fun x => (sample f).norm_coe_le_norm ⟨x⟩
  obtain ⟨J,_,he⟩ := extend_along sample.toLinearMap hs I.toLinearMap (norm_nonneg I)
    (fun f => (I.le_opNorm f).trans (mul_le_mul_of_nonneg_left (hn f) (norm_nonneg I)))
  exact ⟨J,he⟩

end

section
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {W D : Set X}

private lemma ddc_smul (r : ℝ) {u : Y → ℝ} (hu : SmoothPotential (n := n) u)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
    ddc (r • u) c z a b = r * ddc u c z a b := by
  have hs := (hu.2 c).contDiffAt (c.openDom.mem_nhds hz)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (u ∘ c.param)) z := hs.fderiv_right (by simp)
  have he : fderiv ℝ (fderiv ℝ ((r • u) ∘ c.param)) z =
      r • fderiv ℝ (fderiv ℝ (u ∘ c.param)) z := by
    apply HasFDerivAt.fderiv
    refine ((hd.differentiableAt (by simp)).hasFDerivAt.const_smul r).congr_of_eventuallyEq ?_
    filter_upwards [c.openDom.mem_nhds hz] with x hx
    exact ((patchDiff hu c x hx).hasFDerivAt.const_smul r).fderiv
  simp only [ddc,he,smul_apply,smul_eq_mul]
  ring

/-- The graph pairs the finitely many observed restrictions of Δu with
the continuous function u. Only the function, not its derivatives, is
measured in the target norm. -/
private def poissonGraph (b : Y) (F : Finset (Patch n Y × Set (Coord n)))
    (hF : ∀ i ∈ F, IsCompact i.2 ∧ i.2 ⊆ i.1.dom) :
    Submodule ℝ (((i : ↥F) → C(↥i.val.2,ℝ)) × C(Y,ℝ)) where
  carrier := {p | SmoothPotential (n := n) p.2 ∧ p.2 b = 0 ∧
    ∀ i : ↥F, ∀ z : ↥i.val.2, p.1 i z = flatLaplace (p.2 ∘ i.val.1.param) z}
  zero_mem' := by
    have hs : SmoothPotential (n := n) (0 : Y → ℝ) := ⟨continuous_const,fun _ => contDiffOn_const⟩
    refine ⟨hs,rfl,?_⟩
    intro i z
    change 0 = flatLaplace ((0 : Y → ℝ) ∘ i.val.1.param) z
    rw [flatLaplace_eq_trace_ddc hs _ ((hF i.val i.property).2 z.property)]
    simp [ddc]
  add_mem' := by
    rintro p q ⟨hp,hpb,ep⟩ ⟨hq,hqb,eq⟩
    have hs : SmoothPotential (n := n) ((p.2 : Y → ℝ) + (q.2 : Y → ℝ)) :=
      ⟨hp.1.add hq.1,fun c => (hp.2 c).add (hq.2 c)⟩
    refine ⟨hs,by change p.2 b + q.2 b = 0; rw [hpb,hqb,add_zero],?_⟩
    intro i z
    have hz := (hF i.val i.property).2 z.property
    change p.1 i z + q.1 i z =
      flatLaplace (((p.2 : Y → ℝ) + (q.2 : Y → ℝ)) ∘ i.val.1.param) z
    rw [ep,eq,flatLaplace_eq_trace_ddc hp _ hz,flatLaplace_eq_trace_ddc hq _ hz,
      flatLaplace_eq_trace_ddc hs _ hz,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := realDDC_sub hs hq _ _ hz (realFrame n (j,false)) (realFrame n (j,true))
    rw [add_sub_cancel_right] at h
    linarith only [h]
  smul_mem' := by
    rintro r p ⟨hp,hpb,ep⟩
    have hs : SmoothPotential (n := n) (r • (p.2 : Y → ℝ)) :=
      ⟨continuous_const.smul hp.1,fun c => contDiffOn_const.smul (hp.2 c)⟩
    refine ⟨hs,by change r * p.2 b = 0; rw [hpb,mul_zero],?_⟩
    intro i z
    have hz := (hF i.val i.property).2 z.property
    change r * p.1 i z = flatLaplace ((r • (p.2 : Y → ℝ)) ∘ i.val.1.param) z
    rw [ep,flatLaplace_eq_trace_ddc hp _ hz,flatLaplace_eq_trace_ddc hs _ hz,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ddc_smul r hp _ _ hz]
    ring

variable [ConnectedSpace Y]

/-- Only the pointwise evaluations are extended. The smooth dependence is
in the sup norm on bounded samples, even outside the prescribed parameters. -/
private lemma smooth_samples {K : Type} (j : K → Y)
    {u : X → C(Y,ℝ)} (b : Y) (ho : IsOpen D) (hi : W ⊆ D)
    (hs : ∀ x ∈ W, SmoothPotential (n := n) (u x)) (hb : ∀ x ∈ W, u x b = 0)
    (A : Patch n Y → X → Coord n → ℝ)
    (hf : ∀ c, ContDiffOn ℝ ∞ (Function.uncurry (A c)) (D ×ˢ c.dom))
    (he : ∀ q ∈ W, ∀ c, ∀ z ∈ c.dom, A c q z = flatLaplace (u q ∘ c.param) z) :
    ∃ g : X → Values K, ContDiffOn ℝ ∞ g D ∧ ∀ x ∈ W, ∀ i : Sample K, g x i = u x (j i.val) := by
  classical
  obtain ⟨F,hF,C,hC,h⟩ := anchored_potential_estimate (n := n) b
  let : ∀ i : ↥F, CompactSpace ↥i.val.2 := fun i =>
    isCompact_iff_compactSpace.mp (hF i.val i.property).1
  let G := poissonGraph b F hF
  have hbound : ∀ p ∈ G, ‖p.2‖ ≤ C * ‖p.1‖ := by
    rintro p ⟨hp,hpb,ep⟩
    apply (p.2.norm_le (by positivity)).mpr
    intro y
    rw [Real.norm_eq_abs]
    refine h p.2 hp hpb ‖p.1‖ (norm_nonneg _) ?_ y
    intro i hi z hz
    let j : ↥F := ⟨i,hi⟩
    let w : ↥j.val.2 := ⟨z,hz⟩
    change |flatLaplace (p.2 ∘ j.val.1.param) w| ≤ ‖p.1‖
    rw [← ep j w,← Real.norm_eq_abs]
    exact ((p.1 j).norm_coe_le_norm w).trans (norm_le_pi_norm p.1 j)
  let f : X → ((i : ↥F) → C(↥i.val.2,ℝ)) := fun x i =>
    if hx : x ∈ D then
      ⟨fun z => A i.val.1 x z,(hf i.val.1).continuousOn.comp_continuous
        (continuous_const.prodMk continuous_subtype_val)
        (fun z => ⟨hx,(hF i.val i.property).2 z.property⟩)⟩
    else 0
  have ha : ∀ x ∈ D, ∀ i : ↥F, ∀ z : ↥i.val.2,
      f x i z = A i.val.1 x z := by
    intro x hx i z
    simp only [f,dite_eq_left hx]
    rfl
  have hf' : ContDiffOn ℝ ∞ f D := by
    apply contDiffOn_pi.mpr
    intro i
    exact smoothMapsOnCompact ho i.val.1.openDom (hF i.val i.property).2
      (f := A i.val.1) (hf i.val.1) (F := fun x => f x i) (fun x hx => ha x hx i)
  obtain ⟨T,hT⟩ := bounded_samples G hC.le hbound j
  refine ⟨T ∘ f,T.contDiff.comp_contDiffOn hf',fun x hx => hT (f x,u x) ?_⟩
  refine ⟨hs x hx,hb x hx,fun i z => ?_⟩
  exact (ha x (hi hx) i z).trans (he x hx i.val.1 _ ((hF i.val i.property).2 z.property))

end

section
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

variable [BorelSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
  [ConnectedSpace Y] [FiniteDimensional ℝ X] {W D : Set X}

private lemma mean_extension {p : Coord n} {r b : ℝ}
    {u : X → C(Y,ℝ)} (a : Y) (ho : IsOpen D) (hi : W ⊆ D)
    (hu : ∀ x ∈ W, SmoothPotential (n := n) (u x)) (hb : ∀ x ∈ W, u x a = 0)
    (A : Patch n Y → X → Coord n → ℝ)
    (hf : ∀ c, ContDiffOn ℝ ∞ (Function.uncurry (A c)) (D ×ˢ c.dom))
    (he : ∀ q ∈ W, ∀ c, ∀ z ∈ c.dom, A c q z = flatLaplace (u q ∘ c.param) z)
    (c : Patch n Y) (hk : closedBall p (3*b) ⊆ c.dom)
    (hr : 0 < r) (hs : frameBound n * r ≤ b) :
    ∃ M : X × Coord n → ℝ, ContDiffOn ℝ ∞ M (D ×ˢ ball p b) ∧
      ∀ q ∈ W, ∀ z ∈ ball p b, M (q,z) = mean r (u q ∘ c.param) z 1 := by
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
  obtain ⟨g,hg,eg⟩ := smooth_samples (u := u) j a ho hi hu hb A hf he
  obtain ⟨J,hJ⟩ := extend_integral (compactIntegral μ)
  let M := fun q : X × Coord n => J (sample (B q.2) * g q.1)
  have hM : ContDiffOn ℝ ∞ M (D ×ˢ ball p b) := by
    apply J.contDiff.comp_contDiffOn
    exact (sample.contDiff.comp_contDiffOn (hB.comp (s := D ×ˢ ball p b) contDiff_snd.contDiffOn
      (fun _ hq => hq.2))).mul (hg.comp (s := D ×ˢ ball p b) contDiff_fst.contDiffOn (fun _ hq => hq.1))
  refine ⟨M,hM,fun x hx z hz => ?_⟩
  have eg' : sample (B z) * g x = sample (B z * R (u x)) := by
    refine BoundedContinuousFunction.ext fun i => ?_
    change B z i.val * g x i = B z i.val * u x (j i.val)
    rw [eg x hx]
  unfold M
  rw [eg',hJ,mean_fixed_region hr hs hz]
  exact integral_subtype_comap (μ := chartLebesgue n) hc.measurableSet
    (fun w => kernel r (w-z) * u x (c.param w))

/-- Joint smooth extension on an open ball in any fiber chart. Equality
with the given potentials is required only for the parameters in W. -/
theorem local_poisson_extension
    {u : X → C(Y,ℝ)} (a : Y) (ho : IsOpen D) (hi : W ⊆ D)
    (hu : ∀ x ∈ W, SmoothPotential (n := n) (u x)) (hb : ∀ x ∈ W, u x a = 0)
    (A : Patch n Y → X → Coord n → ℝ)
    (hf : ∀ c, ContDiffOn ℝ ∞ (Function.uncurry (A c)) (D ×ˢ c.dom))
    (he : ∀ q ∈ W, ∀ c, ∀ z ∈ c.dom, A c q z = flatLaplace (u q ∘ c.param) z)
    (c : Patch n Y) (p : Coord n) (hp : p ∈ c.dom) :
    ∃ b : ℝ, 0 < b ∧ ball p b ⊆ c.dom ∧ ∃ g : X × Coord n → ℝ,
      ContDiffOn ℝ ∞ g (D ×ˢ ball p b) ∧ ∀ q ∈ W, ∀ z ∈ ball p b, g (q,z) = u q (c.param z) := by
  obtain ⟨d,hd,hk⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (c.openDom.mem_nhds hp)
  let b := d/5
  have hb' : 0 < b := by unfold b; positivity
  have hbd : 3*b < d := by unfold b; linarith
  have hk' := (closedBall_subset_closedBall hbd.le).trans hk
  obtain ⟨r,hr,hs,hm,_⟩ := test_mean_formula (p := p) hb'
  let m := ∫ w, kernel r w ∂chartLebesgue n
  obtain ⟨M,hM,eM⟩ := mean_extension (u := u) a ho hi hu hb A hf he c hk' hr hs
  have hc := correction_regular (F := A c) ho hk' hs (hf c)
  refine ⟨b,hb',(ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith : b ≤ 3*b))).trans hk',
    fun t => m⁻¹ * (M t - correction r (A c t.1) t.2),contDiffOn_const.mul (hM.sub hc),?_⟩
  intro q hq z hz
  have hcorr : correction r (A c q) z = correction r (flatLaplace (u q ∘ c.param)) z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (region_compact n r).measurableSet] with w hw
    have hy := hk' (ball_subset_closedBall (scaled_shift hs hz (enlarged_interval ht) hw))
    rw [he q hq c _ hy]
  change m⁻¹ * (M (q,z) - correction r (A c q) z) = _
  rw [eM q hq z hz,hcorr,local_test_identity c.openDom hk hb' hbd hr hs hz ((hu q hq).2 c),
    sub_sub_cancel]
  exact inv_mul_cancel_left₀ hm.ne' _

end
end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
