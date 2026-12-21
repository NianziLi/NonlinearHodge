import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatBochnerEstimates


open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
set_option maxHeartbeats 2700000
noncomputable section
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If the first derivative vanishes at a local maximum, the second
derivative is nonpositive. This version only needs the indicated germs. -/
lemma second_nonpos {f : ℝ → ℝ} (hm : IsLocalMax f 0)
    (hd : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ f t) {a : ℝ}
    (h : HasDerivAt (deriv f) a 0) : a ≤ 0 := by
  by_contra! ha
  have hn : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < deriv f t := by
    filter_upwards [h.tendsto_slope_zero_right.eventually (lt_mem_nhds ha),
      self_mem_nhdsWithin] with t ht ht'
    simp only [zero_add,smul_eq_mul,hm.deriv_eq_zero,sub_zero] at ht
    exact pos_of_mul_pos_right ht (inv_pos.mpr (show 0 < t from ht')).le
  obtain ⟨δ,hδ,hpos⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
  obtain ⟨ε,hε,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (show _ ∈ 𝓝 (0:ℝ) from hd.and hm)
  let b := min δ ε
  have hb : 0 < b := lt_min hδ hε
  have hs {t : ℝ} (ht : t ∈ Icc 0 b) :
      DifferentiableAt ℝ f t ∧ f t ≤ f 0 :=
    hsub (by rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
             exact ht.2.trans (min_le_right _ _))
  obtain ⟨c,hc,hc'⟩ := exists_deriv_eq_slope f hb
    (fun _ h => (hs h).1.continuousAt.continuousWithinAt)
    (fun _ h => (hs (Ioo_subset_Icc_self h)).1.differentiableWithinAt)
  have hpc : 0 < deriv f c := hpos ⟨hc.1,hc.2.trans_le (min_le_left _ _)⟩
  rw [hc'] at hpc
  exact hpc.not_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hs (right_mem_Icc.mpr hb.le)).2) (sub_nonneg.mpr hb.le))

def spaceGrad (w : E × ℝ → ℝ) (p : E × ℝ) : E →L[ℝ] ℝ :=
  (fderiv ℝ w p).comp (ContinuousLinearMap.inl ℝ E ℝ)

def spaceHess (w : E × ℝ → ℝ) (p : E × ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  (fderiv ℝ (spaceGrad w) p).comp (ContinuousLinearMap.inl ℝ E ℝ)

def timeDeriv (w : E × ℝ → ℝ) (p : E × ℝ) := fderiv ℝ w p (0,1)

lemma grad_fderiv {w : E × ℝ → ℝ} {p : E × ℝ} (hw : ContDiffAt ℝ 2 w p) :
    HasFDerivAt (spaceGrad w)
      (((ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip
        (ContinuousLinearMap.inl ℝ E ℝ)).comp (fderiv ℝ (fderiv ℝ w) p)) p := by
  exact ((ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip
    (ContinuousLinearMap.inl ℝ E ℝ)).hasFDerivAt.comp _
      ((hw.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt

lemma spaceHess_eq {w : E × ℝ → ℝ} {p : E × ℝ} (hw : ContDiffAt ℝ 2 w p) (v u : E) :
    spaceHess w p v u = fderiv ℝ (fderiv ℝ w) p (v,0) (u,0) := by
  unfold spaceHess
  rw [(grad_fderiv hw).fderiv]
  rfl

lemma fderiv_line {w : E × ℝ → ℝ} {p : E × ℝ} (hw : ContDiffAt ℝ 2 w p) (v : E × ℝ)
    (c : ℝ) (f : ℝ → ℝ) (he : f = fun t => w (p + t • v) - t * c)
    (hm : IsLocalMax f 0) :
    fderiv ℝ w p v = c ∧ fderiv ℝ (fderiv ℝ w) p v v ≤ 0 := by
  let l := fun t : ℝ => p + t • v
  have hl (t : ℝ) : HasDerivAt l v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add p
  have hl0 : l 0 = p := by simp [l]
  have he' : ∀ᶠ t in 𝓝 0, HasDerivAt f (fderiv ℝ w (l t) v - c) t := by
    have hlp : Tendsto l (𝓝 0) (𝓝 p) := hl0 ▸ (hl 0).continuousAt
    filter_upwards [hlp.eventually (hw.eventually (by simp))] with t ht
    rw [he]
    simpa only [one_mul,Pi.sub_def,Function.comp_def,l] using (((ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      t (hl t)).sub ((hasDerivAt_id' t).mul_const c))
  have h0 := hm.hasDerivAt_eq_zero he'.self_of_nhds
  rw [hl0] at h0
  refine ⟨sub_eq_zero.mp h0,second_nonpos hm (he'.mono fun _ h => h.differentiableAt) ?_⟩
  have hD := (hw.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have hW := (hD.hasFDerivAt.clm_apply (hasFDerivAt_const v p))
  have hW' : HasDerivAt (fun t => fderiv ℝ w (l t) v - c)
      (fderiv ℝ (fderiv ℝ w) p v v) 0 := by
    have ht := hW
    rw [← hl0] at ht
    simpa [hl0] using (ht.comp_hasDerivAt 0 (hl 0)).sub_const c
  exact hW'.congr_of_eventuallyEq (he'.mono fun _ h => h.deriv)

/-- Move the plane forward from the past until the first contact. -/
lemma firstContact {K : Set (E × ℝ)} (hK : IsCompact K)
    (w : E × ℝ → ℝ) (hw : Continuous w) (hs : ∀ p, 0 < w p → p ∈ K)
    (l : E →L[ℝ] ℝ) (a : ℝ) (hl : ∀ p ∈ K, 0 < l p.1 + a)
    (hhigh : ∃ p ∈ K, l p.1 + a ≤ w p) :
    ∃ p ∈ K, w p = l p.1 + a ∧
      ∀ q ∈ K, q.2 ≤ p.2 → w q ≤ l q.1 + a := by
  let T := K ∩ {p | l p.1 + a ≤ w p}
  have hT : IsCompact T := hK.inter_right
    (isClosed_le ((l.continuous.comp continuous_fst).add continuous_const) hw)
  obtain ⟨p,hp,hm⟩ := hT.exists_isMinOn
    (show T.Nonempty from by obtain ⟨p,hp,h⟩ := hhigh; exact ⟨p,hp,h⟩)
    continuous_snd.continuousOn
  have hc (q : E × ℝ) (hq : q ∈ K) (hqp : q.2 ≤ p.2) : w q ≤ l q.1 + a := by
    by_contra! hlt
    have he : ∀ᶠ t in 𝓝[<] q.2, l q.1 + a < w (q.1,t) :=
      ((hw.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).eventually (lt_mem_nhds hlt)
    obtain ⟨t,ht,ht'⟩ := (he.and self_mem_nhdsWithin).exists
    have htK := hs (q.1,t) ((hl q hq).trans ht)
    have ht0 : p.2 ≤ t := hm (show (q.1,t) ∈ T from ⟨htK,ht.le⟩)
    exact (show t < q.2 from ht').not_ge (hqp.trans ht0)
  exact ⟨p,hp.1,le_antisymm (hc p hp.1 le_rfl) hp.2,hc⟩

lemma contact_conditions {K : Set (E × ℝ)}
    {w : E × ℝ → ℝ} (hw : Continuous w) (hs : ∀ p, 0 < w p → p ∈ K)
    {p : E × ℝ} (h2 : ContDiffAt ℝ 2 w p) (hp : 0 < w p)
    {l : E →L[ℝ] ℝ} {a : ℝ} (he : w p = l p.1 + a)
    (hc : ∀ q ∈ K, q.2 ≤ p.2 → w q ≤ l q.1 + a) :
    spaceGrad w p = l ∧ 0 ≤ timeDeriv w p ∧ ∀ v, spaceHess w p v v ≤ 0 := by
  have hh (v : E × ℝ) : ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ K := by
    have h : Continuous (fun t : ℝ => w (p + t • v)) :=
      hw.comp (continuous_const.add (continuous_id.smul continuous_const))
    exact (h.continuousAt.eventually (lt_mem_nhds (show 0 < w (p + (0:ℝ) • v)
      by simpa using hp))).mono fun t ht => hs _ ht
  have hspace (v : E) : spaceGrad w p v = l v ∧ spaceHess w p v v ≤ 0 := by
    unfold spaceGrad
    rw [spaceHess_eq h2]
    refine fderiv_line h2 (v,0) (l v) _ rfl ?_
    change ∀ᶠ t : ℝ in 𝓝 0, w (p + t • (v,0)) - t * l v ≤ w (p + (0:ℝ) • (v,0)) - 0 * l v
    filter_upwards [hh (v,0)] with t ht
    have h := hc _ ht (by simp)
    simp only [Prod.fst_add,Prod.smul_fst,map_add,map_smul,smul_eq_mul] at h
    simp only [zero_smul,add_zero,zero_mul,sub_zero,he]
    linarith
  refine ⟨ContinuousLinearMap.ext fun v => (hspace v).1,?_,fun v => (hspace v).2⟩
  let f := fun t : ℝ => p + t • ((0,1) : E × ℝ)
  have ht : HasDerivAt f ((0,1) : E × ℝ) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0:ℝ)).smul_const ((0,1) : E × ℝ)).const_add p
  have h0 : f 0 = p := by simp [f]
  have hd : HasDerivAt (w ∘ f) (timeDeriv w p) 0 := by
    have h := (h2.differentiableAt (by simp)).hasFDerivAt
    rw [← h0] at h
    simpa only [h0,timeDeriv] using h.comp_hasDerivAt 0 ht
  apply ge_of_tendsto hd.tendsto_slope_zero_left
  filter_upwards [(hh (0,1)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with t ht ht'
  have htn : t ≤ 0 := (show t < 0 from ht').le
  have h := hc _ ht (by simpa using htn)
  simp only [Prod.fst_add, Prod.smul_fst,smul_zero,add_zero] at h
  rw [zero_add,Function.comp_apply,Function.comp_apply,h0,he,smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr htn) (sub_nonpos.mpr h)
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
set_option maxHeartbeats 2700000
noncomputable section
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [FiniteDimensional ℝ E]

lemma prodDet {F : E × ℝ →ₗ[ℝ] E × ℝ} {A : E →ₗ[ℝ] E}
    {B : ℝ →ₗ[ℝ] E} {C : E →ₗ[ℝ] ℝ} {D : ℝ →ₗ[ℝ] ℝ}
    (h : ∀ x y, F (x,y) = (A x + B y,C x + D y)) (hc : C = 0 ∨ B = 0) :
    F.det = A.det * D 1 := by
  let b := Module.finBasis ℝ E
  let s := Module.finBasis ℝ ℝ
  have he : LinearMap.toMatrix (b.prod s) (b.prod s) F =
      Matrix.fromBlocks (LinearMap.toMatrix b b A) (LinearMap.toMatrix s b B)
        (LinearMap.toMatrix b s C) (LinearMap.toMatrix s s D) := by
    ext i j
    cases i <;> cases j <;>
      simp [LinearMap.toMatrix_apply,Module.Basis.prod_apply,h]
  rw [← LinearMap.det_toMatrix (b.prod s),he]
  rcases hc with hC | hB
  · rw [hC,map_zero,Matrix.det_fromBlocks_zero₂₁,LinearMap.det_toMatrix,
      LinearMap.det_toMatrix,LinearMap.det_ring]
  · rw [hB,map_zero,Matrix.det_fromBlocks_zero₁₂,LinearMap.det_toMatrix,
      LinearMap.det_toMatrix,LinearMap.det_ring]

lemma shearDet (F : E × ℝ →L[ℝ] E × ℝ) (A : E →L[ℝ] E)
    (l : E →L[ℝ] ℝ) (t : ℝ)
    (hA : ∀ v, (F (v,0)).1 = A v)
    (ht : ∀ p, (F p).2 + l (F p).1 = t * p.2) :
    F.det = A.det * t := by
  let L : E × ℝ →ₗ[ℝ] E × ℝ := (LinearMap.fst ℝ _ _).prod
    ((l.toLinearMap.comp (LinearMap.fst ℝ _ _)) + LinearMap.snd ℝ _ _)
  have hl : L.det = 1 := by
    have h : L.det = (LinearMap.id : E →ₗ[ℝ] E).det * (LinearMap.id : ℝ →ₗ[ℝ] ℝ) 1 :=
      prodDet (B := 0) (C := l.toLinearMap) (fun x y => by simp [L]) (Or.inr rfl)
    simpa using h
  let B : ℝ →ₗ[ℝ] E := (LinearMap.fst ℝ _ _).comp
    (F.toLinearMap.comp (LinearMap.inr ℝ E ℝ))
  have h : (L.comp F.toLinearMap).det = A.toLinearMap.det * (LinearMap.mulLeft ℝ t) 1 := by
    refine prodDet (B := B) (C := 0) (fun x y => ?_) (Or.inl rfl)
    apply Prod.ext
    · change (F (x,y)).1 = A x + (F (0,y)).1
      rw [← hA,← Prod.fst_add,← map_add]
      simp
    · change l (F (x,y)).1 + (F (x,y)).2 = 0 + t * y
      rw [add_comm,ht,zero_add]
  rw [LinearMap.det_comp,hl,one_mul] at h
  simpa [ContinuousLinearMap.det] using h

/-- Slope and intercept of the affine spatial tangent plane. -/
def planeMap (A : E ≃L[ℝ] E →L[ℝ] ℝ) (w : E × ℝ → ℝ) (p : E × ℝ) : E × ℝ :=
  (A.symm (spaceGrad w p),w p - spaceGrad w p p.1)

lemma planeMap_det (A : E ≃L[ℝ] E →L[ℝ] ℝ) {w : E × ℝ → ℝ} {p : E × ℝ}
    (hw : ContDiffAt ℝ 2 w p) :
    (fderiv ℝ (planeMap A w) p).det =
    (A.symm.toContinuousLinearMap.comp (spaceHess w p)).det * timeDeriv w p := by
  have hg := (grad_fderiv hw).differentiableAt.hasFDerivAt
  have hd := (hw.differentiableAt (by simp)).hasFDerivAt
  let P := ContinuousLinearMap.fst ℝ E ℝ
  have hf := (A.symm.toContinuousLinearMap.hasFDerivAt.comp _ hg).prodMk
    (hd.sub (hg.clm_apply P.hasFDerivAt))
  unfold planeMap
  rw [show fderiv ℝ (fun p => (A.symm (spaceGrad w p),w p - spaceGrad w p p.1)) p =
      _ from hf.fderiv]
  let l : E →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ p.1).comp A.toContinuousLinearMap
  apply shearDet _ _ l _
  · intro v
    rfl
  intro y
  change fderiv ℝ w p y -
    (spaceGrad w p y.1 + fderiv ℝ (spaceGrad w) p y p.1) +
    A (A.symm (fderiv ℝ (spaceGrad w) p y)) p.1 = _
  rw [A.apply_symm_apply]
  have hy : y = (y.1,0) + y.2 • ((0,1) : E × ℝ) := by simp
  have h := congrArg (fderiv ℝ w p) hy
  rw [map_add,map_smul,smul_eq_mul] at h
  change _ - (fderiv ℝ w p (y.1,0) + _) + _ = fderiv ℝ w p (0,1) * y.2
  rw [h]
  ring

omit [FiniteDimensional ℝ E] in
lemma planeMap_smooth (A : E ≃L[ℝ] E →L[ℝ] ℝ) {w : E × ℝ → ℝ}
    (hw : ContDiff ℝ 2 w) : ContDiff ℝ 1 (planeMap A w) := by
  have hg : ContDiff ℝ 1 (spaceGrad w) :=
    ((ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ E ℝ)).contDiff.comp (hw.fderiv_right le_rfl)
  exact (A.symm.toContinuousLinearMap.contDiff.comp hg).prodMk
    ((hw.of_le (by decide)).sub (hg.clm_apply contDiff_fst))

omit [FiniteDimensional ℝ E] in
lemma testingBall (A : E ≃L[ℝ] E →L[ℝ] ℝ) {K : Set (E × ℝ)} (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ s : E × ℝ, s ∈ ball (0,(1/2:ℝ)) r →
      ∀ p ∈ K, A s.1 p.1 + s.2 ∈ Ioo (1/4:ℝ) 1 := by
  let z : E × ℝ := (0,1/2)
  let f := fun y : (E × ℝ) × E × ℝ => A y.1.1 y.2.1 + y.1.2
  have hf : Continuous f := ((A.continuous.comp (continuous_fst.comp continuous_fst)).clm_apply
    (𝕜 := ℝ) (continuous_fst.comp continuous_snd)).add (continuous_snd.comp continuous_fst)
  have hs : {z} ×ˢ K ⊆ f ⁻¹' Ioo (1/4:ℝ) 1 := by
    rintro ⟨s,p⟩ ⟨hs,_⟩
    change s = z at hs
    subst s
    norm_num [f,z]
  obtain ⟨u,v,hu,_,hus,hvs,hsub⟩ := generalized_tube_lemma isCompact_singleton hK
    (isOpen_Ioo.preimage hf) hs
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp hu z (hus rfl)
  exact ⟨min r 1,lt_min hr one_pos,min_le_right _ _,fun s hs p hp =>
    hsub (show (s,p) ∈ u ×ˢ v from ⟨hr' (ball_subset_ball (min_le_left _ _) hs),hvs hp⟩)⟩

def ContactPoint (A : E ≃L[ℝ] E →L[ℝ] ℝ) (w : E × ℝ → ℝ) (p : E × ℝ) : Prop :=
  1/4 < w p ∧ ‖A.symm (spaceGrad w p)‖ ≤ 1 ∧
  0 ≤ timeDeriv w p ∧ ∀ v, spaceHess w p v v ≤ 0

/-- The contact image contains a fixed open ball in the space of planes.
No injectivity is needed in the area estimate. -/
theorem contactEstimate [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (E × ℝ)) [μ.IsAddHaarMeasure]
    (A : E ≃L[ℝ] E →L[ℝ] ℝ) {K : Set (E × ℝ)} (hK : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∀ (w F : E × ℝ → ℝ),
      ContDiff ℝ 2 w → (∀ p, 0 < w p → p ∈ K) → (∃ p ∈ K, w p = 1) →
      ContinuousOn F K → (∀ p ∈ K, 0 ≤ F p) →
      (∀ p ∈ K, ContactPoint A w p →
        |(A.symm.toContinuousLinearMap.comp (spaceHess w p)).det * timeDeriv w p| ≤ F p) →
      c ≤ ∫ p in K, F p ∂μ := by
  obtain ⟨r,hr,hr',ht⟩ := testingBall A hK
  let Y := ball ((0,1/2) : E × ℝ) r
  have hy : 0 < μ.real Y :=
    ENNReal.toReal_pos (measure_ball_pos μ _ hr).ne' measure_ball_lt_top.ne
  refine ⟨μ.real Y,hy,?_⟩
  rintro w F hw hs ⟨u,hu,hw1⟩ hf hpos hdet
  let D := fun p => |(fderiv ℝ (planeMap A w) p).det|
  have hd : Continuous D :=
    (ContinuousLinearMap.continuous_det.comp
      ((planeMap_smooth A hw).continuous_fderiv one_ne_zero)).abs
  let X := K ∩ {p | D p ≤ F p}
  have hX : MeasurableSet X := by
    have h : IsClosed (K ∩ (fun p => D p - F p) ⁻¹' Iic (0:ℝ)) :=
      (hd.continuousOn.sub hf).preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic
    simpa only [X,Set.preimage,mem_Iic,sub_nonpos] using h.measurableSet
  have hsub : Y ⊆ planeMap A w '' X := by
    intro s hsy
    have hup := ht s hsy
    obtain ⟨p,hp,he,hc⟩ := firstContact hK w hw.continuous hs (A s.1) s.2
      (fun q hq => lt_trans (by norm_num) (hup q hq).1)
      ⟨u,hu,hw1.symm ▸ (hup u hu).2.le⟩
    have hpw : 1/4 < w p := he.symm ▸ (hup p hp).1
    obtain ⟨hgrad,htime,hhess⟩ := contact_conditions hw.continuous hs hw.contDiffAt
      (lt_trans (by norm_num) hpw) he hc
    have hn : ‖s.1‖ ≤ 1 := by
      have hdist : dist s.1 (0:E) ≤ dist s ((0,1/2) : E × ℝ) := le_max_left _ _
      rw [dist_zero_right] at hdist
      exact hdist.trans ((mem_ball.mp hsy).le.trans hr')
    refine ⟨p,⟨hp,?_⟩,?_⟩
    · change D p ≤ F p
      unfold D
      rw [planeMap_det A hw.contDiffAt]
      exact hdet p hp ⟨hpw,by rw [hgrad,A.symm_apply_apply]; exact hn,htime,hhess⟩
    · simp [planeMap,hgrad,he]
  have hnn : 0 ≤ᵐ[μ.restrict K] F :=
    (ae_restrict_mem hK.measurableSet).mono fun p hp => hpos p hp
  have hi : Integrable F (μ.restrict K) := hf.integrableOn_compact hK
  rw [Measure.real_def,integral_eq_lintegral_of_nonneg_ae hnn hi.aestronglyMeasurable]
  apply ENNReal.toReal_mono
  · rw [← ofReal_integral_eq_lintegral_ofReal hi hnn]
    exact ENNReal.ofReal_ne_top
  calc
    μ Y ≤ μ (planeMap A w '' X) := measure_mono hsub
    _ ≤ ∫⁻ p in X, ENNReal.ofReal (D p) ∂μ :=
      addHaar_image_le_lintegral_abs_det_fderiv μ hX fun p _ =>
        (((planeMap_smooth A hw).differentiable one_ne_zero) p).hasFDerivAt.hasFDerivWithinAt
    _ ≤ ∫⁻ p in X, ENNReal.ofReal (F p) ∂μ := lintegral_mono_ae
      ((ae_restrict_mem hX).mono fun p hp => ENNReal.ofReal_le_ofReal hp.2)
    _ ≤ _ := lintegral_mono_set inter_subset_left
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
set_option maxHeartbeats 2700000
noncomputable section
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {ι : Type*} [Fintype ι] [FiniteDimensional ℝ E]
abbrev Bil (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ

/-- A compact set of spanning systems containing all orthonormal frames
over a compact space-time set. No smooth choice of eigenvectors is used. -/
lemma frameFamily (g : E → Bil E) {K : Set (E × ℝ)} (hK : IsCompact K)
    (hg : ∀ p ∈ K, ContinuousAt g p.1)
    (hframe : ∀ p ∈ K, ∃ e : ι → E, SpatialFrame g p.1 e) :
    ∃ T : Set ((E × ℝ) × (ι → E)), IsCompact T ∧
      (∀ p ∈ K, ∀ e, SpatialFrame g p.1 e → (p,e) ∈ T) ∧
      ∀ z ∈ T, z.1 ∈ K ∧ ∀ v : E, (∑ i, g z.1.1 v (z.2 i) • z.2 i) = v := by
  have hpos (p : E × ℝ) (hp : p ∈ K) (v : E) (hv : v ≠ 0) : 0 < g p.1 v v := by
    obtain ⟨e,he⟩ := hframe p hp
    have hex : ∃ i, g p.1 v (e i) ≠ 0 := by
      by_contra! h
      exact hv ((he.expand v).symm.trans (by simp [h]))
    obtain ⟨i,hi⟩ := hex
    have h := congrArg (g p.1 v) (he.expand v)
    simp only [map_sum,map_smul,smul_eq_mul] at h
    rw [← h]
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
      ⟨i,Finset.mem_univ i,mul_self_pos.mpr hi⟩
  let S := Metric.sphere (0:E) 1
  let f := fun z : (E × ℝ) × E => (g z.1.1 z.2 z.2)⁻¹
  have hf : ContinuousOn f (K ×ˢ S) := by
    intro z hz
    have h₁ : ContinuousAt (fun y : (E × ℝ) × E => g y.1.1) z :=
      ((hg _ hz.1).comp continuousAt_fst).comp continuousAt_fst
    have hn : z.2 ≠ 0 := by
      have h : z.2 ∈ S := hz.2
      intro h0
      simp [h0,S] at h
    exact (((h₁.clm_apply (𝕜 := ℝ) continuousAt_snd).clm_apply (𝕜 := ℝ)
      continuousAt_snd).inv₀ (hpos _ hz.1 _ hn).ne').continuousWithinAt
  obtain ⟨C,hC⟩ := (hK.prod (isCompact_sphere (0:E) 1)).bddAbove_image hf
  let R := |C| + 1
  have hR (p : E × ℝ) (hp : p ∈ K) (v : E) (hv : g p.1 v v = 1) : ‖v‖ ≤ R := by
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr (fun he => by simp [he] at hv)
    have hh : ‖v‖⁻¹ • v ∈ S := by
      rw [show S = _ from rfl,Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
    have h : f (p,‖v‖⁻¹ • v) ≤ C := hC ⟨_,⟨hp,hh⟩,rfl⟩
    simp only [f,map_smul,smul_apply,smul_eq_mul,hv,mul_one,mul_inv_rev,inv_inv] at h
    dsimp [R]
    nlinarith [le_abs_self C,sq_nonneg (‖v‖ - 1)]
  let U := K ×ˢ closedBall (0 : ι → E) R
  have hU : IsCompact U := hK.prod (isCompact_closedBall _ _)
  let P := fun (v : E) (z : (E × ℝ) × (ι → E)) => ∑ i, g z.1.1 v (z.2 i) • z.2 i
  have hc (v : E) : ContinuousOn (P v) U := by
    have hg' : ContinuousOn (fun z : (E × ℝ) × (ι → E) => g z.1.1) U :=
      fun z hz => (((hg _ hz.1).comp continuousAt_fst).comp continuousAt_fst).continuousWithinAt
    have hi (i : ι) : ContinuousOn (fun z : (E × ℝ) × (ι → E) => z.2 i) U :=
      ((continuous_apply i).comp continuous_snd).continuousOn
    exact continuousOn_finsetSum _ fun i _ =>
      (((hg'.clm_apply (𝕜 := ℝ) continuousOn_const).clm_apply (𝕜 := ℝ) (hi i)).smul (hi i))
  let T := ⋂ v : E, U ∩ P v ⁻¹' {v}
  have hT : IsClosed T := isClosed_iInter fun v =>
    (hc v).preimage_isClosed_of_isClosed hU.isClosed isClosed_singleton
  refine ⟨T,hU.of_isClosed_subset hT (fun z hz => (mem_iInter.mp hz 0).1),?_,?_⟩
  · intro p hp e he
    have heR : e ∈ closedBall (0 : ι → E) R := by
      rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (show 0 ≤ R by unfold R; positivity)]
      exact fun i => hR p hp (e i) (he.unit i)
    exact mem_iInter.mpr fun v => ⟨⟨hp,heR⟩,he.expand v⟩
  · exact fun z hz => ⟨(mem_iInter.mp hz 0).1.1,fun v => (mem_iInter.mp hz v).2⟩

def cone (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Set (Bil E × ℝ) :=
  {u | 0 ≤ u.2 ∧ (∀ v, u.1 v v ≤ 0) ∧ ∀ v w, u.1 v w = u.1 w v}

omit [FiniteDimensional ℝ E] in
lemma cone_closed : IsClosed (cone E) := by
  have hc (v w : E) : Continuous (fun u : Bil E × ℝ => u.1 v w) :=
    (continuous_fst.clm_apply (𝕜 := ℝ) continuous_const).clm_apply (𝕜 := ℝ) continuous_const
  unfold cone
  simp only [ofPred_and,ofPred_forall]
  exact (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_iInter fun v => isClosed_le (hc v v) continuous_const).inter
      (isClosed_iInter fun v => isClosed_iInter fun w => isClosed_eq (hc v w) (hc w v)))

def mass (e : ι → E) (u : Bil E × ℝ) : ℝ := u.2 - ∑ i, u.1 (e i) (e i)

omit [FiniteDimensional ℝ E] in
lemma mass_positive (e : ι → E) (g : Bil E) (he : ∀ v, ∑ i, g v (e i) • e i = v)
    (u : Bil E × ℝ) (hu : u ∈ cone E) (hne : u ≠ 0) : 0 < mass e u := by
  have h := hu.2.1
  have hs := hu.2.2
  have hn : (∑ i, u.1 (e i) (e i)) ≤ 0 := Finset.sum_nonpos fun i _ => h (e i)
  by_contra! h0
  have hl := sub_nonpos.mp h0
  have ht : u.2 = 0 := le_antisymm (hl.trans hn) hu.1
  have hd (i : ι) : u.1 (e i) (e i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => h (e j))).mp
      (le_antisymm hn (hu.1.trans hl)) i (Finset.mem_univ _)
  have hz (i j : ι) : u.1 (e i) (e j) = 0 := by
    have h₁ := h (e i + e j)
    have h₂ := h (e i - e j)
    simp only [map_add,map_sub,add_apply,sub_apply,hd,hs (e j) (e i)] at h₁ h₂
    linarith
  apply hne
  refine Prod.ext (ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_) ht
  change u.1 v w = 0
  have h₁ (i : ι) : u.1 (e i) w = 0 := by
    rw [← he w]
    simp only [map_sum,map_smul,hz,smul_zero,Finset.sum_const_zero]
  rw [← he v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,h₁,smul_zero,
    Finset.sum_const_zero]

omit [FiniteDimensional ℝ E] in
lemma cone_smul {u : Bil E × ℝ} (hu : u ∈ cone E) {a : ℝ} (ha : 0 ≤ a) :
    a • u ∈ cone E := by
  change 0 ≤ a * u.2 ∧ (∀ v, a * u.1 v v ≤ 0) ∧ ∀ v w, a * u.1 v w = a * u.1 w v
  exact ⟨mul_nonneg ha hu.1,fun v => mul_nonpos_of_nonneg_of_nonpos ha (hu.2.1 v),
    fun v w => congrArg _ (hu.2.2 v w)⟩

omit [FiniteDimensional ℝ E] in
lemma mass_smul (e : ι → E) (u : Bil E × ℝ) (a : ℝ) : mass e (a • u) = a * mass e u := by
  simp only [mass,Prod.smul_snd,Prod.smul_fst,smul_apply,smul_eq_mul,Finset.mul_sum,mul_sub]


lemma homogeneous_bound {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace X] {T : Set X} (hT : IsCompact T)
    {S : Set V} (hS : IsClosed S) (hs : ∀ u ∈ S, ∀ a : ℝ, 0 ≤ a → a • u ∈ S)
    (M : X × V → ℝ) (hm : Continuous M)
    (hp : ∀ z ∈ T, ∀ u ∈ S, u ≠ 0 → 0 < M (z,u))
    (hl : ∀ z u (a : ℝ), M (z,a • u) = a * M (z,u))
    (J : V → ℝ) (hj : Continuous J) {C : ℝ} (hc : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ z ∈ T, ∀ u ∈ S, M (z,u) ≤ C → J u ≤ D := by
  let U := sphere (0 : V) 1 ∩ S
  have hU : IsCompact U := (isCompact_sphere _ _).inter_right hS
  have hn {u : V} (hu : u ∈ U) : u ≠ 0 := by
    have h := hu.1
    intro h0
    simp [h0] at h
  have hi : ContinuousOn (fun x => (M x)⁻¹) (T ×ˢ U) :=
    hm.continuousOn.inv₀ fun x hx => (hp _ hx.1 _ hx.2.2 (hn hx.2)).ne'
  obtain ⟨B,hB⟩ := (hT.prod hU).bddAbove_image hi
  let R := |B| * C
  have hr (z : X) (hz : z ∈ T) (u : V) (hu : u ∈ S)
      (hle : M (z,u) ≤ C) : u ∈ closedBall 0 R := by
    rw [mem_closedBall,dist_zero_right]
    by_cases hu0 : u = 0
    · simpa only [hu0,norm_zero] using mul_nonneg (abs_nonneg B) hc
    have hpos := norm_pos_iff.mpr hu0
    have hsu : ‖u‖⁻¹ • u ∈ U :=
      ⟨by rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos
            (inv_pos.mpr hpos),inv_mul_cancel₀ hpos.ne'],
        hs u hu _ (inv_pos.mpr hpos).le⟩
    have hb : (M (z,‖u‖⁻¹ • u))⁻¹ ≤ |B| :=
      (hB ⟨(z,_),⟨hz,hsu⟩,rfl⟩).trans (le_abs_self _)
    rw [hl,mul_inv_rev,inv_inv,inv_mul_eq_div] at hb
    exact ((div_le_iff₀ (hp _ hz _ hu hu0)).mp hb).trans
      (mul_le_mul_of_nonneg_left hle (abs_nonneg B))
  obtain ⟨D,hD⟩ := (isCompact_closedBall 0 R).bddAbove_image hj.continuousOn
  exact ⟨max D 1,lt_of_lt_of_le one_pos (le_max_right _ _),fun z hz u hu hle =>
    (hD ⟨u,hr z hz u hu hle,rfl⟩).trans (le_max_left _ _)⟩


lemma homogeneous_aux {V X : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    [FiniteDimensional ℝ V] [TopologicalSpace X] {T : Set X} (hT : IsCompact T)
    {S : Set V} (hS : IsClosed S) (hs : ∀ u ∈ S, ∀ a : ℝ, 0 ≤ a → a • u ∈ S)
    (M : X → V → ℝ) (hm : Continuous (fun p : X × V => M p.1 p.2))
    (hp : ∀ z ∈ T, ∀ u ∈ S, u ≠ 0 → 0 < M z u)
    (hl : ∀ z u (a : ℝ), M z (a • u) = a * M z u)
    (J : V → ℝ) (hj : Continuous J) {C : ℝ} (hc : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ z ∈ T, ∀ u ∈ S, M z u ≤ C → J u ≤ D := by
  let P : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let L := fun x : X × (Fin (Module.finrank ℝ V) → ℝ) => M x.1 (P.symm x.2)
  have ha : ∀ v ∈ P.symm ⁻¹' S, ∀ a : ℝ, 0 ≤ a → a • v ∈ P.symm ⁻¹' S := by
    intro v hv a h
    rw [mem_preimage,map_smul]
    exact hs _ hv _ h
  have hq := homogeneous_bound hT (hS.preimage P.symm.continuous) ha L
    (hm.comp (continuous_fst.prodMk (P.symm.continuous.comp continuous_snd)))
    (fun z hz u hu hn => hp z hz _ hu (by simpa using hn))
    (fun z u a => by unfold L; simp only [map_smul,hl]) (J ∘ P.symm)
    (hj.comp P.symm.continuous) hc
  obtain ⟨D,hD,hd⟩ := hq
  refine ⟨D,hD,fun z hz u hu hm => ?_⟩
  simpa [L] using hd z hz (P u) (by simpa using hu) (by simpa [L] using hm)

set_option maxHeartbeats 2700000
set_option maxSynthPendingDepth 6
lemma bound_jacobian (A : E ≃L[ℝ] E →L[ℝ] ℝ)
    (g : E → Bil E) {T : Set ((E × ℝ) × (ι → E))} (hT : IsCompact T)
    (hspan : ∀ z ∈ T, ∀ v : E, (∑ i, g z.1.1 v (z.2 i) • z.2 i) = v)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ z ∈ T, ∀ u ∈ cone E, mass z.2 u ≤ C →
      |(A.symm.toContinuousLinearMap.comp u.1).det * u.2| ≤ D := by
  let M := fun x : (E × ℝ) × (ι → E) => mass x.2
  have hm : Continuous (fun p : ((E × ℝ) × (ι → E)) × Bil E × ℝ => M p.1 p.2) := by
    apply (continuous_snd.comp continuous_snd).sub
    apply continuous_finsetSum
    intro i _
    have hc : Continuous (fun x : ((E × ℝ) × (ι → E)) × Bil E × ℝ => x.1.2 i) :=
      (continuous_apply i).comp (continuous_snd.comp continuous_fst)
    exact ((continuous_fst.comp continuous_snd).clm_apply (𝕜 := ℝ) hc).clm_apply (𝕜 := ℝ) hc
  let J := fun u : Bil E × ℝ => |(A.symm.toContinuousLinearMap.comp u.1).det * u.2|
  have hj : Continuous J :=
    ((ContinuousLinearMap.continuous_det.comp
      (continuous_const.clm_comp (𝕜 := ℝ) continuous_fst)).mul continuous_snd).abs
  let _ : Module ℝ (Bil E) := inferInstance
  let _ : Module ℝ (Bil E × ℝ) := inferInstance
  refine homogeneous_aux (V := Bil E × ℝ) hT cone_closed ?_ M hm ?_ ?_ J hj hC
  · intro u hu a ha
    exact cone_smul hu ha
  · intro z hz u hu hn
    exact mass_positive z.2 _ (hspan z hz) u hu hn
  · intro z u a
    simp only [M,mass,Prod.smul_snd,Prod.smul_fst,smul_apply,smul_eq_mul,Finset.mul_sum,mul_sub]
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
set_option maxHeartbeats 2700000
noncomputable section
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {ι : Type*} [Fintype ι]

def dir (b : E × ℝ → ℝ) (v : E × ℝ) (p : E × ℝ) : ℝ := fderiv ℝ b p v

lemma dir_diff {b : E × ℝ → ℝ} {p : E × ℝ} (hb : ContDiffAt ℝ 2 b p) (v : E × ℝ) :
    DifferentiableAt ℝ (dir b v) p :=
  (((hb.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const v p)).differentiableAt

lemma dir_twice {b : E × ℝ → ℝ} {p : E × ℝ} (hb : ContDiffAt ℝ 2 b p) (v : E) :
    dir (dir b (v,0)) (v,0) p = spaceHess b p v v := by
  rw [spaceHess_eq hb]
  have h := ((hb.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const ((v,0) : E × ℝ) p)
  unfold dir
  rw [h.fderiv]
  simp

lemma dir_mul {u v : E × ℝ → ℝ} {p : E × ℝ}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) (x : E × ℝ) :
    dir (fun q => u q * v q) x p = dir u x p * v p + u p * dir v x p := by
  unfold dir
  change fderiv ℝ (u * v) p x = _
  rw [(hu.hasFDerivAt.mul hv.hasFDerivAt).fderiv]
  simp
  ring

lemma dir_pow {u : E × ℝ → ℝ} {p : E × ℝ}
    (hu : DifferentiableAt ℝ u p) (n : ℕ) (x : E × ℝ) :
    dir (fun q => u q ^ (n+1)) x p =
      ((n:ℝ) + 1) * u p ^ n * dir u x p := by
  unfold dir
  rw [(hu.hasFDerivAt.pow (n+1)).fderiv]
  simp

lemma dir_add {u v : E × ℝ → ℝ} {p : E × ℝ}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) (x : E × ℝ) :
    dir (fun q => u q + v q) x p = dir u x p + dir v x p := by
  unfold dir
  change fderiv ℝ (u + v) p x = _
  rw [(hu.hasFDerivAt.add hv.hasFDerivAt).fderiv]
  rfl

lemma dir_const_mul (c : ℝ) {v : E × ℝ → ℝ} {p : E × ℝ}
    (hv : DifferentiableAt ℝ v p) (x : E × ℝ) :
    dir (fun q => c * v q) x p = c * dir v x p := by
  rw [dir_mul (differentiableAt_const c) hv]
  simp [dir]

def wt (χ : E × ℝ → ℝ) (n : ℕ) (b : E × ℝ → ℝ) (p : E × ℝ) := χ p ^ n * b p

lemma dir_wt (χ : E × ℝ → ℝ) (n : ℕ) (b : E × ℝ → ℝ) (p : E × ℝ)
    (hc : DifferentiableAt ℝ χ p) (hb : DifferentiableAt ℝ b p) (v : E × ℝ) :
    χ p * dir (wt χ n b) v p = χ p ^ (n+1) * dir b v p +
      n * (wt χ n b p * dir χ v p) := by
  cases n with
  | zero => unfold wt; simp
  | succ m =>
    unfold wt
    rw [dir_mul (u := fun q => χ q ^ (m+1)) (hc.pow _) hb,dir_pow hc]
    simp only [Nat.cast_succ,pow_succ]
    ring

lemma dir2_wt (χ : E × ℝ → ℝ) (n : ℕ) (b : E × ℝ → ℝ) (p : E × ℝ)
    (hc : ContDiffAt ℝ 2 χ p) (hb : ContDiffAt ℝ 2 b p) (v : E × ℝ) :
    let w := wt χ n b
    χ p ^ 2 * dir (dir w v) v p = χ p ^ 2 * χ p ^ n * dir (dir b v) v p +
      (n:ℝ) * (χ p * w p * dir (dir χ v) v p + 2 * χ p * dir χ v p * dir w v p -
        ((n:ℝ) + 1) * w p * dir χ v p ^ 2) := by
  intro w
  have hw : ContDiffAt ℝ 2 w p := (hc.pow n).mul hb
  have hcd := hc.differentiableAt (by simp)
  have hbd := hb.differentiableAt (by simp)
  have hwd := hw.differentiableAt (by simp)
  have he : (fun q => χ q * dir w v q) =ᶠ[𝓝 p]
      (fun q => χ q ^ (n+1) * dir b v q + (n:ℝ) * (w q * dir χ v q)) := by
    filter_upwards [hc.eventually (by simp),hb.eventually (by simp)] with q hq hq'
    exact dir_wt χ n b q (hq.differentiableAt (by simp)) (hq'.differentiableAt (by simp)) v
  have hd : dir (fun q => χ q * dir w v q) v p = dir
      (fun q => χ q ^ (n+1) * dir b v q + (n:ℝ) * (w q * dir χ v q)) v p := by
    exact congrArg (fun D : E × ℝ →L[ℝ] ℝ => D v) he.fderiv_eq
  have h₁ : DifferentiableAt ℝ (fun q => χ q ^ (n+1) * dir b v q) p :=
    (hcd.pow _).mul (dir_diff hb v)
  have h₂ : DifferentiableAt ℝ (fun q => w q * dir χ v q) p := hwd.mul (dir_diff hc v)
  have h₃ : DifferentiableAt ℝ (fun q => (n:ℝ) * (w q * dir χ v q)) p :=
    (differentiableAt_const _).mul h₂
  rw [dir_mul hcd (dir_diff hw v),dir_add h₁ h₃,dir_const_mul _ h₂,
    dir_mul hwd (dir_diff hc v),
    dir_mul (u := fun q => χ q ^ (n+1)) (hcd.pow _) (dir_diff hb v),dir_pow hcd] at hd
  have h := dir_wt χ n b p hcd hbd v
  rw [pow_succ] at hd h
  change χ p * dir w v p = _ + (n:ℝ) * (w p * dir χ v p) at h
  linear_combination χ p * hd - ((n:ℝ) + 1) * dir χ v p * h

def correction (χ : E × ℝ → ℝ) (n : ℕ) (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (p : E × ℝ) (a : E →L[ℝ] ℝ) (s : ℝ) (v : E) : ℝ :=
  (n:ℝ) * (χ p * s * dir (dir χ (v,0)) (v,0) p + 2 * χ p * dir χ (v,0) p * a v -
    ((n:ℝ) + 1) * s * dir χ (v,0) p ^ 2) +
    χ p ^ 2 * a (Γ p.1 v v) - (n:ℝ) * χ p * s * dir χ (Γ p.1 v v,0) p

def errorTerm (χ : E × ℝ → ℝ) (n : ℕ) (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (p : E × ℝ) (e : ι → E) (a : E →L[ℝ] ℝ) (s : ℝ) : ℝ :=
  (n:ℝ) * χ p * s * dir χ (0,1) p - ∑ i, correction χ n Γ p a s (e i)

lemma weighted_formula (χ : E × ℝ → ℝ) (n : ℕ) (b : E × ℝ → ℝ) (p : E × ℝ)
    (hc : ContDiffAt ℝ 2 χ p) (hb : ContDiffAt ℝ 2 b p)
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (e : ι → E) :
    let w := wt χ n b
    χ p ^ 2 * (timeDeriv w p - ∑ i, spaceHess w p (e i) (e i)) =
      χ p ^ 2 * χ p ^ n * scalarHeatOperator Γ b p e +
        errorTerm χ n Γ p e (spaceGrad w p) (w p) := by
  intro w
  have hw : ContDiffAt ℝ 2 w p := (hc.pow n).mul hb
  have h (v : E × ℝ) :
      χ p * dir w v p = χ p ^ n * χ p * dir b v p + (n:ℝ) * (w p * dir χ v p) := by
    rw [← pow_succ]
    exact dir_wt χ n b p (hc.differentiableAt (by simp)) (hb.differentiableAt (by simp)) v
  have ht : χ p ^ 2 * timeDeriv w p = χ p ^ 2 * χ p ^ n * dir b (0,1) p +
      (n:ℝ) * χ p * w p * dir χ (0,1) p := by
    change χ p ^ 2 * dir w (0,1) p = _
    linear_combination χ p * h (0,1)
  have hv (v : E) : χ p ^ 2 * spaceHess w p v v =
      χ p ^ 2 * χ p ^ n * (dir (dir b (v,0)) (v,0) p - dir b (Γ p.1 v v,0) p) +
        correction χ n Γ p (spaceGrad w p) (w p) v := by
    rw [← dir_twice hw]
    have hh := dir2_wt χ n b p hc hb (v,0)
    change χ p ^ 2 * dir (dir w (v,0)) (v,0) p = _ * (_ - _) +
      ((n:ℝ) * (χ p * w p * dir (dir χ (v,0)) (v,0) p +
        2 * χ p * dir χ (v,0) p * dir w (v,0) p -
        ((n:ℝ) + 1) * w p * dir χ (v,0) p ^ 2) +
        χ p ^ 2 * dir w (Γ p.1 v v,0) p - (n:ℝ) * χ p * w p * dir χ (Γ p.1 v v,0) p)
    linear_combination hh - χ p * h (Γ p.1 v v,0)
  rw [mul_sub,ht,Finset.mul_sum]
  simp only [hv,Finset.sum_add_distrib,← Finset.mul_sum,errorTerm]
  change _ = χ p ^ 2 * χ p ^ n * (dir b (0,1) p -
    ∑ i, (dir (dir b (e i,0)) (e i,0) p - dir b (Γ p.1 (e i) (e i),0) p)) + _
  ring
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
set_option maxHeartbeats 2700000
noncomputable section
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {ι : Type*} [Fintype ι]

private lemma cont_sum {X : Type*} [TopologicalSpace X] {x : X} {f : ι → X → ℝ}
    (h : ∀ i, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i, f i y) x := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (continuousAt_const : ContinuousAt (fun _ : X => (0:ℝ)) x)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

lemma errorBound [FiniteDimensional ℝ E]
    {χ : E × ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (n : ℕ)
    (A : E ≃L[ℝ] E →L[ℝ] ℝ) (Γ : E → E →L[ℝ] E →L[ℝ] E)
    {T : Set ((E × ℝ) × (ι → E))} (hT : IsCompact T)
    (hc : ∀ z ∈ T, ContinuousAt Γ z.1.1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ T, ∀ a : E →L[ℝ] ℝ, ‖A.symm a‖ ≤ 1 →
      ∀ s ∈ Icc (0:ℝ) 1, errorTerm χ n Γ z.1 z.2 a s ≤ C := by
  let U := T ×ˢ (closedBall (0:E) 1 ×ˢ Icc (0:ℝ) 1)
  have hU : IsCompact U := hT.prod ((isCompact_closedBall _ _).prod isCompact_Icc)
  let err := fun u : ((E × ℝ) × (ι → E)) × E × ℝ =>
    errorTerm χ n Γ u.1.1 u.1.2 (A u.2.1) u.2.2
  have he : ContinuousOn err U := by
    let X := ((E × ℝ) × (ι → E)) × E × ℝ
    intro u hu
    have hx : ContinuousAt (fun y : X => y.1.1) u := continuousAt_fst.comp continuousAt_fst
    have hs : ContinuousAt (fun y : X => y.2.2) u := continuousAt_snd.comp continuousAt_snd
    have ha : ContinuousAt (fun y : X => A y.2.1) u :=
      (A.continuous.comp (continuous_fst.comp continuous_snd)).continuousAt
    have hg : ContinuousAt (fun y : X => Γ y.1.1.1) u :=
      (((hc u.1 hu.1).comp continuousAt_fst).comp continuousAt_fst).comp continuousAt_fst
    have hχ' := hχ.continuous.continuousAt.comp hx
    have hd := (hχ.continuous_fderiv (by simp)).continuousAt.comp hx
    have hd' := ((hχ.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero).continuousAt.comp hx
    have hq (v : E) (p : E × ℝ) :
        dir (dir χ (v,0)) (v,0) p = fderiv ℝ (fderiv ℝ χ) p (v,0) (v,0) :=
      (dir_twice hχ.contDiffAt v).trans (spaceHess_eq hχ.contDiffAt v v)
    have he (i : ι) : ContinuousAt (fun y : X => correction χ n Γ y.1.1
        (A y.2.1) y.2.2 (y.1.2 i)) u := by
      have hv : ContinuousAt (fun y : X => y.1.2 i) u :=
        ((continuous_apply i).comp (continuous_snd.comp continuous_fst)).continuousAt
      have hv' : ContinuousAt (fun y : X => (y.1.2 i,(0:ℝ))) u := hv.prodMk_nhds continuousAt_const
      have hw := (hg.clm_apply (𝕜 := ℝ) hv).clm_apply (𝕜 := ℝ) hv
      have hq' := (hd'.clm_apply (𝕜 := ℝ) hv').clm_apply (𝕜 := ℝ) hv'
      have h1 := hd.clm_apply (𝕜 := ℝ) hv'
      have h2 := hd.clm_apply (𝕜 := ℝ) (hw.prodMk_nhds (continuousAt_const (y := (0:ℝ))))
      simp only [correction,hq]
      exact ((continuousAt_const.mul ((((hχ'.mul hs).mul hq').add
        (((continuousAt_const.mul hχ').mul h1).mul
          (ha.clm_apply (𝕜 := ℝ) hv))).sub
        ((continuousAt_const.mul hs).mul (h1.pow 2)))).add
        ((hχ'.pow 2).mul (ha.clm_apply (𝕜 := ℝ) hw))).sub
        (((continuousAt_const.mul hχ').mul hs).mul h2)
    exact ((((continuousAt_const.mul hχ').mul hs).mul
      (hd.clm_apply (𝕜 := ℝ) continuousAt_const)).sub
        (cont_sum he)).continuousWithinAt
  obtain ⟨C,hC⟩ := hU.bddAbove_image he
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro z hz a ha s hs
  have hm : A.symm a ∈ closedBall (0:E) 1 := by rw [mem_closedBall,dist_zero_right]; exact ha
  apply le_trans _ (le_max_left _ _)
  simpa only [err,A.apply_symm_apply] using
    (show err (z,A.symm a,s) ≤ C from hC ⟨_,⟨hz,hm,hs⟩,rfl⟩)
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
set_option maxHeartbeats 2700000
noncomputable section
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {ι : Type*} [Fintype ι]

lemma scalarHeat_const_mul (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (b : E × ℝ → ℝ) (p : E × ℝ) (e : ι → E) (c : ℝ)
    (hb : ContDiffAt ℝ 2 b p) :
    scalarHeatOperator Γ (fun q => c * b q) p e = c * scalarHeatOperator Γ b p e := by
  have hf (v : E × ℝ) :
      fderiv ℝ (fun q => c * b q) p v = c * fderiv ℝ b p v :=
    dir_const_mul c (hb.differentiableAt (by simp)) v
  have h2 (v : E × ℝ) :
      fderiv ℝ (fun q => fderiv ℝ (fun x => c * b x) q v) p v =
        c * fderiv ℝ (fun q => fderiv ℝ b q v) p v := by
    have he : (fun q => fderiv ℝ (fun x => c * b x) q v) =ᶠ[𝓝 p]
        (fun q => c * dir b v q) := by
      filter_upwards [hb.eventually (by simp)] with q hq
      exact dir_const_mul c (hq.differentiableAt (by simp)) v
    rw [he.fderiv_eq]
    exact dir_const_mul c (dir_diff hb v) v
  simp only [scalarHeatOperator,h2,hf,← mul_sub,← Finset.mul_sum]

def order (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  2 * (Module.finrank ℝ E + 1)

lemma scaleDet (A : E ≃L[ℝ] E →L[ℝ] ℝ) (H : E →L[ℝ] E →L[ℝ] ℝ)
    (t c b D : ℝ) (hb : 0 ≤ b) (hp : 1/4 < c ^ order E * b)
    (hd : |(A.symm.toContinuousLinearMap.comp ((c^2) • H)).det * (c^2*t)| ≤ D) :
    |(A.symm.toContinuousLinearMap.comp H).det * t| ≤ (4 * D) * b := by
  let J := (A.symm.toContinuousLinearMap.comp H).det * t
  have he (L : E →L[ℝ] E) : (c ^ 2 • L).det = (c ^ 2) ^ Module.finrank ℝ E * L.det :=
    LinearMap.det_smul (c^2) L.toLinearMap
  have hn : 0 ≤ c ^ order E := by
    rw [order,pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  have hh : c ^ order E * |J| ≤ D := by
    rw [ContinuousLinearMap.comp_smul,he] at hd
    rw [← abs_of_nonneg hn,← abs_mul]
    unfold order J
    rw [pow_mul,pow_succ]
    convert hd using 2
    ring
  have h := mul_le_mul_of_nonneg_left hp.le (abs_nonneg J)
  change |J| ≤ _
  nlinarith only [h,mul_le_mul_of_nonneg_right hh hb]

lemma scaled_weight (χ b : E × ℝ → ℝ) (K : Set (E × ℝ))
    (hc : ContDiff ℝ 2 χ) (hs : tsupport χ ⊆ K) (hb : ∀ p ∈ K, ContDiffAt ℝ 2 b p) :
    ContDiff ℝ 2 (wt χ (order E) b) ∧ ∀ p, 0 < wt χ (order E) b p → p ∈ K := by
  have hw : ∀ p, p ∉ tsupport χ → wt χ (order E) b p = 0 := by
    intro p hp
    have he : χ p = 0 := by
      by_contra hn
      exact hp (subset_closure (show p ∈ Function.support χ from hn))
    simp [wt,he,order]
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ tsupport χ
    · exact (hc.contDiffAt.pow _).mul (hb _ (hs hp))
    apply (show ContDiffAt ℝ 2 (fun _ : E × ℝ => (0:ℝ)) p from contDiffAt_const).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hp] with q hq
    exact hw q hq
  · intro p hp
    apply hs
    by_contra hn
    exact hp.ne' (hw p hn)

/-- Normalize by the largest weighted value before applying the area bound.
The determinant control is uniform for all subsolutions. -/
lemma normalized_estimate [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure (E × ℝ)) [μ.IsAddHaarMeasure] (A : E ≃L[ℝ] E →L[ℝ] ℝ)
    {K : Set (E × ℝ)} (hK : IsCompact K)
    (χ : E × ℝ → ℝ) (hc : ContDiff ℝ 2 χ) (hs : tsupport χ ⊆ K)
    (P : (E × ℝ → ℝ) → Prop)
    (hp : ∀ b, P b → ∀ c : ℝ, 0 < c → P (fun q => c * b q))
    {D : ℝ} (hD : 0 < D)
    (hdet : ∀ b : E × ℝ → ℝ, P b → (∀ p ∈ K, ContDiffAt ℝ 2 b p) →
      (∀ p ∈ K, 0 ≤ b p) →
      let w := wt χ (order E) b
      (∀ p ∈ K, w p ≤ 1) → ∀ p ∈ K, ContactPoint A w p →
        |(A.symm.toContinuousLinearMap.comp (spaceHess w p)).det * timeDeriv w p| ≤ D * b p) :
    ∃ L : ℝ, 0 < L ∧ ∀ b : E × ℝ → ℝ, P b → (∀ p ∈ K, ContDiffAt ℝ 2 b p) →
      (∀ p ∈ K, 0 ≤ b p) → ∀ p ∈ K, χ p = 1 → b p ≤ L * ∫ q in K, b q ∂μ := by
  obtain ⟨c,hc',he⟩ := contactEstimate μ A hK
  refine ⟨D/c,div_pos hD hc',?_⟩
  intro b hb hd hn p hpK h1
  have h0 : 0 ≤ ∫ q in K, b q ∂μ := setIntegral_nonneg hK.measurableSet hn
  by_cases hpos : 0 < b p
  · have hw := (scaled_weight χ b K hc hs hd).1
    obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn ⟨p,hpK⟩ hw.continuous.continuousOn
    let M := wt χ (order E) b x
    have hl : b p ≤ M := by
      simpa only [wt,h1,one_pow,one_mul] using (show wt χ (order E) b p ≤ M from hmax hpK)
    have hm := hpos.trans_le hl
    let f := fun q => M⁻¹ * b q
    let w := wt χ (order E) f
    have hf : P f := hp b hb _ (inv_pos.mpr hm)
    have hfd (q : E × ℝ) (hq : q ∈ K) : ContDiffAt ℝ 2 f q :=
      contDiffAt_const.mul (hd q hq)
    have hfn (q : E × ℝ) (hq : q ∈ K) : 0 ≤ f q := mul_nonneg (inv_pos.mpr hm).le (hn q hq)
    have hs' := scaled_weight χ f K hc hs hfd
    have eq (q : E × ℝ) : w q = M⁻¹ * wt χ (order E) b q := by unfold w wt f; ring
    have hw1 (q : E × ℝ) (hq : q ∈ K) : w q ≤ 1 := by
      rw [eq,inv_mul_le_iff₀ hm,mul_one]
      exact hmax hq
    have hx1 : w x = 1 := (eq x).trans (inv_mul_cancel₀ hm.ne')
    have h := he w (fun q => D * f q) hs'.1 hs'.2 ⟨x,hx,hx1⟩
      (fun q hq => (continuousAt_const.mul (hfd q hq).continuousAt).continuousWithinAt)
      (fun q hq => mul_nonneg hD.le (hfn q hq))
      (hdet f hf hfd hfn hw1)
    unfold f at h
    rw [integral_const_mul,integral_const_mul] at h
    exact hl.trans (by field_simp at h ⊢; nlinarith)
  · exact le_trans (le_of_not_gt hpos) (mul_nonneg (div_pos hD hc').le h0)
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
set_option maxHeartbeats 2700000
set_option maxSynthPendingDepth 6
noncomputable section
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {ι : Type*} [Fintype ι]

/-- Uniform local mean value bound for nonnegative scalar subsolutions.
The coefficients are the actual Christoffel symbols in arbitrary coordinates.
The measure is any Haar measure in those coordinates. -/
theorem compactMeanValue [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure (E × ℝ)) [μ.IsAddHaarMeasure]
    (g : E → Bil E) (Γ : E → E →L[ℝ] E →L[ℝ] E)
    {K : Set (E × ℝ)} (hK : IsCompact K) (hne : K.Nonempty)
    (hg : ∀ p ∈ K, ContinuousAt g p.1)
    (hsym : ∀ p ∈ K, ∀ v u, g p.1 v u = g p.1 u v)
    (hΓ : ∀ p ∈ K, ContinuousAt Γ p.1)
    (hframe : ∀ p ∈ K, ∃ e : ι → E, SpatialFrame g p.1 e)
    {χ : E × ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hs : tsupport χ ⊆ K) :
    ∃ L : ℝ, 0 < L ∧ ∀ b : E × ℝ → ℝ,
      (∀ p ∈ K, ∃ e : ι → E, SpatialFrame g p.1 e ∧ scalarHeatOperator Γ b p e ≤ 0) →
      (∀ p ∈ K, ContDiffAt ℝ 2 b p) → (∀ p ∈ K, 0 ≤ b p) →
      ∀ p ∈ K, χ p = 1 → b p ≤ L * ∫ q in K, b q ∂μ := by
  let _ : Module ℝ (Bil E) := inferInstance
  let _ : Module ℝ (Bil E × ℝ) := inferInstance
  obtain ⟨x,hx⟩ := hne
  obtain ⟨f,hf⟩ := hframe x hx
  obtain ⟨A,_⟩ := hf.metricInvertible (hsym x hx)
  obtain ⟨T,hT,hinc,hspan⟩ := frameFamily g hK hg hframe
  obtain ⟨C,hC,herr⟩ := errorBound hχ (order E) A Γ hT (fun z hz =>
    hΓ _ (hspan z hz).1)
  obtain ⟨D,hD,hd⟩ := bound_jacobian A g hT (fun z hz => (hspan z hz).2) hC
  let P := fun b : E × ℝ → ℝ => (∀ p ∈ K, ContDiffAt ℝ 2 b p) ∧
      ∀ p ∈ K, ∃ e : ι → E, SpatialFrame g p.1 e ∧ scalarHeatOperator Γ b p e ≤ 0
  have hp : ∀ b, P b → ∀ c : ℝ, 0 < c → P (fun q => c * b q) := by
    intro b hb c hc
    refine ⟨fun p h => contDiffAt_const.mul (hb.1 p h),?_⟩
    intro p h
    obtain ⟨e,he,hb'⟩ := hb.2 p h
    refine ⟨e,he,?_⟩
    rw [scalarHeat_const_mul Γ b p e c (hb.1 p h)]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le hb'
  have hdet : ∀ b : E × ℝ → ℝ, P b → (∀ p ∈ K, ContDiffAt ℝ 2 b p) →
      (∀ p ∈ K, 0 ≤ b p) →
      let w := wt χ (order E) b
      (∀ p ∈ K, w p ≤ 1) → ∀ p ∈ K, ContactPoint A w p →
        |(A.symm.toContinuousLinearMap.comp (spaceHess w p)).det * timeDeriv w p| ≤
          (4 * D) * b p := by
    intro b hb hbc hb0 w h1 p hpk hct
    obtain ⟨e,he,hb'⟩ := hb.2 p hpk
    have hpe := hinc p hpk e he
    have hw : ContDiffAt ℝ 2 w p := (hχ.contDiffAt.pow _).mul (hbc p hpk)
    let u := (spaceHess w p,timeDeriv w p)
    have hu : u ∈ cone E := by
      refine ⟨hct.2.2.1,hct.2.2.2,?_⟩
      intro v r
      change spaceHess w p v r = spaceHess w p r v
      rw [spaceHess_eq hw,spaceHess_eq hw]
      exact hw.isSymmSndFDerivAt (by simp) _ _
    have hm : mass e (χ p ^ 2 • u) ≤ C := by
      rw [mass_smul]
      change χ p ^ 2 * (timeDeriv w p - ∑ i, spaceHess w p (e i) (e i)) ≤ C
      rw [weighted_formula χ (order E) b p hχ.contDiffAt (hbc p hpk) Γ e]
      have h0 : 0 ≤ χ p ^ order E := by rw [order,pow_mul]; positivity
      exact add_le_of_nonpos_of_le (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (sq_nonneg _) h0) hb')
        (herr _ hpe _ hct.2.1 (w p) ⟨(lt_trans (by norm_num) hct.1).le,h1 p hpk⟩)
    have hh := hd (p,e) hpe ((χ p ^ 2) • u) (cone_smul hu (sq_nonneg (χ p))) hm
    simp only [Prod.smul_fst,Prod.smul_snd,u,smul_eq_mul] at hh
    exact scaleDet A (spaceHess w p) (timeDeriv w p) (χ p) (b p) D (hb0 p hpk) hct.1 hh
  obtain ⟨L,hL,h⟩ := normalized_estimate μ A hK χ hχ hs P hp
    (show 0 < 4 * D by positivity) hdet
  exact ⟨L,hL,fun b hb hc h0 => h b ⟨hc,hb⟩ hc h0⟩
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
