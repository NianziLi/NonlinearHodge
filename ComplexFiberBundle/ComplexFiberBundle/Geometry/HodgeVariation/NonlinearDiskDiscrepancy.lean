import ComplexFiberBundle.Geometry.HodgeVariation.AnalyticDiskTrialData
import ComplexFiberBundle.Geometry.HodgeVariation.FiniteParameterOverlapIFT
import ComplexFiberBundle.Geometry.HodgeVariation.HolomorphicOverlapRows

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
set_option maxHeartbeats 2400000

variable {ι B : Type} [Fintype ι]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
namespace TrimmedAtlas
variable (T : TrimmedAtlas ι)
variable {W : ι → ι → A × ℂ → ℂ} {R : ι → ι → B × ℂ → ℂ}

abbrev Vars (A : Type*) (ι B : Type) := A × ((ι → DiskAlgebra) × B)

def route (W : ι → ι → A × ℂ → ℂ) (i j : ι) (q : Vars A ι B × ℂ) :=
  corrected q.1.2 j (W i j (q.1.1,q.2))

def lower (W : ι → ι → A × ℂ → ℂ) (R : ι → ι → B × ℂ → ℂ) (i j : ι)
    (q : Vars A ι B × ℂ) := R i j (q.1.2.2,route W i j q) - q.2

def lowRows (W : ι → ι → A × ℂ → ℂ) (R : ι → ι → B × ℂ → ℂ)
    (q : Vars A ι B) : T.Cochains := fun ij =>
  ContinuousMap.mkD (fun z => lower W R ij.1 ij.2 (q,z.val)) 0

variable [FiniteDimensional ℂ B]

open Classical in
def defect (W : ι → ι → A × ℂ → ℂ) (R : ι → ι → B × ℂ → ℂ)
    (q : Vars A ι B) : ↥T.analyticRows :=
  T.leftAnalytic q.2 - if h : T.lowRows W R q ∈ T.analyticRows
    then ⟨T.lowRows W R q,h⟩ else 0

variable {T} (hw : T.Trial W) (hr : T.Model R)

omit [Fintype ι] [NormedSpace ℂ B] [FiniteDimensional ℂ B] in
theorem center_corr (i : ι) (z : ℂ) : corrected (0 : Unknown ι B) i z = z := by
  change z + eval z 0 = z
  simp

omit [FiniteDimensional ℂ B] in
theorem corrected_c1 (i : ι) {z : ℂ} (hz : ‖z‖ < 1) (u : Unknown ι B) :
    ContDiffAt ℂ 1 (fun q : Unknown ι B × ℂ => corrected q.1 i q.2) (u,z) := by
  have he : AnalyticAt ℂ eval z :=
    DifferentiableOn.analyticAt (s := ball (0:ℂ) 1)
      (fun _ h => (eval_hol (mem_ball_zero_iff.mp h)).differentiableWithinAt)
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))
  have hu : ContDiffAt ℂ 1 (fun q : Unknown ι B × ℂ => q.1.1 i) (u,z) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => DiskAlgebra) i).contDiff.contDiffAt.comp _
      (contDiffAt_fst.comp _ contDiffAt_fst)
  have hv : ContDiffAt ℂ 1 (fun q : Unknown ι B × ℂ => eval q.2) (u,z) :=
    he.contDiffAt.comp (f := Prod.snd) (u,z) contDiffAt_snd
  exact contDiffAt_snd.add (hv.clm_apply hu)

include hw in
omit [NormedSpace ℂ B] [FiniteDimensional ℂ B] in
theorem route_center (i j : ι) {z : ℂ} (hz : z ∈ T.K i j) :
    route (B := B) W i j (0,z) = T.w i j z :=
  (center_corr (B := B) j _).trans (hw.change i j z hz).2

include hw in
theorem route_c1 (i j : ι) {z : ℂ} (hz : z ∈ T.K i j) :
    ContDiffAt ℂ 1 (route (B := B) W i j) (0,z) := by
  have hd : ContDiffAt ℂ 1 (fun q : Vars A ι B × ℂ => W i j (q.1.1,q.2)) (0,z) :=
    (hw.change i j z hz).1.contDiffAt.comp (f := fun q : Vars A ι B × ℂ => (q.1.1,q.2)) (0,z)
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have hc : ‖W i j (0,z)‖ < 1 := by rw [(hw.change i j z hz).2]; exact T.inner i j z hz
  exact (corrected_c1 j hc (0 : Unknown ι B)).comp (f := fun q : Vars A ι B × ℂ => (q.1.2,W i j (q.1.1,q.2))) (0,z)
    ((contDiffAt_snd.comp _ contDiffAt_fst).prodMk hd)

include hw hr
theorem lower_c1 (i j : ι) {z : ℂ} (hz : z ∈ T.K i j) :
    ContDiffAt ℂ 1 (lower W R i j) (0,z) := by
  have h : AnalyticAt ℂ (R i j) (0,route (B := B) W i j (0,z)) := by
    rw [route_center hw i j hz]
    exact (hr.change i j z hz).1
  have hb : ContDiffAt ℂ 1 (fun q : Vars A ι B × ℂ => q.1.2.2) (0,z) :=
    contDiffAt_snd.comp _ (contDiffAt_snd.comp _ contDiffAt_fst)
  have hx : ContDiffAt ℂ 1 (fun q : Vars A ι B × ℂ => R i j (q.1.2.2,route W i j q)) (0,z) :=
    h.contDiffAt.comp (f := fun q : Vars A ι B × ℂ => (q.1.2.2,route W i j q)) (0,z)
      (hb.prodMk (route_c1 hw i j hz))
  exact hx.sub contDiffAt_snd

theorem lowRows_eventually :
    ∀ᶠ q in 𝓝 (0 : Vars A ι B), T.lowRows W R q ∈ T.analyticRows ∧
      ∀ i j z, z ∈ T.K i j → T.get i j z (T.lowRows W R q) = lower W R i j (q,z) := by
  have ha : ∀ᶠ q in 𝓝 (0 : Vars A ι B), ∀ i j z, z ∈ T.K i j →
      ContDiffAt ℂ 1 (lower W R i j) (q,z) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (T.compact i j).eventually_forall_of_forall_eventually
        (fun _ hz => (lower_c1 hw hr i j hz).eventually (by simp))
  filter_upwards [ha] with q hq
  have hd (i j : ι) (z : ℂ) (hz : z ∈ T.K i j) :
      DifferentiableAt ℂ (fun y => lower W R i j (q,y)) z :=
    ((hq i j z hz).differentiableAt one_ne_zero).comp z
      (differentiableAt_const q |>.prodMk differentiableAt_id)
  have he (i j : ι) (z : ℂ) (hz : z ∈ T.K i j) :
      T.get i j z (T.lowRows W R q) = lower W R i j (q,z) := by
    rw [T.get_mem _ _ hz]
    exact ContinuousMap.mkD_apply_of_continuous
      (continuousOn_iff_continuous_domRestrict.mp
        (show ContinuousOn (fun y => lower W R i j (q,y)) (T.K i j) from
          fun y hy => (hd i j y hy).continuousAt.continuousWithinAt))
  refine ⟨fun i j => ?_,he⟩
  have h : DifferentiableOn ℂ (fun y => lower W R i j (q,y)) (interior (T.K i j)) :=
    fun z hz => (hd i j z (interior_subset hz)).differentiableWithinAt
  exact h.congr fun z hz => he i j z (interior_subset hz)

theorem defect_c1 : ContDiffAt ℂ 1 (T.defect W R) 0 := by
  have hl : ContDiffAt ℂ 1 (T.lowRows W R) 0 := by
    apply contDiffAt_pi.mpr
    rintro ⟨i,j⟩
    refine uniform_c1 (G := lower W R i j) ?_ (fun _ => lower_c1 hw hr i j)
    filter_upwards [lowRows_eventually hw hr] with q hq z
    exact (T.get_mem _ _ z.property _).symm.trans (hq.2 i j z z.property)
  apply subspace_c1 T.analyticRows T.analyticRows_closed
  have hh : ContDiffAt ℂ 1 (fun q : Vars A ι B => T.leftRows q.2 - T.lowRows W R q) 0 :=
    ((T.leftRows (B := B)).contDiff.contDiffAt.comp (f := Prod.snd) (0 : Vars A ι B) contDiffAt_snd).sub hl
  apply hh.congr_of_eventuallyEq
  filter_upwards [lowRows_eventually hw hr] with q hq
  simp only [defect,dite_eq_left hq.1]
  rfl

theorem defect_formula :
    ∀ᶠ q in 𝓝 (0 : Vars A ι B), ∀ i j z, z ∈ T.K i j →
      T.sample i j z (T.defect W R q) =
        corrected q.2 i z - R i j (q.2.2,corrected q.2 j (W i j (q.1,z))) := by
  filter_upwards [lowRows_eventually hw hr] with q hq i j z hz
  rw [defect,dite_eq_left hq.1,T.sample_eq]
  change T.get i j z (T.leftRows q.2 - T.lowRows W R q) = _
  rw [map_sub,T.leftFormula q.2 i j hz,hq.2 i j z hz]
  unfold lower route corrected
  ring

omit hw hr in
theorem sample_ext {u v : ↥T.analyticRows}
    (h : ∀ i j z, z ∈ T.K i j → T.sample i j z u = T.sample i j z v) : u = v := by
  apply Subtype.ext
  funext p
  apply ContinuousMap.ext
  intro z
  have he := h p.1 p.2 z z.property
  rwa [sample_eq,sample_eq,T.get_mem _ _ z.property,T.get_mem _ _ z.property] at he

theorem defect_zero : T.defect W R 0 = 0 := by
  apply sample_ext
  intro i j z hz
  rw [(defect_formula hw hr).self_of_nhds i j z hz,map_zero]
  change corrected (0 : Unknown ι B) i z -
    R i j (0,corrected (0 : Unknown ι B) j (W i j (0,z))) = 0
  rw [center_corr,center_corr,(hw.change i j z hz).2,(hr.change i j z hz).2.1,sub_self]

theorem defect_iff :
    ∀ᶠ q in 𝓝 (0 : Vars A ι B), T.defect W R q = 0 ↔ T.Matches W R q.1 q.2 := by
  filter_upwards [defect_formula hw hr] with q hq
  constructor
  · intro he i j z hz
    have h := hq i j z hz
    rw [he,map_zero] at h
    exact sub_eq_zero.mp h.symm
  · intro he
    apply sample_ext
    intro i j z hz
    rw [hq i j z hz,he i j z hz,sub_self,map_zero]

end TrimmedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
set_option maxHeartbeats 2400000

variable {ι B : Type} [Fintype ι]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
namespace TrimmedAtlas
variable (T : TrimmedAtlas ι)
variable {W : ι → ι → A × ℂ → ℂ} {R : ι → ι → B × ℂ → ℂ}
variable {T} [FiniteDimensional ℂ B] (hw : T.Trial W) (hr : T.Model R)

def readCorr (i : ι) (z : ℂ) : Unknown ι B →L[ℂ] ℂ :=
  (eval z).comp ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ _ _))

omit [FiniteDimensional ℂ B] in
theorem corrDeriv (i : ι) (z : ℂ) :
    HasFDerivAt (fun u : Unknown ι B => corrected u i z) (readCorr i z) 0 := by
  exact (readCorr (B := B) i z).hasFDerivAt.const_add z

include hw hr
theorem defect_derivative (u : Unknown ι B) (i j : ι) (z : ℂ) (hz : z ∈ T.K i j) :
    T.sample i j z (vertical (T.defect W R) 0 0 u) =
      eval z (u.1 i) - T.g i j z * eval (T.w i j z) (u.1 j) - variation R T u.2 i j z := by
  let x := T.w i j z
  let L := fderiv ℂ (R i j) (0,x)
  let I := ContinuousLinearMap.inr ℂ A (Unknown ι B)
  let H := ContinuousLinearMap.snd ℂ (ι → DiskAlgebra) B
  let U := fun y : Unknown ι B => (y.2,corrected y j x)
  have hR : HasFDerivAt (R i j) L (U 0) := by
    have h : U 0 = (0,x) := Prod.ext rfl (center_corr _ _)
    rw [h]
    exact (hr.change i j z hz).1.differentiableAt.hasFDerivAt
  have hU : HasFDerivAt U (H.prod (readCorr j x)) 0 :=
    H.hasFDerivAt.prodMk (corrDeriv j x)
  have hF : HasFDerivAt (T.defect W R) (fderiv ℂ (T.defect W R) (0,0)) (I 0) := by
    rw [map_zero]
    exact ((defect_c1 hw hr).differentiableAt one_ne_zero).hasFDerivAt
  have hg := ((T.sample i j z).hasFDerivAt.comp 0 (hF.comp 0 I.hasFDerivAt))
  have hq : T.sample i j z ∘ T.defect W R ∘ I =ᶠ[𝓝 0]
      fun y => corrected y i z - R i j (U y) := by
    have h : Tendsto I (𝓝 0) (𝓝 0) := by simpa using (I.continuous.tendsto 0)
    filter_upwards [h.eventually (defect_formula hw hr)] with y hy
    have h' := hy i j z hz
    change T.sample i j z (T.defect W R (I y)) =
      corrected y i z - R i j (y.2,corrected y j (W i j (0,z))) at h'
    rw [(hw.change i j z hz).2] at h'
    exact h'
  have he := hg.unique (((corrDeriv i z).sub (hR.comp 0 hU)).congr_of_eventuallyEq hq)
  have hv := DFunLike.congr_fun he u
  change T.sample i j z (vertical (T.defect W R) 0 0 u) =
      eval z (u.1 i) - L (u.2,eval x (u.1 j)) at hv
  have hl (v : ℂ) : L (u.2,v) = variation R T u.2 i j z + v * T.g i j z := by
    rw [show (u.2,v) = (u.2,0) + v • ((0:B),(1:ℂ)) by simp,map_add,map_smul,smul_eq_mul]
    rw [show L (0,1) = T.g i j z from (hr.change i j z hz).2.2]
    rfl
  rw [hv,hl]
  dsimp [x]
  ring

theorem defect_coboundary (f : ι → DiskAlgebra) :
    (vertical (T.defect W R) 0 0 (f,0)).val = T.coboundary f := by
  funext p
  apply ContinuousMap.ext
  intro z
  have h := defect_derivative hw hr (f,0) p.1 p.2 z z.property
  rw [sample_eq,← T.formula f _ _ z.property] at h
  have h0 : variation R T 0 p.1 p.2 z = 0 := map_zero _
  rw [h0,sub_zero,T.get_mem _ _ z.property,T.get_mem _ _ z.property] at h
  exact h

end TrimmedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
set_option maxHeartbeats 2400000

variable {ι B : Type} [Fintype ι]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
namespace TrimmedAtlas
variable (T : TrimmedAtlas ι)
variable {W : ι → ι → A × ℂ → ℂ} {R : ι → ι → B × ℂ → ℂ}
variable {T} [FiniteDimensional ℂ B] (hw : T.Trial W) (hr : T.Model R)

namespace Triangle
variable (a : T.Triangle)

def shift (W : ι → ι → A × ℂ → ℂ) (q : Vars A ι B) := W a.i a.j (q.1,a.z)
def firstEnd (W : ι → ι → A × ℂ → ℂ) (q : Vars A ι B) :=
  corrected q.2 a.j (a.shift W q)
def lastEnd (W : ι → ι → A × ℂ → ℂ) (q : Vars A ι B) :=
  corrected q.2 a.k (W a.i a.k (q.1,a.z))
def secondEnd (W : ι → ι → A × ℂ → ℂ) (R : ι → ι → B × ℂ → ℂ) (q : Vars A ι B) :=
  R a.j a.k (q.2.2,a.lastEnd W q)

include hw
omit [NormedSpace ℂ B] [FiniteDimensional ℂ B] in
theorem shift_zero : a.shift (B := B) W 0 = T.w a.i a.j a.z := (hw.change _ _ _ a.hj).2

omit [NormedSpace ℂ B] [FiniteDimensional ℂ B] in
theorem shift_cont : ContinuousAt (a.shift (B := B) W) 0 :=
  (hw.change _ _ _ a.hj).1.continuousAt.comp
    (f := fun q : Vars A ι B => (q.1,a.z)) (continuousAt_fst.prodMk continuousAt_const)

theorem last_zero : a.lastEnd (B := B) W 0 = T.w a.i a.k a.z :=
  route_center hw _ _ a.hk

theorem first_zero : a.firstEnd (B := B) W 0 = T.w a.i a.j a.z :=
  route_center hw _ _ a.hj

theorem first_cont : ContinuousAt (a.firstEnd (B := B) W) 0 :=
  (route_c1 hw a.i a.j a.hj).continuousAt.comp
    (f := fun q : Vars A ι B => (q,a.z)) (continuousAt_id.prodMk continuousAt_const)

theorem last_tendsto : Tendsto (fun q : Vars A ι B => (q.2.2,a.lastEnd W q))
    (𝓝 0) (𝓝 ((0:B),T.w a.i a.k a.z)) := by
  have hc : ContinuousAt (a.lastEnd (B := B) W) 0 :=
    (route_c1 hw a.i a.k a.hk).continuousAt.comp
      (f := fun q : Vars A ι B => (q,a.z)) (continuousAt_id.prodMk continuousAt_const)
  have h := hc.tendsto
  rw [last_zero hw] at h
  exact ((continuousAt_snd.comp continuousAt_snd).tendsto).prodMk_nhds h

include hr
theorem second_cont : ContinuousAt (a.secondEnd W R) 0 := by
  obtain ⟨hj,he,_⟩ := T.triple _ _ _ _ a.hj a.hk
  have hc := (hr.change _ _ _ hj).1
  rw [he] at hc
  have ht := (hc.continuousAt.tendsto.comp (a.last_tendsto hw))
  have hl : a.secondEnd W R 0 = R a.j a.k (0,T.w a.i a.k a.z) := by
    unfold secondEnd
    rw [last_zero hw]
    rfl
  rw [ContinuousAt,hl]
  exact ht

/-- Compare the two routes to the i-th target disk via j and via k.
The j-to-k row is evaluated at the moving source coordinate. -/
def identityData (hw : T.Trial W) (hr : T.Model R) (a : T.Triangle) : Triple B (T.defect W R) 0 where
  ij := fun q => T.sample a.j a.k (a.shift W q)
  jk := fun _ => T.sample a.i a.j a.z
  ik := fun _ => T.sample a.i a.k a.z
  cij := by
    have h : a.shift (B := B) W 0 ∈ interior (T.K a.j a.k) := by
      rw [shift_zero hw]; exact a.inner
    exact (T.sample_cont _ _ h).comp (a.shift_cont hw)
  cjk := continuousAt_const
  cik := continuousAt_const
  b := fun q => q.2.2
  u := a.firstEnd W
  v := a.secondEnd W R
  cb := continuousAt_snd.comp continuousAt_snd
  cu := a.first_cont hw
  cv := a.second_cont hw hr
  G := R a.i a.j
  L := fderiv ℂ (R a.i a.j) (0,T.w a.i a.j a.z)
  hd := by
    rw [first_zero hw]
    exact (hr.change _ _ _ a.hj).1.hasStrictFDerivAt
  first := by
    have ht : Tendsto (a.shift (B := B) W) (𝓝 0) (𝓝 (T.w a.i a.j a.z)) := by
      have h := (a.shift_cont (B := B) hw).tendsto
      rwa [shift_zero hw] at h
    have hw' := (continuous_fst.tendsto (0 : Vars A ι B)).eventually
      (hw.triple a.i a.j a.k a.z a.hj a.hk)
    filter_upwards [ht.eventually (mem_interior_iff_mem_nhds.mp a.inner),hw',
        defect_formula hw hr] with q hq hq' h
    rw [h a.j a.k _ hq]
    change W a.j a.k (q.1,a.shift W q) = W a.i a.k (q.1,a.z) at hq'
    rw [hq']
    rfl
  second := by
    have ht := (a.last_tendsto (B := B) hw).eventually
      (hr.triple a.i a.j a.k a.z a.hj a.hk)
    filter_upwards [ht,defect_formula hw hr] with q hq h
    rw [h a.i a.k _ a.hk,h a.i a.j _ a.hj]
    change R a.i a.j (q.2.2,a.secondEnd W R q) = R a.i a.k (q.2.2,a.lastEnd W q) at hq
    rw [hq]
    change (corrected q.2 a.i a.z - R a.i a.k (q.2.2,a.lastEnd W q)) -
      (corrected q.2 a.i a.z - R a.i a.j (q.2.2,a.firstEnd W q)) = _
    abel

theorem central_jump (v : ↥T.analyticRows)
    (h : (a.identityData hw hr).Closed v) : T.jumpMap a.i a.j a.k a.z v.val = 0 := by
  change T.sample a.i a.k a.z v - T.sample a.i a.j a.z v =
    fderiv ℂ (R a.i a.j) (0,T.w a.i a.j a.z) (0,1) * T.sample a.j a.k (a.shift (B := B) W 0) v at h
  rw [shift_zero hw,(hr.change _ _ _ a.hj).2.2,sample_eq,sample_eq,sample_eq] at h
  change T.get a.i a.j a.z v.val - T.get a.i a.k a.z v.val +
    T.g a.i a.j a.z * T.get a.j a.k (T.w a.i a.j a.z) v.val = 0
  rw [← h]
  abel

end Triangle
end TrimmedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
