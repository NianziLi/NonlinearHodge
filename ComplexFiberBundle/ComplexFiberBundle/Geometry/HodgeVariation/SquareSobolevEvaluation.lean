import ComplexFiberBundle.Geometry.HodgeVariation.SquareSobolevJets
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal
namespace ComplexFiberBundle.Geometry.HodgeVariation.SobolevPoint

/-- Sobolev W²,² defined by completion of the C² coefficient jets in
the product of the six L² spaces on the square. -/
def W22 : Submodule ℂ Data := jet.range.topologicalClosure

instance : CompleteSpace W22 := jet.range.isClosed_topologicalClosure.completeSpace_coe
instance : CompactSpace box := isCompact_iff_compactSpace.mp compact_box

def includeJet : jet.range →ₗᵢ[ℂ] W22 where
  toLinearMap := Submodule.inclusion jet.range.le_topologicalClosure
  norm_map' _ := rfl

lemma dense_jet : DenseRange (includeJet.toContinuousLinearMap : jet.range →L[ℂ] W22) := by
  exact (denseRange_inclusion_iff (s := (jet.range : Set Data)) subset_closure).mpr subset_rfl

def smoothJet : coefficients →ₗ[ℂ] W22 :=
  includeJet.toLinearMap.comp jet.rangeRestrict

def restrictSmooth : coefficients →ₗ[ℂ] ContinuousMap box ℂ where
  toFun f := ⟨box.domRestrict f.val,continuousOn_iff_continuous_domRestrict.mp
    (fun p hp => (f.property p hp).continuousAt.continuousWithinAt)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma restrictSmooth_bound (f : coefficients) :
    ‖restrictSmooth f‖ ≤ 2 * ‖jet f‖ := by
  apply ((restrictSmooth f).norm_le (by positivity)).mpr
  exact fun p => evaluation_bound f p p.property

theorem exists_representative :
    ∃ T : W22 →L[ℂ] ContinuousMap box ℂ, ‖T‖ ≤ 2 ∧
      ∀ f : coefficients, T (smoothJet f) = restrictSmooth f := by
  have hker : jet.ker ≤ restrictSmooth.ker := by
    intro f hf
    have ht := restrictSmooth_bound f
    rw [LinearMap.mem_ker.mp hf,norm_zero,mul_zero,norm_le_zero_iff] at ht
    exact ht
  let A := (jet.ker.liftQ restrictSmooth hker).comp jet.quotKerEquivRange.symm.toLinearMap
  have he (f : coefficients) : A (jet.rangeRestrict f) = restrictSmooth f := by
    have hh : jet.rangeRestrict f = jet.quotKerEquivRange (Submodule.Quotient.mk f) :=
      Subtype.ext (jet.quotKerEquivRange_apply_mk f).symm
    rw [hh]
    change jet.ker.liftQ restrictSmooth hker
      (jet.quotKerEquivRange.symm (jet.quotKerEquivRange (Submodule.Quotient.mk f))) = _
    rw [LinearEquiv.symm_apply_apply,Submodule.liftQ_apply]
  have hb (x : jet.range) : ‖A x‖ ≤ 2 * ‖x‖ := by
    obtain ⟨f,rfl⟩ := (LinearMap.range_eq_top.mp jet.range_rangeRestrict) x
    rw [he]
    exact restrictSmooth_bound f
  let B := A.mkContinuous 2 hb
  have hB : ‖B‖ ≤ 2 := B.opNorm_le_bound (by norm_num) hb
  refine ⟨B.extend includeJet.toContinuousLinearMap,?_,?_⟩
  · have hh := B.opNorm_extend_le (N := 1) dense_jet (fun x => by
      change ‖x‖ ≤ ((1 : NNReal) : ℝ) * ‖includeJet x‖
      simp)
    simpa using hh.trans (by simpa using hB : ((1 : NNReal) : ℝ) * ‖B‖ ≤ 2)
  · intro f
    exact (B.extend_eq dense_jet includeJet.isometry.isUniformInducing
      (jet.rangeRestrict f)).trans (he f)

noncomputable def representative : W22 →L[ℂ] ContinuousMap box ℂ :=
  Classical.choose exists_representative

theorem representative_norm : ‖representative‖ ≤ 2 :=
  (Classical.choose_spec exists_representative).1

theorem representative_smooth (f : coefficients) (p : box) :
    representative (smoothJet f) p = f.val p := by
  rw [show representative (smoothJet f) = restrictSmooth f from
    (Classical.choose_spec exists_representative).2 f]
  rfl

theorem representative_unique (T : W22 →L[ℂ] ContinuousMap box ℂ)
    (h : ∀ f : coefficients, ∀ p : box, T (smoothJet f) p = f.val p) :
    T = representative := by
  apply ContinuousLinearMap.ext
  intro x
  apply congrFun (dense_jet.equalizer T.continuous representative.continuous ?_) x
  funext u
  obtain ⟨f,rfl⟩ := (LinearMap.range_eq_top.mp jet.range_rangeRestrict) u
  exact ContinuousMap.ext (fun p => (h f p).trans (representative_smooth f p).symm)

def eval (p : box) : W22 →L[ℂ] ℂ :=
  (ContinuousMap.evalCLM ℂ p).comp representative

theorem eval_norm (p : box) : ‖eval p‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  exact ((representative x).norm_coe_le_norm p).trans
    ((representative.le_opNorm x).trans (mul_le_mul_of_nonneg_right
      representative_norm (norm_nonneg _)))


/- Zero extension is only used to compare the continuous representative
with its underlying L² class, whose measure is restricted to the square. -/
open Classical in
def byZero (f : ContinuousMap box ℂ) (p : Plane) : ℂ :=
  if h : p ∈ box then f ⟨p,h⟩ else 0

lemma byZero_at (f : ContinuousMap box ℂ) (p : Plane) (hp : p ∈ box) :
    byZero f p = f ⟨p,hp⟩ := dite_eq_left hp

lemma byZero_cont (f : ContinuousMap box ℂ) : ContinuousOn (byZero f) box := by
  rw [continuousOn_iff_continuous_domRestrict]
  rw [show box.domRestrict (byZero f) = ⇑f from funext (fun p => byZero_at f _ p.property)]
  exact f.continuous

lemma byZero_mem (f : ContinuousMap box ℂ) : MemLp (byZero f) 2 μ :=
  (memLp_two_iff_integrable_sq_norm ((byZero_cont f).aestronglyMeasurable
    compact_box.measurableSet)).mpr
    (((byZero_cont f).norm.pow 2).integrableOn_compact compact_box)

def asL2 : ContinuousMap box ℂ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (byZero_mem f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    filter_upwards [ae_restrict_mem (μ := volume) compact_box.measurableSet] with p hp
    simp only [Pi.add_apply,byZero_at _ p hp]
    rfl
  map_smul' c f := by
    rw [RingHom.id_apply,← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards [ae_restrict_mem (μ := volume) compact_box.measurableSet] with p hp
    simp only [Pi.smul_apply,byZero_at _ p hp]
    rfl

lemma asL2_bound (f : ContinuousMap box ℂ) : ‖asL2 f‖ ≤ 1 * ‖f‖ := by
  have h : ‖asL2 f‖^2 = ∫ p in box, ‖byZero f p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(byZero_mem f).coeFn_toLp] with p hp
    change inner ℝ (((byZero_mem f).toLp _) p) (((byZero_mem f).toLp _) p) = _
    rw [hp,real_inner_self_eq_norm_sq]
  have hq : IntegrableOn (fun _ => ‖f‖^2) box :=
    continuousOn_const.integrableOn_compact compact_box
  have hm : (∫ p in box, ‖byZero f p‖ ^ 2) ≤ ∫ _ in box, ‖f‖ ^ 2 := by
    refine setIntegral_mono_on ((memLp_two_iff_integrable_sq_norm
      (byZero_mem f).aestronglyMeasurable).mp (byZero_mem f)) hq compact_box.measurableSet ?_
    intro p hp
    rw [byZero_at f p hp]
    exact pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm _) 2
  have hc : (∫ _ in box, ‖f‖ ^ 2) = ‖f‖ ^ 2 := by
    rw [Measure.volume_eq_prod] at hq ⊢
    rw [setIntegral_prod _ hq]
    simp only [seg,setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left zero_le_one,
      one_smul]
  rw [one_mul]
  exact le_of_sq_le_sq (h.trans_le (hm.trans_eq hc)) (norm_nonneg _)

theorem representative_ae (v : W22) :
    ⇑(v.val 0) =ᵐ[μ] byZero (representative v) := by
  let A := asL2.mkContinuous 1 asL2_bound
  let B := (PiLp.proj (𝕜:=ℂ) 2 (fun _ : Fin 6 => Lp ℂ 2 μ) 0).comp W22.subtypeL
  have he : (B : W22 → Lp ℂ 2 μ) = (A.comp representative : W22 → Lp ℂ 2 μ) := by
    apply dense_jet.equalizer B.continuous (A.comp representative).continuous
    funext u
    obtain ⟨f,rfl⟩ := (LinearMap.range_eq_top.mp jet.range_rangeRestrict) u
    change (row_lp f 0).toLp _ = (byZero_mem (representative (smoothJet f))).toLp _
    apply MemLp.toLp_congr
    filter_upwards [ae_restrict_mem (μ := volume) compact_box.measurableSet] with p hp
    rw [byZero_at _ p hp,representative_smooth]
    rfl
  change ⇑(B v) =ᵐ[μ] _
  rw [congrFun he v]
  exact (byZero_mem (representative v)).coeFn_toLp

end ComplexFiberBundle.Geometry.HodgeVariation.SobolevPoint
end
