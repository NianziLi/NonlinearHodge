import ComplexFiberBundle.Geometry.HodgeVariation.TangentLocalCompact
import ComplexFiberBundle.Geometry.HodgeVariation.LocalLpOverlap
import ComplexFiberBundle.Geometry.HodgeVariation.SectionSubsequence

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
open PlanarDolbeault
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

open private scalar_l2_change from ComplexFiberBundle.Geometry.HodgeVariation.LocalLpOverlap
namespace TangentLimit

def rep (v : ℕ → TangentField j) (i : ι) (n : ℕ) := (v n).v i

def Bounded (v : ℕ → TangentField j) : Prop :=
  ∀ i K, IsCompact K → K ⊆ (j.e i).target →
    ∃ C : ℝ, ∀ n, lpNorm ((v n).v i) 2 (volume.restrict K) ≤ C

theorem cont (v : TangentField j) (i : ι) {K : Set ℂ} (hi : K ⊆ (j.e i).target) :
    ContinuousOn (v.v i) K := fun z hz => (v.smooth i z (hi hz)).continuousAt.continuousWithinAt

open CurveStokes
def weight (j : CurveAtlas X ι) (i k : ι) (z : ℂ) := j.jac k i ((j.e i).symm z)

lemma weight_cont (j : CurveAtlas X ι) (i k : ι) {K : Set ℂ}
    (hi : K ⊆ (overlap j i k).source) : ContinuousOn (weight j i k) K := by
  intro z hz
  let T := overlap j i k
  exact (((overlap_analytic j k i (T z) (T.map_source (hi hz))).deriv).continuousAt.comp
    (T.continuousAt (hi hz))).continuousWithinAt

lemma law (v : TangentField j) (i k : ι) {z : ℂ} (hz : z ∈ (overlap j i k).source) :
    v.v i z = v.v k (overlap j i k z) * weight j i k z := by
  have h := v.law k i ((j.e i).symm z) hz.2 ((j.e i).map_target hz.1)
  rw [(j.e i).right_inv hz.1,mul_comm] at h
  exact h.symm

theorem change_bound (j : CurveAtlas X ι) (i k : ι) (K W : Set ℂ)
    (hK : IsCompact K) (hW : IsCompact W) (hi : K ⊆ (overlap j i k).source)
    (hk : overlap j i k '' K ⊆ W) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (v : TangentField j) (g : ℂ → ℂ),
      ContinuousOn (v.v k - g) W →
      lpNorm (fun z => v.v i z - g (overlap j i k z) * weight j i k z)
        2 (volume.restrict K) ≤ M * lpNorm (v.v k - g) 2 (volume.restrict W) := by
  let T := overlap j i k
  have hd : ∀ z ∈ T.target, ContDiffAt ℝ 1 T.symm z :=
    fun z hz => overlap_smooth j k i z hz
  obtain ⟨M,hM,he⟩ := scalar_l2_change T hK hi hd (weight_cont j i k hi)
  refine ⟨M,hM,fun v g hg => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (lp_subset (lp_compact hW hg) hk) hM)
  apply le_trans _ (he _ (hg.mono hk))
  apply le_of_eq
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  rw [law v i k (hi hz),Pi.sub_apply,sub_mul]

theorem from_windows {k : ℕ} (i : Fin k → ι) (W : Fin k → Set ℂ)
    (hW : ∀ a, IsCompact (W a)) (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (hc : ∀ x : X, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a))
    (v : ℕ → TangentField j) (C : ℝ)
    (hb : ∀ n a, lpNorm ((v n).v (i a)) 2 (volume.restrict (W a)) ≤ C) : Bounded v := by
  intro m D hD hi
  refine lp_compact_bound (rep v m) (fun n => cont (v n) m Subset.rfl) hD ?_
  intro z hz
  obtain ⟨a,ha,ha'⟩ := hc ((j.e m).symm z)
  let T := overlap j m (i a)
  have hzT : z ∈ T.source := ⟨hi hz,ha⟩
  have hop : IsOpen (T.source ∩ T ⁻¹' interior (W a)) := T.isOpen_inter_preimage isOpen_interior
  obtain ⟨K,hK,hzK,hKT⟩ := exists_compact_subset hop (show z ∈ _ from ⟨hzT,ha'⟩)
  have ht : K ⊆ T.source := fun _ hz => (hKT hz).1
  have hkw : T '' K ⊆ W a := image_subset_iff.mpr fun x hy => (show T x ∈ W a from interior_subset (hKT hy).2)
  obtain ⟨M,hM,h⟩ := change_bound j m (i a) K (W a) hK (hW a) ht hkw
  refine ⟨K,mem_interior_iff_mem_nhds.mp hzK,hK,fun _ h => (ht h).1,M*C,fun n => ?_⟩
  have h' := h (v n) 0 ((cont (v n) (i a) (hw a)).sub continuousOn_const)
  simp only [Pi.zero_apply, zero_mul, sub_zero] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left (hb n a) hM)


/-- Any two local limits along the same subsequence have exactly the
tangent-vector transition law wherever their windows contain the point. -/
theorem matching (v : ℕ → TangentField j) (i k : ι)
    {D W : Set ℂ} (hD : IsCompact D) (hW : IsCompact W)
    (hi : D ⊆ (j.e i).target) (hk : W ⊆ (j.e k).target)
    {f g : ℂ → ℂ} (hf : ContinuousOn f D) (hg : ContinuousOn g W)
    (cf : Converges D (rep v i) f) (cg : Converges W (rep v k) g)
    {z : ℂ} (hz : z ∈ interior D) (h : (j.e i).symm z ∈ (j.e k).source)
    (hw : j.e k ((j.e i).symm z) ∈ interior W) :
    f z = g (overlap j i k z) * weight j i k z := by
  let T := overlap j i k
  let U := interior D ∩ (T.source ∩ T ⁻¹' interior W)
  have hzU : z ∈ U := ⟨hz,⟨hi (interior_subset hz),h⟩,hw⟩
  have hU : IsOpen U := isOpen_interior.inter (T.isOpen_inter_preimage isOpen_interior)
  obtain ⟨K,hK,hzK,hKU⟩ := exists_compact_subset hU hzU
  have hKD : K ⊆ D := fun _ hy => interior_subset (hKU hy).1
  have hKT : K ⊆ T.source := fun _ hy => (hKU hy).2.1
  have hKW : T '' K ⊆ W := image_subset_iff.mpr fun x hy => (show T x ∈ W from interior_subset (hKU hy).2.2)
  obtain ⟨M,hM,hC⟩ := change_bound j i k K W hK hW hKT hKW
  let G (y) := g (T y) * weight j i k y
  have cG : ContinuousOn G K := (hg.comp (T.continuousOn.mono hKT)
    (image_subset_iff.mp hKW)).mul (weight_cont j i k hKT)
  have cF : ContinuousOn f K := hf.mono hKD
  have h' (n) :
      lpNorm (f-G) 2 (volume.restrict K) ≤ lpNorm (rep v i n - f) 2 (volume.restrict D)
        + M * lpNorm (rep v k n - g) 2 (volume.restrict W) := by
    refine (lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub
      (lp_compact hK cF) (lp_compact hK (cont (v n) i (hKD.trans hi))) (by norm_num)).trans
        (add_le_add ?_ (hC (v n) g ((cont (v n) k hk).sub hg)))
    rw [lpNorm_sub_comm]
    exact lp_subset (lp_compact hD ((cont (v n) i hi).sub hf)) hKD
  unfold Converges at cf cg
  have hlim := cf.add (cg.const_mul M)
  have he := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall h')
  simp only [mul_zero,add_zero] at he
  have ee := (lpNorm_eq_zero (lp_compact hK (cF.sub cG)) (by norm_num)).mp
    (le_antisymm he lpNorm_nonneg)
  have ee' : f =ᵐ[volume.restrict (interior K)] G :=
    (ae_restrict_of_ae_restrict_of_subset interior_subset ee).mono fun _ he' =>
      sub_eq_zero.mp he'
  exact Measure.eqOn_open_of_ae_eq ee' isOpen_interior (cF.mono interior_subset)
    (cG.mono interior_subset) hzK

end TangentLimit

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
