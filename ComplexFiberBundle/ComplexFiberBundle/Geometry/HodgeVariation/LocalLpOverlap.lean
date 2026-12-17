import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange
import ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

noncomputable section
open Set Filter LieAlgebra MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open LinearizedHodge


private theorem compact_l2 {K : Set ℂ} (hK : IsCompact K) {f : ℂ → ℂ}
    (hf : ContinuousOn f K) : MemLp f 2 (volume.restrict K) :=
  (memLp_two_iff_integrable_sq_norm
    (hf.aestronglyMeasurable_of_isCompact hK hK.measurableSet)).mpr
    (ContinuousOn.integrableOn_compact hK (hf.norm.pow 2))

private theorem compact_l2_eq {K : Set ℂ} (hK : IsCompact K) {f : ℂ → ℂ}
    (hf : ContinuousOn f K) :
    lpNorm f 2 (volume.restrict K) = Real.sqrt (∫ x in K, ‖f x‖ ^ 2) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
    (compact_l2 hK hf).aestronglyMeasurable,Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,one_div]

/-- The inverse Jacobian and a continuous scalar entry of the frame transition
are bounded together, independently of the section being transported. -/
private theorem scalar_l2_change (T : OpenPartialHomeomorph ℂ ℂ) {K : Set ℂ}
    (hK : IsCompact K) (hKT : K ⊆ T.source)
    (hd : ∀ w ∈ T.target, ContDiffAt ℝ 1 T.symm w)
    {a : ℂ → ℂ} (ha : ContinuousOn a K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ → ℂ, ContinuousOn f (T '' K) →
      lpNorm (fun z => f (T z) * a z) 2 (volume.restrict K) ≤
        C * lpNorm f 2 (volume.restrict (T '' K)) := by
  let S := T '' K
  have hT : ContinuousOn T K := T.continuousOn.mono hKT
  have hS : IsCompact S := hK.image_of_continuousOn hT
  have hST : S ⊆ T.target := image_subset_iff.mpr (fun _ hz => T.map_source (hKT hz))
  have hKS : T.symm '' S = K := by
    ext z
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
      rwa [T.left_inv (hKT hu)]
    · intro hz
      exact ⟨T z,⟨z,hz,rfl⟩,T.left_inv (hKT hz)⟩
  have hTs : ContinuousOn T.symm S := T.symm.continuousOn.mono hST
  have hTK : MapsTo T.symm S K := image_subset_iff.mp hKS.le
  have hA : ContinuousOn (fun w => |(fderiv ℝ T.symm w).det|) S := by
    intro w hw
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hd w (hST hw)).continuousAt_fderiv one_ne_zero)).abs.continuousWithinAt
  have ha' : ContinuousOn (fun w => a (T.symm w)) S := ha.comp hTs hTK
  let m := fun w => |(fderiv ℝ T.symm w).det| * ‖a (T.symm w)‖ ^ 2
  have hm : ContinuousOn m S := hA.mul (ha'.norm.pow 2)
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn hm
  refine ⟨Real.sqrt (max M 0),Real.sqrt_nonneg _,fun f hf => ?_⟩
  have hsrc : ContinuousOn (fun z => f (T z) * a z) K :=
    (hf.comp hT (mapsTo_image _ _)).mul ha
  rw [compact_l2_eq hK hsrc,compact_l2_eq hS hf,← Real.sqrt_mul (le_max_right M 0)]
  apply Real.sqrt_le_sqrt
  have hder : ∀ w ∈ S, HasFDerivWithinAt T.symm (fderiv ℝ T.symm w) S w :=
    fun w hw => ((hd w (hST hw)).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn T.symm S := T.symm.injOn.mono hST
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume hS.measurableSet hder hinj
    (fun z => ‖f (T z) * a z‖ ^ 2)
  rw [hKS] at he
  rw [he]
  calc
    _ = ∫ w in S, m w * ‖f w‖ ^ 2 := by
      apply setIntegral_congr_fun hS.measurableSet
      intro w hw
      simp only [T.right_inv (hST hw),smul_eq_mul,norm_mul]
      unfold m
      ring
    _ ≤ ∫ w in S, max M 0 * ‖f w‖ ^ 2 := by
      apply setIntegral_mono_on
        (ContinuousOn.integrableOn_compact hS (hm.mul (hf.norm.pow 2)))
        (ContinuousOn.integrableOn_compact hS (continuousOn_const.mul (hf.norm.pow 2)))
        hS.measurableSet
      intro w hw
      exact mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans ((hM w hw).trans (le_max_left M 0))) (sq_nonneg _)
    _ = _ := integral_const_mul _ _

variable {X ι L : Type*} [TopologicalSpace X]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas X ι}

/-- On a compact chart overlap the coordinate L² norms transform by a fixed
local bound, valid for every section with continuous coefficient functions. -/
theorem local_L2_change_nonneg (J : AdjointFrames j L) (i k : ι) (K : Set ℂ)
    (hK : IsCompact K) (hi : K ⊆ (j.e i).target)
    (hk : ∀ z ∈ K, (j.e i).symm z ∈ (j.e k).source)
    (t : Fin (Module.finrank ℂ L)) :
    let T := fun z => (j.e k) ((j.e i).symm z)
    let e := Module.finBasis ℂ L
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ → L, (∀ l, ContinuousOn (fun z => e.coord l (f z)) (T '' K)) →
      lpNorm (fun z => e.coord t ((J.g i k ((j.e i).symm z)) (f (T z)))) 2
        (volume.restrict K) ≤
      C * ∑ l, lpNorm (fun z => e.coord l (f z)) 2 (volume.restrict (T '' K)) := by
  let T := CurveStokes.overlap j i k
  let e := Module.finBasis ℂ L
  let a := fun (l : Fin (Module.finrank ℂ L)) (z : ℂ) =>
    e.coord t (J.g i k ((j.e i).symm z) (e l))
  have hKT : K ⊆ T.source := fun z hz => ⟨hi hz,hk z hz⟩
  have hd : ∀ w ∈ T.target, ContDiffAt ℝ 1 T.symm w :=
    fun w hw => CurveStokes.overlap_smooth j k i w hw
  have ha (l) : ContinuousOn (a l) K := by
    intro z hz
    have h := J.hol i k ((j.e i).symm z) ((j.e i).map_target (hi hz)) (hk z hz)
      (e l) (e.coord t)
    rw [(j.e i).right_inv (hi hz)] at h
    exact h.continuousAt.continuousWithinAt
  choose C hc hC using fun l => scalar_l2_change T hK hKT hd (ha l)
  refine ⟨∑ l, C l,Finset.sum_nonneg (fun l _ => hc l),fun f hf => ?_⟩
  let b := fun (l : Fin (Module.finrank ℂ L)) (z : ℂ) => e.coord l (f (T z)) * a l z
  have hb (l) : MemLp (b l) 2 (volume.restrict K) :=
    compact_l2 hK (((hf l).comp (T.continuousOn.mono hKT) (mapsTo_image _ _)).mul (ha l))
  have he : (fun z => e.coord t ((J.g i k ((j.e i).symm z)) (f (T z)))) = ∑ l, b l := by
    funext z
    rw [Finset.sum_apply]
    conv_lhs => rw [← e.sum_repr (f (T z))]
    simp only [map_sum,map_smul,smul_eq_mul]
    rfl
  calc
    _ = lpNorm (∑ l, b l) 2 (volume.restrict K) := congrArg (fun g => lpNorm g 2
      (volume.restrict K)) he
    _ ≤ ∑ l, lpNorm (b l) 2 (volume.restrict K) :=
      lpNorm_sum_le (fun l _ => hb l) (by norm_num)
    _ ≤ (∑ l, C l) * ∑ l, lpNorm (fun z => e.coord l (f z)) 2
        (volume.restrict (T '' K)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl => ?_
      exact (hC l _ (hf l)).trans
        (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => hc i) hl) lpNorm_nonneg)

theorem local_L2_change (J : AdjointFrames j L) (i k : ι) (K : Set ℂ)
    (hK : IsCompact K) (hi : K ⊆ (j.e i).target)
    (hk : ∀ z ∈ K, (j.e i).symm z ∈ (j.e k).source)
    (t : Fin (Module.finrank ℂ L)) :
    let T := fun z => (j.e k) ((j.e i).symm z)
    let e := Module.finBasis ℂ L
    ∃ C : ℝ, ∀ f : ℂ → L, (∀ l, ContinuousOn (fun z => e.coord l (f z)) (T '' K)) →
      lpNorm (fun z => e.coord t ((J.g i k ((j.e i).symm z)) (f (T z)))) 2
        (volume.restrict K) ≤
      C * ∑ l, lpNorm (fun z => e.coord l (f z)) 2 (volume.restrict (T '' K)) := by
  obtain ⟨C,_,hC⟩ := local_L2_change_nonneg J i k K hK hi hk t
  exact ⟨C,hC⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
