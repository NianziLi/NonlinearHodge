import ComplexFiberBundle.Geometry.HodgeVariation.GaugeParallel
import ComplexFiberBundle.Geometry.HodgeVariation.LocalizedHiggsJet
import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalAdjointFrames
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeReading
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.LinearCombination

noncomputable section
open Complex LieAlgebra Filter Set
open scoped ContDiff ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

private theorem scalar_deriv_line {f : ℂ → ℂ} {z d : ℂ}
    (hb : ScalarBar f z 0)
    (hc : ScalarBar (fun w => (starRingEnd ℂ) (f w)) z ((starRingEnd ℂ) d))
    (v : ℂ) :
    HasDerivAt (fun t : ℝ => f (z+t • v)) (v*d) 0 := by
  obtain ⟨D,hD,hI⟩ := hb
  obtain ⟨A,hA,hi⟩ := hc
  have ha : A = Complex.conjCLE.toContinuousLinearMap.comp D :=
    hA.unique (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hD)
  rw [ha,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply] at hi
  change conj (D I) = I * (conj (D 1) - 2 * conj d) at hi
  rw [mul_zero,sub_zero] at hI
  rw [hI,map_mul,Complex.conj_I,neg_mul,← mul_neg] at hi
  have hh := mul_left_cancel₀ Complex.I_ne_zero hi
  have hd : D 1 = d := by
    apply Complex.conjCLE.injective
    change conj (D 1) = conj d
    linear_combination -hh / 2
  have e : D v = v*d := by
    calc
      _ = D (v.re • (1:ℂ) + v.im • I) := by simp [Complex.real_smul]
      _ = _ := by
        rw [map_add,map_smul,map_smul,hI,hd,Complex.real_smul,Complex.real_smul,
          ← mul_assoc,← add_mul,Complex.re_add_im]
  have ht : HasDerivAt (fun t : ℝ => z+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  rw [← e]
  exact hD.comp_hasDerivAt_of_eq _ ht (by simp)

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]

private theorem section_deriv_line {f : ℂ → Z} {z : ℂ} {d : Z}
    (hb : ∀ l : Z →ₗ[ℂ] ℂ, ScalarBar (fun w => l (f w)) z 0)
    (hc : ∀ l : Z →ₗ[ℂ] ℂ, ScalarBar (fun w => (starRingEnd ℂ) (l (f w))) z
      ((starRingEnd ℂ) (l d))) (v : ℂ) :
    HasDerivAt (fun t : ℝ => f (z+t • v)) (v • d) 0 := by
  let b := Module.finBasis ℂ Z
  have H (i) := (scalar_deriv_line (hb (b.coord i))
      (hc (b.coord i)) v).smul_const (b i)
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => H i)
  have h₀ (w : Z) : ∑ i, (b.coord i) w • b i = w := b.sum_repr w
  have h₁ : ∑ i, (v*b.coord i d) • b i = v • d := by
    simp only [mul_smul,← Finset.smul_sum,h₀]
  simpa only [h₀,h₁] using h

variable {G η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Charts G Z η} {e : η}

private theorem derivative_in_frame (hc : ComplexSemisimple H e)
    {g : ℝ → G} {s : ℝ → Z} {a b : Z} (hg : ContinuousAt g 0)
    (hv : HasDerivAt (fun t => H.c e (g t * (g 0)⁻¹)) a 0)
    (hs : HasDerivAt s b 0) (hcanc : tangentBracket H e (s 0) a + b = 0) :
    HasDerivAt (fun t => adjointAt H e (g t)⁻¹ (s t)) 0 0 := by
  let A := fun y => adjointAt H e ((H.c e).symm y)⁻¹
  let p := H.c e 1
  have ha : DifferentiableAt ℂ A p :=
    hc.adjoint_inv_hol e p ((H.c e).map_source hc.identityChart)
  have h₀ : A p = ContinuousLinearMap.id ℂ Z := by
    simp only [A,p,(H.c e).left_inv hc.identityChart,inv_one,hc.adjoint_unit]
  have h₁ : fderiv ℂ A p a (s 0) = tangentBracket H e (s 0) a := by
    have hd := (ha.hasFDerivAt.clm_apply (hasFDerivAt_const (s 0) p)).restrictScalars ℝ
    have hh := hc.inverse_adjoint_velocity a (s 0)
    change fderiv ℝ (fun y => A y (s 0)) p a = _ at hh
    rw [hd.fderiv] at hh
    change A p 0 + fderiv ℂ A p a (s 0) = _ at hh
    rwa [map_zero,zero_add] at hh
  let r := fun t => H.c e (g t * (g 0)⁻¹)
  have hr : r 0 = p := by simp [r,p]
  let q := (p,s 0)
  have hp := ((ha.hasFDerivAt.comp q (hasFDerivAt_fst (𝕜 := ℂ))).clm_apply
    (hasFDerivAt_snd (𝕜 := ℂ))).restrictScalars ℝ
  have hm : HasDerivAt (fun t => A (r t) (s t)) 0 0 := by
    refine (hp.comp_hasDerivAt_of_eq _ (hv.prodMk hs) (Prod.ext hr.symm rfl)).congr_deriv ?_
    change A p b + fderiv ℂ A p a (s 0) = 0
    rw [h₀,ContinuousLinearMap.id_apply,h₁,add_comm,hcanc]
  have hl := ((adjointAt H e (g 0)⁻¹).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hm
  rw [map_zero] at hl
  refine hl.congr_of_eventuallyEq ?_
  have hmem : ∀ᶠ t in 𝓝 (0:ℝ), g t * (g 0)⁻¹ ∈ (H.c e).source :=
    (hg.mul continuousAt_const).eventually ((H.c e).open_source.mem_nhds
      (by simpa using hc.identityChart))
  filter_upwards [hmem] with t ht
  change adjointAt H e (g t)⁻¹ (s t) = adjointAt H e (g 0)⁻¹
    (adjointAt H e ((H.c e).symm (H.c e (g t * (g 0)⁻¹)))⁻¹ (s t))
  rw [(H.c e).left_inv ht,← ContinuousLinearMap.comp_apply,← hc.adjoint_product,
    mul_inv_rev,inv_inv,inv_mul_cancel_left]

omit [FiniteDimensional ℂ Z] in
private theorem constant_germ {f : ℂ → Z} {z : ℂ}
    (h : ∀ᶠ x in 𝓝 z, ∀ v : ℂ, HasDerivAt (fun t : ℝ => f (x+t • v)) 0 0) :
    ∀ᶠ y in 𝓝 z, f y = f z := by
  obtain ⟨δ,hδ,hD⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds z (half_pos hδ)] with y hy
  let v := y-z
  let F := fun t : ℝ => f (z+t • v)
  have hd (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 2) : HasDerivAt F 0 t := by
    have hw : dist (z+t • v) z < δ := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
      have hv : ‖v‖ < δ/2 := by rw [← dist_eq_norm]; exact hy
      have ht' : |t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1],ht.2.le⟩
      nlinarith [mul_le_mul_of_nonneg_right ht' (norm_nonneg v)]
    have h₁ := (hD hw v).scomp_of_eq t ((hasDerivAt_id' t).sub_const t) (by simp)
    rw [smul_zero] at h₁
    refine h₁.congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)
    simp only [F,Function.comp_apply,sub_smul]
    congr 1
    abel
  have e := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (show DifferentiableOn ℝ F (Ioo (-1:ℝ) 2) from fun t ht =>
      (hd t ht).differentiableAt.differentiableWithinAt)
    (fun {t} ht => (hd t ht).deriv) (x := 1) (y := 0) (by constructor <;> norm_num)
      (by constructor <;> norm_num)
  simpa [F,v,add_comm] using e

open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom

variable {X κ : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {j : CurveAtlas X κ}

/-- An infinitesimal Higgs automorphism is constant in a local frame
whose right logarithmic velocity is the negative flat connection form. -/
theorem parallel_read (hc : ComplexSemisimple H e) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    ∀ {J : AdjointFrames j Z} {P : HiggsData J} {D : PrincipalJet J}
      (M : HitchinConnection P D) (s : Sec J), gaugeD P s = 0 →
      ∀ (i : κ) (z : ℂ), z ∈ (j.e i).target → ∀ (g : ℂ → G),
      (∀ᶠ w in 𝓝 z, ∀ v : ℂ,
        ContinuousAt (fun t : ℝ => g (w+t • v)) 0 ∧
        HasDerivAt (fun t : ℝ => H.c e (g (w+t • v) * (g w)⁻¹))
          ((-v) • (M.A i w + higgsPart P i w) - (conj v) • adjointPart P i w) 0) →
      ∀ᶠ w in 𝓝 z, adjointAt H e (g w)⁻¹ (s.val i w) = adjointAt H e (g z)⁻¹ (s.val i z) := by
  let _ := hc.chartRing
  let _ := hc.chartAlgebra
  intro J P D M s hs i z hz g hg
  apply constant_germ (f := fun w => adjointAt H e (g w)⁻¹ (s.val i w))
  filter_upwards [hg,(j.e i).open_target.mem_nhds hz] with w hw hw'
  intro v
  obtain ⟨hp,ha⟩ := gauge_parallel M s hs i w hw'
  have hb : DbarAt (s.val i) w 0 := by
    have h := gaugeD_bar P s i w hw'
    rw [hs] at h
    exact h
  have hq : ⁅higgsPart P i w,s.val i w⁆ = 0 := by
    rw [← gaugeD_bracket P s i w,hs]
    rfl
  have hd := (chern_in_frame M i w hw' _ _).mp hp
  have hder := section_deriv_line (f := s.val i) (z := w)
    (fun l => by simpa only [map_zero] using hb l) hd v
  obtain ⟨h₁,h₂⟩ := hw v
  refine derivative_in_frame hc (a := (-v) • (M.A i w + higgsPart P i w) -
    (conj v) • adjointPart P i w) h₁ ?_ hder ?_
  · simpa only [zero_smul,add_zero] using h₂
  · change ⁅s.val i (w+(0:ℝ) • v),
        (-v) • (M.A i w + higgsPart P i w) - (conj v) • adjointPart P i w⁆ +
      v • (0 - ⁅M.A i w,s.val i w⁆) = 0
    rw [zero_smul,add_zero,← lie_skew,sub_lie,smul_lie,smul_lie,add_lie,hq,ha,
      add_zero,smul_zero,sub_zero,neg_smul,neg_neg,zero_sub,smul_neg,add_neg_cancel]

variable {Q E ι κ₀ : Type*} [TopologicalSpace Q] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Atlas Q E X G ι} {D : Charts X (Fin 2 → ℝ) κ₀} {u : FixedTensor ι E Z}

/-- Translating the line velocity identity through a curve chart gives
the locally constant adjoint value in every horizontal principal section. -/
theorem parallel_read_in_section (U : FramedAtlas A j H u)
    (pr : Principal A D H) (hc : ComplexSemisimple H e) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    ∀ {P : HiggsData (U.asAdjoint pr hc)} (M : HitchinConnection P (U.asJet pr hc))
      (s : Sec (U.asAdjoint pr hc)), gaugeD P s = 0 →
      ∀ (i : κ) (x : X), x ∈ (j.e i).source → ∀ (f : X → Q),
      let g := fun w => U.ratio pr i (f ((j.e i).symm w))
      (∀ᶠ w in 𝓝 (j.e i x), ∀ v : ℂ,
        ContinuousAt (fun t : ℝ => g (w+t • v)) 0 ∧
        HasDerivAt (fun t : ℝ => H.c e (g (w+t • v) * (g w)⁻¹))
          ((-v) • (M.A i w + higgsPart P i w) - (conj v) • adjointPart P i w) 0) →
      ∀ᶠ y in 𝓝 x, adjointAt H e (U.ratio pr i (f y))⁻¹ (s.val i (j.e i y)) =
        adjointAt H e (U.ratio pr i (f x))⁻¹ (s.val i (j.e i x)) := by
  let _ := hc.chartRing
  let _ := hc.chartAlgebra
  intro P M s hs i x hx f g hg
  have h := parallel_read hc M s hs i _ ((j.e i).map_source hx) g hg
  filter_upwards [(j.e i).open_source.mem_nhds hx,
    ((j.e i).continuousAt hx).eventually h] with y hy hy'
  simpa only [g,(j.e i).left_inv hx,(j.e i).left_inv hy] using hy'

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
