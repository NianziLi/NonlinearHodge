import ComplexFiberBundle.Geometry.Energy.HitchinChernDivergence

noncomputable section
open Complex LieAlgebra Filter
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

open MetricJet

def splitCoeff (q r : L) (v : ℂ) := v • q + starRingEnd ℂ v • r

def wedgeDensity (f g : ℂ → L) : ℝ :=
  (-2 * (kill (f 1) (g I) - kill (f I) (g 1))).re

omit [FiniteDimensional ℂ L] in
private theorem eval_slope (q r b c : L) (m : ℂ) :
    let x := splitCoeff q r
    let d := splitCoeff c b
    (-2 : ℂ) * (kill (d 1) (x (I * I)) + kill (x 1) (d (I * I) + x (m * starRingEnd ℂ I)) -
      (kill (d I) (x (I * 1)) + kill (x I) (d (I * 1) + x (m * starRingEnd ℂ 1)))) =
      8 * (kill q b + kill r c) + (4 * I) * (kill q q * m - kill r r * starRingEnd ℂ m) := by
  dsimp only
  rw [I_mul_I,mul_one,conj_I,map_one,mul_one]
  simp only [splitCoeff,kill,map_mul,map_neg,conj_I,map_one,one_smul,neg_smul,
    map_add,LinearMap.add_apply,LinearMap.neg_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,LieModule.traceForm_comm ℂ L L b q,LieModule.traceForm_comm ℂ L L b r,
    LieModule.traceForm_comm ℂ L L c q,LieModule.traceForm_comm ℂ L L c r]
  ring_nf
  simp only [I_sq]
  ring

theorem slope_re (C : HitchinConnection P D) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) (b c : L) (m : ℂ) :
    let q := higgsPart P i z
    let r := adjointPart P i z
    (8 * (kill q b + kill r c) + (4 * I) * (kill q q * m - kill r r * starRingEnd ℂ m)).re =
      (-2 * I * (kill (P.H.a i z) (P.H.a i z) * m)).re +
        8 * (kill q (b + P.dag i z c)).re := by
  dsimp only [adjointPart]
  have h := real_killing C i z hz (higgsPart P i z) (P.dag i z c)
  rw [dag_square] at h
  rw [h,real_killing C i z hz]
  have he : kill (higgsPart P i z) (higgsPart P i z) =
      (-(1 / 4) : ℂ) * kill (P.H.a i z) (P.H.a i z) := by
    have hs : higgsFactor * higgsFactor = -(1 / 4 : ℂ) := by
      unfold higgsFactor
      rw [div_mul_div_comm,show 2 * I * (2 * I) = -4 by
        rw [mul_mul_mul_comm,I_mul_I]
        ring]
      ring
    simp only [higgsPart,kill,map_smul,LinearMap.smul_apply,smul_eq_mul,←mul_assoc,hs]
  rw [he]
  simp only [kill,map_add,Complex.mul_re,Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.conj_re,Complex.conj_im,Complex.neg_im,Complex.neg_re,
    Complex.I_re,Complex.I_im,Complex.re_ofNat,Complex.im_ofNat]
  norm_num [Complex.div_re,Complex.div_im]
  ring

/-- The derivative includes the motion of each copy of Ψ and of the surface
complex structure. The coefficient m is the actual velocity of j. -/
theorem wedge_variation (C : HitchinConnection P D) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) (b c : L) (m : ℂ) (f g : ℝ → ℂ → L)
    (hf : ∀ v, f 0 v = splitCoeff (higgsPart P i z) (adjointPart P i z) v)
    (hg : ∀ v, g 0 v = f 0 (I * v))
    (df : ∀ v, Rate (fun t => f t v) (splitCoeff c b v))
    (dg : ∀ v, Rate (fun t => g t v) (splitCoeff c b (I * v) + f 0 (m * starRingEnd ℂ v))) :
    HasDerivAt (fun t => wedgeDensity (f t) (g t))
      ((-2 * I * (kill (P.H.a i z) (P.H.a i z) * m)).re +
        8 * (kill (higgsPart P i z) (b + P.dag i z c)).re) 0 := by
  have d (v w : ℂ) :
      HasDerivAt (fun t => kill (f t v) (g t w))
        (kill (splitCoeff c b v) (g 0 w) +
          kill (f 0 v) (splitCoeff c b (I * w) + f 0 (m * starRingEnd ℂ w))) 0 :=
    ((df v).bilinear (dg w) (LieModule.traceForm ℂ L L)) (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    (((d 1 I).sub (d I 1)).const_mul (-2 : ℂ))
  refine h.congr_deriv ?_
  simp only [Complex.reCLM_apply,hg,hf]
  rw [eval_slope]
  exact slope_re C i z hz b c m


/-- The paper's wedge integral is the squared Higgs norm in a central
holomorphic chart. -/
theorem wedge_center (P : HiggsData J) (i : ι) (z : ℂ) :
    let q := higgsPart P i z
    let r := adjointPart P i z
    wedgeDensity (splitCoeff q r) (fun v => splitCoeff q r (I*v)) =
      2 * (kill (P.H.a i z) (P.dag i z (P.H.a i z))).re := by
  dsimp only
  unfold wedgeDensity
  have h (q r : L) :
      -2 * (kill (splitCoeff q r 1) (splitCoeff q r (I * I)) -
        kill (splitCoeff q r I) (splitCoeff q r (I * 1))) = 8 * kill q r := by
    rw [I_mul_I,mul_one]
    simp only [splitCoeff,kill,map_neg,conj_I,map_one,one_smul,neg_smul,
      map_add,LinearMap.add_apply,LinearMap.neg_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,LieModule.traceForm_comm ℂ L L r q]
    ring_nf
    simp only [I_sq]
    ring
  rw [h]
  have hm : (8 : ℂ) * higgsFactor * starRingEnd ℂ higgsFactor = 2 := by
    simp only [higgsFactor,map_div₀,map_mul,conj_I,map_one,map_ofNat]
    field_simp
    ring_nf
    simp
  simp only [adjointPart,higgsPart,map_smulₛₗ,kill,LinearMap.smul_apply,
    smul_eq_mul,←mul_assoc,RingHom.id_apply]
  rw [mul_right_comm (8:ℂ) _ higgsFactor,hm]
  simp
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
