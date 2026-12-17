import ComplexFiberBundle.Geometry.Energy.EnergyBeltramiFrames

noncomputable section
open Complex LieAlgebra Filter MeasureTheory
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
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

namespace BeltramiEnergy

def center (P : HiggsData J) : Hol J := ⟨P.H.a,holCoefficients P⟩

/-- The Higgs form, evaluated on real tangent vectors in the moving coframe. -/
def higgs (a : Hol J) (b : BeltramiRep j) (i : ι) (z v : ℂ) :=
  coframe (b.v i z) v • a.val i z

omit [FiniteDimensional ℂ L] in
theorem higgs_glue (a : Hol J) (b : BeltramiRep j) (i k : ι) (x : X)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) (v : ℂ) :
    higgs a b i (j.e i x) v = J.g i k x (higgs a b k (j.e k x) (j.jac i k x * v)) := by
  rw [higgs,higgs,a.property.2.2 i k x hi hk,id_eq,
    coframe_change _ _ _ (b.law i k x hi hk),map_smul,smul_smul,mul_comm]

omit [FiniteDimensional ℂ L] in
theorem higgs_type (a : Hol J) (b : BeltramiRep j) (hb : small b)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (v : ℂ) :
    higgs a b i z (structureAt (b.v i z) v) = I • higgs a b i z v := by
  rw [higgs,higgs,intertwines (hb i z hz),smul_smul]

def realField (P : HiggsData J) (a : Hol J) (b : BeltramiRep j) (i : ι) (z v : ℂ) :=
  higgsFactor • (higgs a b i z v - P.dag i z (higgs a b i z v))

def chartDensity (P : HiggsData J) (a : Hol J) (b : BeltramiRep j) (i : ι) (z : ℂ) :=
  2 * det (b.v i z) * normCross P a a i z

/-- Real area in the moving conformal structure. No derivative has been
taken and no equation on a away from the center is imposed. -/
def chartEnergy (P : HiggsData J) (M : Partition j) (a : Hol J) (b : BeltramiRep j) :=
  M.integral (chartDensity P a b)

omit [FiniteDimensional ℂ L] in
private theorem wedge_change (b : ℂ) (q r : L) :
    wedgeDensity (fun v => splitCoeff q r (coframe b v))
      (fun v => splitCoeff q r (I * coframe b v)) = det b * (8 * kill q r).re := by
  let f := splitCoeff q r
  have e :
      -2 * (kill (f (coframe b 1)) (f (I * coframe b I)) -
        kill (f (coframe b I)) (f (I * coframe b 1))) = (det b : ℂ) * (8 * kill q r) := by
    rw [show (det b : ℂ) = 1 - b * conj b by rw [det,ofReal_sub,ofReal_one,mul_conj]]
    simp only [f,coframe_apply,splitCoeff,kill,map_add,map_mul,map_one,conj_I,
      map_neg,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      LieModule.traceForm_comm ℂ L L r q]
    ring_nf
    simp only [I_sq]
    ring
  unfold wedgeDensity
  rw [e,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]

theorem density_is_wedge (P : HiggsData J) (a : Hol J) (b : BeltramiRep j)
    (hb : small b) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    chartDensity P a b i z =
      wedgeDensity (realField P a b i z)
        (fun v => realField P a b i z (structureAt (b.v i z) v)) := by
  let q := higgsFactor • a.val i z
  have h (v : ℂ) : realField P a b i z v =
      splitCoeff q (P.dag i z q) (coframe (b.v i z) v) := by
    simp only [realField,higgs,q,splitCoeff,map_smulₛₗ,starFactor,smul_add,
      neg_smul,smul_neg,sub_eq_add_neg,smul_comm higgsFactor]
  rw [funext h]
  simp only [intertwines (hb i z hz)]
  rw [wedge_change]
  have he : (8 : ℂ) * higgsFactor * conj higgsFactor = 2 := by
    simp only [higgsFactor,map_div₀,map_mul,conj_I,map_one,map_ofNat]
    field_simp
    ring_nf
    simp
  unfold chartDensity normCross
  simp only [q,map_smulₛₗ,kill,LinearMap.smul_apply,RingHom.id_apply,smul_eq_mul,←mul_assoc]
  rw [mul_right_comm (8:ℂ) _ higgsFactor,he]
  simp only [mul_re,re_ofNat,im_ofNat,zero_mul,sub_zero]
  ring

theorem chartEnergy_independent [CompactSpace X] [T2Space X] (P : HiggsData J)
    (M N : Partition j) (a : Hol J) (b : BeltramiRep j) :
    chartEnergy P M a b = chartEnergy P N a b := by
  unfold chartEnergy
  apply M.integral_independent N
  · intro i z hz
    exact (continuousAt_const.mul (det_smooth.continuous.continuousAt.comp
      (b.smooth i z hz).continuousAt)).mul (normCross_smooth P a a i z hz).continuousAt
  · intro i k x hi hk
    unfold chartDensity det
    rw [normCross_glue _ _ _ i k x hi hk,normSq_eq_norm_sq,normSq_eq_norm_sq,
      norm_change b i k x hi hk]
    ring

def curve (w : semiharmonicTriples P) (t : ℝ) :=
  scaleBeltrami ((t:ℂ) * higgsFactor) (curvePart w)

def coefficient (w : semiharmonicTriples P) (t : ℝ) : Hol J :=
  center P + (t : ℂ) • w.val.2.2

theorem higgs_speed (w : semiharmonicTriples P) (i : ι) (z v : ℂ) :
    MetricJet.Rate (fun t => higgs (coefficient w t) (curve w t) i z v)
      (splitCoeff (w.val.2.2.val i z) (beltramiHiggs P (curvePart w) i z) v) := by
  intro l
  let m := (curvePart w).v i z
  have h : HasDerivAt (fun t : ℝ => coframe ((t:ℂ) * higgsFactor * m) v)
      (higgsFactor * m * conj v) 0 := by
    simpa only [coframe_apply,ofRealCLM_apply,ofReal_one,one_mul] using
      ((((ofRealCLM.hasDerivAt (x := 0)).mul_const higgsFactor).mul_const m).mul_const
        (conj v)).const_add v
  have k : HasDerivAt (fun t : ℝ => l ((coefficient w t).val i z)) (l (w.val.2.2.val i z)) 0 := by
    simp only [coefficient,Submodule.coe_add,Submodule.coe_smul,Pi.add_apply,Pi.smul_apply,
      map_add,map_smul,smul_eq_mul]
    simpa only [ofRealCLM_apply,ofReal_one,one_mul] using
      ((ofRealCLM.hasDerivAt (x := 0)).mul_const (l (w.val.2.2.val i z))).const_add
        (l ((center P).val i z))
  simp only [higgs,map_smul,smul_eq_mul]
  apply (h.mul k).congr_deriv
  simp [coefficient,center,coframe_apply,splitCoeff,beltramiHiggs,higgsPart,m]
  ring

end BeltramiEnergy

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
