import ComplexFiberBundle.Geometry.Energy.MarkedEnergyDifferential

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

namespace FixedEnergy
open BeltramiEnergy MetricJet

/-- (1,0)-coefficient of the Hermitian part of a connection variation. -/
def symmetric (P : HiggsData J) (a : OneForm J) : Hol J :=
  (1/2:ℂ) • (a.2 + holStar P a.1)

def increment (P : HiggsData J) (a : OneForm J) (i : ι) (z : ℂ) :=
  splitCoeff ((symmetric P a).val i z) ((barStar P (symmetric P a)).val i z)

/-- Projection of the full real one-form onto its Hermitian part. -/
theorem increment_apply (P : HiggsData J) (a : OneForm J) (i : ι) (z v : ℂ) :
    let y := splitCoeff (a.2.val i z) (a.1.val i z) v
    increment P a i z v = (1/2:ℂ) • (y + P.dag i z y) := by
  dsimp only
  change splitCoeff ((1/2:ℂ) • (a.2.val i z + P.dag i z (a.1.val i z)))
    (P.dag i z ((1/2:ℂ) • (a.2.val i z + P.dag i z (a.1.val i z)))) v = _
  simp only [splitCoeff,map_smulₛₗ,map_div₀,map_one,map_ofNat,map_add,dag_square,
    conj_conj,smul_add,smul_comm (1/2:ℂ)]
  abel

/-- Symmetric component of D + t a in the central compact reduction. -/
def field (P : HiggsData J) (a : OneForm J) (i : ι) (z : ℂ) (t : ℝ) (v : ℂ) :=
  splitCoeff (higgsPart P i z) (adjointPart P i z) v + (t:ℂ) • increment P a i z v

def rotated (P : HiggsData J) (a : OneForm J) (m : BeltramiRep j) (i : ι) (z : ℂ) (t : ℝ) (v : ℂ) :=
  field P a i z t (structureAt ((t:ℂ) * higgsFactor * m.v i z) v)

def density (P : HiggsData J) (a : OneForm J) (m : BeltramiRep j) (i : ι) (p : ℝ × ℂ) :=
  wedgeDensity (field P a i p.2 p.1) (rotated P a m i p.2 p.1)

def energy (P : HiggsData J) (M : Partition j) (a : OneForm J) (m : BeltramiRep j) (t : ℝ) :=
  M.integral (fun i z => density P a m i (t,z))

theorem velocity_sym (P : HiggsData J) (a : OneForm J) (i : ι) (z : ℂ) :
    (barStar P (symmetric P a)).val i z + P.dag i z ((symmetric P a).val i z) =
      a.1.val i z + P.dag i z (a.2.val i z) := by
  let x := (1/2:ℂ) • (a.2.val i z + P.dag i z (a.1.val i z))
  change P.dag i z x + P.dag i z x = _
  simp only [x,map_smulₛₗ,map_div₀,map_one,map_ofNat,map_add,dag_square,← add_smul]
  rw [show (1/2:ℂ) + 1/2 = 1 by norm_num,one_smul,add_comm]

omit [FiniteDimensional ℂ L] in
private theorem rate_split (x y : L) (f : ℝ → ℂ) (d : ℂ)
    (h : HasDerivAt f d 0) :
    Rate (fun t => splitCoeff x y (f t)) (splitCoeff x y d) := by
  intro l
  simp only [splitCoeff,map_add,map_smul,smul_eq_mul]
  exact (h.mul_const _).add
    ((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h).mul_const _)

theorem field_speed (P : HiggsData J) (a : OneForm J) (i : ι) (z : ℂ)
    (f : ℝ → ℂ) (u d : ℂ) (hf : f 0 = u) (h : HasDerivAt f d 0) :
    Rate (fun t => field P a i z t (f t)) (increment P a i z u + field P a i z 0 d) := by
  intro l
  have h₁ := rate_split (higgsPart P i z) (adjointPart P i z) f d h l
  have h₂ := rate_split ((symmetric P a).val i z) ((barStar P (symmetric P a)).val i z) f d h l
  have ha := h₁.add ((ofRealCLM.hasDerivAt (x := 0)).mul h₂)
  simpa only [field,increment,map_add,map_smul,smul_eq_mul,Pi.mul_apply,ofRealCLM_apply,
    ofReal_zero,ofReal_one,hf,one_mul,zero_mul,add_zero,zero_add,add_comm] using! ha

theorem density_rate (C : HitchinConnection P D) (a : OneForm J) (m : BeltramiRep j)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    HasDerivAt (fun t => density P a m i (t,z))
      (baseArea P (baseForm m) i z + flatArea P a i z) 0 := by
  unfold flatArea
  rw [← velocity_sym P a]
  refine wedge_variation C i z hz _ _ (m.v i z) (field P a i z) (rotated P a m i z)
    (fun v => ?_) (fun v => ?_) (fun v => ?_) (fun v => ?_)
  · simp [field]
  · simp [rotated,structure_zero]
  · have h := field_speed P a i z (fun _ => v) v 0 rfl (hasDerivAt_const _ _)
    simpa only [field,increment,splitCoeff,ofReal_zero,map_zero,zero_smul,add_zero] using h
  · exact field_speed P a i z _ _ _ (by simp [structure_zero]) (structure_speed (m.v i z) v)

theorem field_smooth (P : HiggsData J) (a : OneForm J) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) (f : ℝ × ℂ → ℂ) (hf : ContDiffAt ℝ ∞ f (0,z))
    (l : L →ₗ[ℂ] ℂ) :
    ContDiffAt ℝ ∞ (fun w : ℝ × ℂ => l (field P a i w.2 w.1 (f w))) (0,z) := by
  have he (r : Hol J) :
      ContDiffAt ℝ ∞ (fun w : ℝ × ℂ =>
        l (splitCoeff (r.val i w.2) ((barStar P r).val i w.2) (f w))) (0,z) := by
    simp only [splitCoeff,map_add,map_smul,smul_eq_mul]
    exact (hf.mul ((r.property.2.1 i z hz l).comp (f := Prod.snd) _ contDiffAt_snd)).add
      ((Complex.conjCLE.contDiff.contDiffAt.comp _ hf).mul
        (((barStar P r).property.2.1 i z hz l).comp (f := Prod.snd) _ contDiffAt_snd))
  simp only [field,map_add,map_smul,smul_eq_mul]
  exact (he ⟨_,q_form P⟩).add ((ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_fst).mul
    (he (symmetric P a)))

theorem density_smooth (P : HiggsData J) (a : OneForm J) (m : BeltramiRep j)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ContDiffAt ℝ 1 (density P a m i) (0,z) := by
  have hs (v : ℂ) : ContDiffAt ℝ ∞ (fun w : ℝ × ℂ =>
      structureAt ((w.1:ℂ) * higgsFactor * m.v i w.2) v) (0,z) := by
    let b := fun w : ℝ × ℂ => (w.1:ℂ) * higgsFactor * m.v i w.2
    have hb : ContDiffAt ℝ ∞ b (0,z) :=
      ((ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_fst).mul contDiffAt_const).mul
        ((m.smooth i z hz).comp (f := Prod.snd) _ contDiffAt_snd)
    exact (structure_smooth (b (0,z)) v (by simp [b])).comp
      (f := fun w => (b w,v)) (0,z) (hb.prodMk contDiffAt_const)
  have h (v u : ℂ) : ContDiffAt ℝ ∞
      (fun w : ℝ × ℂ => kill (field P a i w.2 w.1 v) (rotated P a m i w.2 w.1 u)) (0,z) := by
    rw [show (fun w : ℝ × ℂ => kill (field P a i w.2 w.1 v) (rotated P a m i w.2 w.1 u)) = _
      from funext fun w => killing_expansion _ _]
    apply ContDiffAt.sum
    intro n _
    exact (field_smooth P a i z hz (fun _ => v) contDiffAt_const ((Module.finBasis ℂ L).coord n)).mul
      (field_smooth P a i z hz _ (hs u) (LieModule.traceForm ℂ L L ((Module.finBasis ℂ L) n)))
  exact ((Complex.reCLM.contDiff.contDiffAt).comp (0,z)
    ((contDiffAt_const (c := (-2:ℂ))).mul ((h 1 I).sub (h I 1)))).of_le (by simp)

theorem differential [T2Space X] [CompactSpace X] (C : HitchinConnection P D)
    (M N : Partition j) (a : OneForm J) (m : BeltramiRep j) :
    HasDerivAt (energy P M a m)
      (productDifferential C N (baseEquiv j (classOf m),(exactForms P).mkQ a)) 0 := by
  rw [productDifferential_independent C N M,productDifferential_form]
  exact M.germDeriv (density_smooth P a m) (density_rate C a m)

theorem at_zero (P : HiggsData J) (M : Partition j) (a : OneForm J) (m : BeltramiRep j) :
    energy P M a m 0 = 2 * M.integral (fun i z => normCross P (center P) (center P) i z) := by
  rw [← M.integral_scale]
  apply M.congr_density
  intro i z _
  change wedgeDensity (fun v => field P a i z 0 v) (fun v => rotated P a m i z 0 v) = _
  simp only [rotated,field,ofReal_zero,zero_mul,structure_zero,zero_smul,add_zero]
  exact wedge_center P i z

theorem equals_center [CompactSpace X] [T2Space X] (P : HiggsData J) (M N : Partition j)
    (a : OneForm J) (m : BeltramiRep j) (w : semiharmonicTriples P) :
    energy P M a m 0 = chartEnergy P N (coefficient w 0) (curve w 0) := by
  rw [chartEnergy_independent P N M, at_zero, ← M.integral_scale]
  apply M.congr_density
  intro i z _
  simp [chartDensity,det,curve,scaleBeltrami,coefficient]

end FixedEnergy

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
