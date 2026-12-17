import ComplexFiberBundle.Geometry.Energy.HiggsCoframeEnergy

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

theorem cross_symm (C : HitchinConnection P D) (a b : Hol J) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) : normCross P a b i z = normCross P b a i z := by
  have h := congrArg Complex.re (real_killing C i z hz (a.val i z) (P.dag i z (b.val i z)))
  rw [dag_square,conj_re] at h
  exact h.symm.trans (congrArg Complex.re
    (LieModule.traceForm_comm ℂ L L (P.dag i z (a.val i z)) (b.val i z)))

theorem expand_norm (C : HitchinConnection P D) (w : semiharmonicTriples P)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (t : ℝ) :
    normCross P (coefficient w t) (coefficient w t) i z =
      normCross P (center P) (center P) i z + 2*t*normCross P (center P) w.val.2.2 i z +
       t*t*normCross P w.val.2.2 w.val.2.2 i z := by
  have eq := cross_symm C w.val.2.2 (center P) i z hz
  simp only [coefficient,normCross,Submodule.coe_add,Submodule.coe_smul,Pi.add_apply,
    Pi.smul_apply,kill,map_add,map_smulₛₗ,conj_ofReal,LinearMap.add_apply,
    LinearMap.smul_apply,RingHom.id_apply,smul_eq_mul,add_re,mul_re,ofReal_re,ofReal_im,
    zero_mul,sub_zero] at eq ⊢
  rw [eq]
  ring

theorem expand_area (C : HitchinConnection P D) (w : semiharmonicTriples P)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (t : ℝ) :
    chartDensity P (coefficient w t) (curve w t) i z =
      2 * (1 - t*t*normSq (higgsFactor * (curvePart w).v i z)) *
      (normCross P (center P) (center P) i z + 2*t*normCross P (center P) w.val.2.2 i z +
      t*t*normCross P w.val.2.2 w.val.2.2 i z) := by
  rw [chartDensity,expand_norm C _ _ _ hz]
  have he : ((curve w t).v i z) = t * (higgsFactor * (curvePart w).v i z) :=
    mul_assoc _ _ _
  rw [det,he,map_mul,Complex.normSq_ofReal]

theorem area_smooth (C : HitchinConnection P D) (w : semiharmonicTriples P)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℂ => chartDensity P (coefficient w p.1) (curve w p.1) i p.2)
      (0,z) := by
  have h (a b : Hol J) : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => normCross P a b i p.2) (0,z) :=
    (normCross_smooth P a b i z hz).comp (f := Prod.snd) (0,z) contDiffAt_snd
  have hm : ContDiffAt ℝ ∞
      (fun p : ℝ × ℂ => det ((curve w p.1).v i p.2)) (0,z) :=
    det_smooth.contDiffAt.comp _
      (((ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_fst).mul contDiffAt_const).mul
        (((curvePart w).smooth i z hz).comp _ contDiffAt_snd))
  have ht : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ =>
      2 * det ((curve w p.1).v i p.2) * (normCross P (center P) (center P) i p.2 +
        2*p.1*normCross P (center P) w.val.2.2 i p.2 +
        p.1*p.1*normCross P w.val.2.2 w.val.2.2 i p.2)) (0,z) :=
    (contDiffAt_const.mul hm).mul (((h _ _).add
      ((contDiffAt_const.mul contDiffAt_fst).mul (h _ _))).add
      ((contDiffAt_fst.mul contDiffAt_fst).mul (h _ _)))
  apply (ht.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.preimage_mem_nhds ((j.e i).open_target.mem_nhds hz)] with p hp
  rw [chartDensity,expand_norm C _ i _ hp]

theorem area_hasDeriv (C : HitchinConnection P D) (w : semiharmonicTriples P)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    HasDerivAt (fun t : ℝ => chartDensity P (coefficient w t) (curve w t) i z)
      (normSlope P w.val.2.2 i z) 0 := by
  simp_rw [expand_area C _ _ _ hz]
  have h := hasDerivAt_id' (0 : ℝ)
  have d := (((h.mul h).mul_const (normSq (higgsFactor * (curvePart w).v i z))).const_sub 1).const_mul 2
  have p := (((h.const_mul 2).mul_const (normCross P (center P) w.val.2.2 i z)).const_add
    (normCross P (center P) (center P) i z)).add
      ((h.mul h).mul_const (normCross P w.val.2.2 w.val.2.2 i z))
  apply (d.mul p).congr_deriv
  simp [normSlope,normCross,center]
  ring

/-- A representative of every semiharmonic class gives an honest
conformal and Higgs deformation in the *ambient configuration space*.
Its first-order connection solves the linearized Hitchin equations.
No extension to nonlinear solutions is used. -/
theorem ambient_deformation [T2Space X] [CompactSpace X] (C : HitchinConnection P D)
    (w : semiharmonicTriples P) :
    (∀ᶠ t : ℝ in 𝓝 0, small (curve w t) ∧
      ∀ i z, z ∈ (j.e i).target → ∀ v, let e := structureAt ((curve w t).v i z)
        e (e v) = -v ∧ higgs (coefficient w t) (curve w t) i z (e v) =
          I • higgs (coefficient w t) (curve w t) i z v) ∧
    (∀ i z v, HasDerivAt (fun t => structureAt ((curve w t).v i z) v)
      ((curvePart w).v i z * conj v) 0) ∧
    (∀ i z v, MetricJet.Rate (fun t => higgs (coefficient w t) (curve w t) i z v)
      (splitCoeff (w.val.2.2.val i z) (beltramiHiggs P (curvePart w) i z) v)) ∧
    FirstVariation w (velocity w) ∧
    ∀ M : Partition j, HasDerivAt (fun t => chartEnergy P M (coefficient w t) (curve w t))
      (quotientSlope C M (tangentClass C w)) 0 := by
  refine ⟨?_,fun _ _ _ => structure_speed _ _,higgs_speed w,fixed_first w,?_⟩
  · filter_upwards [small_near (curvePart w)] with t ht
    exact ⟨ht,fun i z hz v => ⟨square (ht i z hz) v,higgs_type _ _ ht i z hz v⟩⟩
  intro M
  rw [quotientSlope_class]
  exact M.germDeriv (f := fun i p => chartDensity P (coefficient w p.1) (curve w p.1) i p.2)
    (area_smooth C w) (area_hasDeriv C w)

end BeltramiEnergy

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
