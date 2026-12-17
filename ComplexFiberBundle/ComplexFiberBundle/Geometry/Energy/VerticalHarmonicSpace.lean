import ComplexFiberBundle.Geometry.HodgeVariation.JointModuliDolbeaultDifference

noncomputable section

open Complex LieAlgebra MeasureTheory Filter
open scoped ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison

namespace ComplexFiberBundle.Geometry.Energy.VerticalHarmonic
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} (P : HiggsData J)

-- Extract the scalar Dolbeault equations of both components from the
-- componentwise derivatives of a harmonic representative.
section
omit [FiniteDimensional ℂ L]
private lemma scalarTest (R : RealFormAtlas J) (f : ℂ → L) (z : ℂ)
    (hs : ContDiffAt ℝ ∞ (fun w => R.frame (f w)) z) (l : L →ₗ[ℂ] ℂ) :
    ContDiffAt ℝ ∞ (fun w => l (f w)) z ∧
      ScalarBar (fun w => l (f w)) z (l (R.covBar f z)) := by
  let F : ℂ → Column R.rank := fun w => R.frame (f w)
  let ev : Column R.rank →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap ((l.comp R.frame.symm.toLinearMap).restrictScalars ℝ)
  let A := ev.comp (fderiv ℝ F z)
  have hf : DifferentiableAt ℝ F z := hs.differentiableAt (by simp)
  have he : (fun w => l (f w)) = (fun w => ev (F w)) := by
    funext w
    change l (f w) = l (R.frame.symm (R.frame (f w)))
    rw [LinearEquiv.symm_apply_apply]
  have hd : l (R.covBar f z) = (2 : ℂ)⁻¹ * (A 1 + I * A I) := by
    change l (R.frame.symm ((2 : ℂ)⁻¹ •
      (fderiv ℝ F z 1 + I • fderiv ℝ F z I))) =
      (2 : ℂ)⁻¹ * (l (R.frame.symm (fderiv ℝ F z 1)) +
        I * l (R.frame.symm (fderiv ℝ F z I)))
    simp only [map_smul, map_add, smul_eq_mul]
  rw [he]
  refine ⟨?_, A, ?_, ?_⟩
  · exact ev.contDiff.contDiffAt.comp z hs
  · exact ev.hasFDerivAt.comp z hf.hasFDerivAt
  · rw [hd]
    trans (-(I * I) * A I)
    · rw [Complex.I_mul_I, neg_neg, one_mul]
    · ring

private lemma DbarAt_of_covBar (R : RealFormAtlas J) (f : ℂ → L) (z : ℂ)
    (d : L) (hs : ContDiffAt ℝ ∞ (fun w => R.frame (f w)) z)
    (h : R.covBar f z = d) : DbarAt f z d := by
  rw [← h]
  intro l
  exact (scalarTest R f z hs l).2

private lemma scalarForm (R : RealFormAtlas J) (r : ℂ → ℂ)
    (v : ι → ℂ → L) (h : R.Form r v) : v ∈ forms J r := by
  refine ⟨h.1, ?_, h.2.2⟩
  intro i z hz l
  exact (scalarTest R (v i) z (h.2.1 i z hz) l).1
end

private theorem harmonic_eqns (u : Pair P) :
    u.val ∈ cycles P.H ∧ ∀ i z, z ∈ (j.e i).target →
      ChernAt P i (u.val.1 i) z ⁅compactAdjoint P i z (higgsPart P i z),u.val.2 i z⁆ := by
  let R := reductionAtlas P
  obtain ⟨hb,hp,he⟩ := u.property
  refine ⟨⟨scalarForm R star _ hb,scalarForm R id _ hp,?_⟩,?_⟩
  · intro i z hz
    have h := sub_eq_zero.mp (he i z hz).1
    change ⁅((2:ℂ) * I)⁻¹ • P.H.a i z,u.val.1 i z⁆ = R.covBar (u.val.2 i) z at h
    rw [smul_lie,← one_div] at h
    exact DbarAt_of_covBar R _ z _ (hp.2.1 i z hz) h.symm
  · intro i z hz
    have ht : R.Form (RingHom.id ℂ) (R.twist 1 u.val.1) :=
      R.form_twist (t := starRingEnd ℂ) (t' := RingHom.id ℂ)
        1 hb (fun c => star_star c)
    have h : R.covZ i (u.val.1 i) z = ⁅R.adj i z (higgsPart P i z),u.val.2 i z⁆ :=
      by
        have hv := sub_eq_zero.mp (he i z hz).2
        simpa only [R,scaledHiggs,higgsPart,higgsFactor,one_div] using hv
    have hd := DbarAt_of_covBar R (R.twist 1 u.val.1 i) z _
      (ht.2.1 i z hz) (R.covBar_twist 1 hb i z hz)
    rw [h,one_smul] at hd
    change DbarAt (fun w => (1:ℂ) • R.adj i w (u.val.1 i w)) z _ at hd
    unfold ChernAt
    simpa only [R,one_smul,reductionAtlas_adj,
      dag_in_reduction] using hd

private theorem harmonic_of_eqns (w : Fields ι L) (hw : w ∈ cycles P.H)
    (he : ∀ i z, z ∈ (j.e i).target →
      ChernAt P i (w.1 i) z ⁅compactAdjoint P i z (higgsPart P i z),w.2 i z⁆) :
    VerticalHarmonic (reductionAtlas P) P.H w.1 w.2 :=
  verticalHarmonic_of_harmonicPair P ⟨w.1,hw.1⟩ ⟨w.2,hw.2.1⟩ ⟨hw,he⟩

/-- The harmonic representatives of the vertical tangent, with the
same two equations as the pair in the marked Dolbeault calculation. -/
def space : Submodule ℂ (Fields ι L) where
  carrier := {w | VerticalHarmonic (reductionAtlas P) P.H w.1 w.2}
  zero_mem' := by
    refine harmonic_of_eqns P 0 (cycles P.H).zero_mem ?_
    intro i z hz
    change ChernAt P i (fun _ => (0:L)) z ⁅_,(0:L)⁆
    rw [lie_zero]
    unfold ChernAt
    simp only [map_zero]
    exact DbarAt.zero z
  add_mem' := by
    intro u v hu hv
    obtain ⟨cu,du⟩ := harmonic_eqns P ⟨u,hu⟩
    obtain ⟨cv,dv⟩ := harmonic_eqns P ⟨v,hv⟩
    refine harmonic_of_eqns P _ ((cycles P.H).add_mem cu cv) ?_
    intro i z hz
    change ChernAt P i (fun w => u.1 i w + v.1 i w) z ⁅_,u.2 i z + v.2 i z⁆
    rw [lie_add]
    unfold ChernAt
    simp only [map_add]
    exact DbarAt.add (du i z hz) (dv i z hz)
  smul_mem' := by
    intro c u hu
    obtain ⟨cu,du⟩ := harmonic_eqns P ⟨u,hu⟩
    refine harmonic_of_eqns P _ ((cycles P.H).smul_mem c cu) ?_
    intro i z hz
    change ChernAt P i (fun w => c • u.1 i w) z ⁅_,c • u.2 i z⁆
    rw [lie_smul]
    exact ChernAt.scale (du i z hz) c

abbrev V := ↥(space P)

instance realModule : Module ℝ (V P) := Module.compHom (V P) (algebraMap ℝ ℂ)

def toCycle : V P →ₗ[ℂ] cycles P.H where
  toFun u := ⟨u.val,(harmonic_eqns P u).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def toClass : V P →ₗ[ℂ] VerticalDeformation P :=
  (gauges P.H).mkQ.comp (toCycle P)

theorem toClass_eq (u : V P) : toClass P u = dolClass P (ofPair u) :=
  (dolClass_of_pair P u (toCycle P u) rfl).symm

theorem toClass_injective [T2Space X] [CompactSpace X] : Function.Injective (toClass P) := by
  intro u v h
  rw [toClass_eq,toClass_eq] at h
  exact uniquePair (reductionPairing P) ((verticalEquiv P).symm.injective h)

def A : Module.End ℝ (V P) where
  toFun u := rotate u
  map_add' u v := by
    apply Subtype.ext
    apply Prod.ext
    · funext i z
      change I • (reductionAtlas P).adj i z (u.val.2 i z + v.val.2 i z) = _ + _
      rw [FiberRotationOnHarmonicClasses.adj_add,smul_add]
      rfl
    · funext i z
      change (-I) • (reductionAtlas P).adj i z (u.val.1 i z + v.val.1 i z) = _ + _
      rw [FiberRotationOnHarmonicClasses.adj_add,smul_add]
      rfl
  map_smul' r u := by
    apply Subtype.ext
    apply Prod.ext
    · funext i z
      change I • (reductionAtlas P).adj i z ((r:ℂ) • u.val.2 i z) =
        (r:ℂ) • (I • (reductionAtlas P).adj i z (u.val.2 i z))
      rw [reductionAtlas_adj,reductionAtlas_adj,map_smulₛₗ,conj_ofReal,smul_comm]
    · funext i z
      change (-I) • (reductionAtlas P).adj i z ((r:ℂ) • u.val.1 i z) =
        (r:ℂ) • ((-I) • (reductionAtlas P).adj i z (u.val.1 i z))
      rw [reductionAtlas_adj,reductionAtlas_adj,map_smulₛₗ,conj_ofReal,smul_comm]

def B : Module.End ℝ (V P) where
  toFun u := I • u
  map_add' _ _ := smul_add _ _ _
  map_smul' r u := smul_comm I (r:ℂ) u

def C : Module.End ℝ (V P) := (A P).comp (B P)

theorem A_apply (u : V P) (i : ι) (z : ℂ) :
    (A P u).val.1 i z = I • P.dag i z (u.val.2 i z) ∧
    (A P u).val.2 i z = (-I) • P.dag i z (u.val.1 i z) := by
  rw [← reductionAtlas_adj,← reductionAtlas_adj]
  exact ⟨rfl,rfl⟩

theorem B_apply (u : V P) : B P u = I • u := rfl

theorem C_apply (u : V P) (i : ι) (z : ℂ) :
    (C P u).val.1 i z = P.dag i z (u.val.2 i z) ∧
    (C P u).val.2 i z = -P.dag i z (u.val.1 i z) := by
  have h := A_apply P (B P u) i z
  change (C P u).val.1 i z = I • P.dag i z (I • u.val.2 i z) ∧
    (C P u).val.2 i z = (-I) • P.dag i z (I • u.val.1 i z) at h
  simpa only [map_smulₛₗ,conj_I,smul_smul,mul_neg,neg_mul,I_mul_I,neg_neg,
    one_smul,neg_one_smul] using h

theorem A_sq (u : V P) : A P (A P u) = -u := Subtype.ext (rotate_twice u)
theorem B_sq (u : V P) : B P (B P u) = -u := by
  rw [B_apply,B_apply,smul_smul,I_mul_I,neg_one_smul]
theorem AB (u : V P) : A P (B P u) = C P u := rfl
theorem BA (u : V P) : B P (A P u) = -C P u := by
  apply Subtype.ext
  apply Prod.ext
  · funext i z
    change I • (A P u).val.1 i z = -(C P u).val.1 i z
    rw [(A_apply P u i z).1,(C_apply P u i z).1,smul_smul,I_mul_I,neg_one_smul]
  · funext i z
    change I • (A P u).val.2 i z = -(C P u).val.2 i z
    rw [(A_apply P u i z).2,(C_apply P u i z).2,smul_smul,mul_neg,I_mul_I,neg_neg,one_smul,neg_neg]

theorem AC (u : V P) : A P (C P u) = -B P u := A_sq P (B P u)
theorem CB (u : V P) : C P (B P u) = -A P u := by
  rw [← AB,B_sq,map_neg]
theorem BC (u : V P) : B P (C P u) = A P u := by
  rw [← AB,BA,CB,neg_neg]
theorem CA (u : V P) : C P (A P u) = B P u := by
  rw [← AB,BA,map_neg,AC,neg_neg]
theorem C_sq (u : V P) : C P (C P u) = -u := by
  rw [← AB,BC,A_sq]

end ComplexFiberBundle.Geometry.Energy.VerticalHarmonic
end
