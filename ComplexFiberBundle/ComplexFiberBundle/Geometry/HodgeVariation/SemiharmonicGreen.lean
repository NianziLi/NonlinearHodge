import ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative

/-!
Li–Sheng, proof of Proposition 6.25; Collier–Toulisse–Wentworth
§4.9 and §5.2.2. The compact-curve energy argument in the very same
adjoint frames as the semiharmonic deformation complex.
-/

noncomputable section
open Complex LieAlgebra
open scoped ContDiff ComplexConjugate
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

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}


abbrev Sec (J : AdjointFrames j L) := ↥(forms J (fun _ => 1))
abbrev Bar (J : AdjointFrames j L) := ↥(forms J star)
abbrev Hol (J : AdjointFrames j L) := ↥(forms J id)
abbrev Table (ι L : Type*) := ι → ℂ → L
def dagger (P : HiggsData J) (u : Table ι L) : Table ι L :=
  fun i z => P.dag i z (u i z)

theorem dag_bracket (P : HiggsData J) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) (u v : L) :
    P.dag i z ⁅u,v⁆ = ⁅P.dag i z v,P.dag i z u⁆ := by
  rw [← reductionAtlas_adj,(reductionAtlas P).adj_bracket i z hz,
    reductionAtlas_adj,reductionAtlas_adj, lie_skew]

private lemma smoothCoordinates (e : L ≃ₗ[ℂ] Column n) (u : ℂ → L) (z : ℂ)
    (h : ∀ l : L →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun w => l (u w)) z) :
    ContDiffAt ℝ ∞ (fun w => e (u w)) z := by
  apply contDiffAt_pi.mpr
  intro k
  let π : Column n →ₗ[ℂ] ℂ := LinearMap.proj k
  exact h (π.comp e.toLinearMap)
private lemma scalarValue {f : ℂ → ℂ} {z d : ℂ} (h : ScalarBar f z d) :
    (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + I * fderiv ℝ f z I) = d := by
  obtain ⟨D, hD, hI⟩ := h
  rw [hD.fderiv, hI, ← mul_assoc I I, Complex.I_mul_I]
  ring

private lemma covBar_of_DbarAt (R : RealFormAtlas J) (f : ℂ → L) (z : ℂ)
    (d : L) (hs : ContDiffAt ℝ ∞ (fun w => R.frame (f w)) z)
    (h : DbarAt f z d) : R.covBar f z = d := by
  apply R.frame.injective
  unfold RealFormAtlas.covBar
  rw [LinearEquiv.apply_symm_apply]
  funext k
  let F : ℂ → Column R.rank := fun w => R.frame (f w)
  let π : Column R.rank →ₗ[ℂ] ℂ := LinearMap.proj k
  let ev : Column R.rank →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (π.restrictScalars ℝ)
  have hf : DifferentiableAt ℝ F z := hs.differentiableAt (by simp)
  have he : HasFDerivAt (fun w => F w k) (ev.comp (fderiv ℝ F z)) z :=
    ev.hasFDerivAt.comp z hf.hasFDerivAt
  have ht : ScalarBar (fun w => F w k) z (R.frame d k) :=
    h (π.comp R.frame.toLinearMap)
  have hv := scalarValue ht
  rw [he.fderiv] at hv
  exact hv

lemma coordinateForm (R : RealFormAtlas J) (r : ℂ → ℂ)
    (v : forms J r) : R.Form r v.val := by
  refine ⟨v.property.1, ?_, v.property.2.2⟩
  intro i z hz
  exact smoothCoordinates R.frame (v.val i) z (v.property.2.1 i z hz)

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
private theorem barTimes {f g : ℂ → ℂ} {z a b : ℂ}
    (hf : ScalarBar f z a) (hg : ScalarBar g z b) :
    ScalarBar (fun w => f w * g w) z (a * g z + f z * b) := by
  obtain ⟨A, hA, eA⟩ := hf
  obtain ⟨B, hB, eB⟩ := hg
  refine ⟨_, hA.mul hB, ?_⟩
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, eA, eB]
  ring

theorem barTimesVector {f : ℂ → ℂ} {g : ℂ → L} {z a : ℂ} {b : L}
    (hf : ScalarBar f z a) (hg : DbarAt g z b) :
    DbarAt (fun w => f w • g w) z (a • g z + f z • b) := by
  intro l
  change ScalarBar (fun w => l (f w • g w)) z (l (a • g z + f z • b))
  simp only [map_add, map_smul, smul_eq_mul]
  exact barTimes hf (hg l)

theorem barMinus {f g : ℂ → L} {z : ℂ} {a b : L}
    (hf : DbarAt f z a) (hg : DbarAt g z b) :
    DbarAt (fun w => f w - g w) z (a - b) := by
  have h : DbarAt (fun w => f w + (-1 : ℂ) • g w) z
      (a + (-1 : ℂ) • b) := DbarAt.add hf (DbarAt.scale hg (-1))
  simpa only [neg_one_smul, sub_eq_add_neg] using h
theorem dbarUnique (P : HiggsData J) {f : ℂ → L} {z : ℂ} {a b : L}
    (ha : DbarAt f z a) (hb : DbarAt f z b) : a = b := by
  apply P.reduction.pair.injective
  apply LinearMap.ext
  intro y
  rw [P.reduction.symmetric a y, P.reduction.symmetric b y]
  exact (scalarValue (ha (P.reduction.pair y))).symm.trans
    (scalarValue (hb (P.reduction.pair y)))

theorem dag_mem (P : HiggsData J) {r r' : ℂ → ℂ} (u : forms J r)
    (hh : ∀ a, star (r a) = r' a) : dagger P u.val ∈ forms J r' := by
  let R := reductionAtlas P
  refine ⟨?_,?_,?_⟩
  · intro i z hz
    simp only [dagger,u.property.1 i z hz,map_zero]
  · intro i z hz l
    have h := (coordinateForm R r u).2.1 i z hz
    have ha : ContDiffAt ℝ ∞ (fun w => R.frame (dagger P u.val i w)) z := by
      have e : (fun w => R.frame (dagger P u.val i w)) =
          fun w => -(R.rho i w (R.frame (u.val i w))) := by
        funext w
        rw [dagger,← reductionAtlas_adj]
        simp only [R,RealFormAtlas.adj,RealFormAtlas.sigma,inFiber,
          map_neg,LinearEquiv.apply_symm_apply]
      rw [e]
      exact ((R.smooth i z hz).clm_apply h).neg
    exact (scalarTest R (dagger P u.val i) z ha l).1
  · intro i k x hi hk
    rw [dagger,dagger,u.property.2.2 i k x hi hk,map_smulₛₗ,
      dag_glue P i k x hi hk,show starRingEnd ℂ (r (j.jac i k x)) =
        r' (j.jac i k x) from hh _]

def asSec (P : HiggsData J) (s : Sec J) : GaugeSection (reductionAtlas P) := by
  refine ⟨s.val,s.property.1,(coordinateForm _ _ s).2.1,?_⟩
  intro i k x hi hk
  simpa only [one_smul] using s.property.2.2 i k x hi hk

def energyForm (P : HiggsData J) (s : Sec J) (p : Hol J) : ScalarOneForm j where
  coeff i z := (reductionPairing P).form (s.val i z) (p.val i z)
  off i z hz := by rw [s.property.1 i z hz,map_zero,LinearMap.zero_apply]
  smooth i z hz := (pairing_rule (reductionPairing P) (s.val i) (p.val i) z
    ((asSec P s).property.2.1 i z hz)
    ((coordinateForm (reductionAtlas P) id p).2.1 i z hz)).1
  glue := by
    intro i k x hi hk
    have h : s.val i (j.e i x) = J.g i k x (s.val k (j.e k x)) :=
      (asSec P s).property.2.2 i k x hi hk
    rw [h,p.property.2.2 i k x hi hk,map_smul,smul_eq_mul,
      (reductionPairing P).transition i k x hi hk]
    rfl

/-- Compact-curve Green lemma. A section s with
∂̄p = −[q,[q,s]*], p = (∂̄s)* has D″s = 0. -/
theorem energy [T2Space X] [CompactSpace X] (P : HiggsData J)
    (s : Sec J) (p : Hol J) (b : Table ι L)
    (h : ∀ i z, z ∈ (j.e i).target →
      DbarAt (s.val i) z (b i z) ∧
      p.val i z = P.dag i z (b i z) ∧
      DbarAt (p.val i) z (-⁅higgsPart P i z, P.dag i z ⁅higgsPart P i z,s.val i z⁆⁆)) :
    ∀ i z, z ∈ (j.e i).target → b i z = 0 ∧ ⁅higgsPart P i z,s.val i z⁆ = 0 := by
  let R := reductionAtlas P
  let k := reductionPairing P
  let η := energyForm P s p
  have he (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
      0 ≤ η.divergence i z ∧ (η.divergence i z = 0 →
        b i z = 0 ∧ ⁅higgsPart P i z,s.val i z⁆ = 0) := by
    obtain ⟨hs,hp,hd⟩ := h i z hz
    let u := ⁅higgsPart P i z,s.val i z⁆
    have sreg : ContDiffAt ℝ ∞ (fun w => R.frame (s.val i w)) z := (asSec P s).property.2.1 i z hz
    have preg := (coordinateForm R id p).2.1 i z hz
    have hz1 : η.divergence i z = k.square i z (b i z) + k.square i z u := by
      change (dbar (fun w => k.form (s.val i w) (p.val i w)) z).re = _
      rw [(pairing_rule k (s.val i) (p.val i) z sreg preg).2, covBar_of_DbarAt R (s.val i) z _ sreg hs,
        covBar_of_DbarAt R (p.val i) z _ preg hd,hp,map_neg,← k.invariant (higgsPart P i z) (s.val i z) (P.dag i z u)]
      simp only [CompactPairing.square,u,R,reductionAtlas_adj,add_re]
    rw [hz1]
    obtain ⟨h1,e1⟩ := square_properties k i z hz (b i z)
    obtain ⟨h2,e2⟩ := square_properties k i z hz u
    refine ⟨add_nonneg h1 h2,fun h0 => ?_⟩
    exact ⟨e1 (le_antisymm ((le_add_of_nonneg_right h2).trans h0.le) h1),
      e2 (le_antisymm ((le_add_of_nonneg_left h1).trans h0.le) h2)⟩
  intro i z hz
  exact (he i z hz).2 (η.divergence_eq_zero (fun l w hw => (he l w hw).1) i z hz)

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
