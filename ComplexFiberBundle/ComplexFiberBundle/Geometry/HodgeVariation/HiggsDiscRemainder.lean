import ComplexFiberBundle.Geometry.HodgeVariation.QuadraticDiscBound
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
namespace ComplexFiberBundle.Geometry.HodgeVariation.QuadraticControl
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

open LieAlgebra
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

variable {G L : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
  {Y : Type*} [TopologicalSpace Y] {C : GroupFrame G L n} {P : Principal C j Y}

/-- The Killing form transported to the chosen Lie algebra coordinates.
No invariant norm on the Lie algebra is needed. -/
def coordKilling (C : GroupFrame G L n) :
    (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) →L[ℂ] ℂ :=
  let e := C.B.equivFun.symm.toLinearMap
  let B := (killingForm ℂ L).compl₁₂ e e
  (LinearMap.toContinuousLinearMap.toLinearMap.comp B).toContinuousLinearMap

lemma coordKilling_bound (C : GroupFrame G L n) (v w : L) :
    ‖killingForm ℂ L v w‖ ≤ ‖coordKilling C‖ * ‖C.B.equivFun v‖ * ‖C.B.equivFun w‖ := by
  have h := (coordKilling C).le_opNorm₂ (C.B.equivFun v) (C.B.equivFun w)
  change ‖killingForm ℂ L (C.B.equivFun.symm (C.B.equivFun v))
    (C.B.equivFun.symm (C.B.equivFun w))‖ ≤ _ at h
  simpa only [LinearEquiv.symm_apply_apply] using h

private lemma quadratic_remainder (p d b a : L) :
    killingForm ℂ L (p+d) (p+d) - killingForm ℂ L p p - 2 * killingForm ℂ L b p =
      killingForm ℂ L d d + 2 * killingForm ℂ L (d-b-⁅p,a⁆) p := by
  have h : killingForm ℂ L p d = killingForm ℂ L d p := killingSwap p d
  simp only [map_add,LinearMap.add_apply,map_sub,LinearMap.sub_apply,h,killing_bracket]
  ring

/-- L² norm in the actual coefficient frame of the principal bundle. -/
def discNorm (C : GroupFrame G L n) (D : Set ℂ) (f : ℂ → L) : ℝ :=
  Real.sqrt (∫ z in D, ‖C.B.equivFun (f z)‖ ^ 2)

def coordFn (C : GroupFrame G L n) (f : ℂ → L) (z : ℂ) := C.B.equivFun (f z)

lemma coordFn_sub (C : GroupFrame G L n) (f g : ℂ → L) :
    coordFn C (f - g) = coordFn C f - coordFn C g := by
  funext z
  exact C.B.equivFun.map_sub (f z) (g z)

lemma smooth_coeff_cont (S : CurveSolution P) (i : ι) :
    ContinuousOn (coordFn C (S.phi i)) (j.e i).target := by
  apply continuousOn_pi.mpr
  intro k z hz
  have h := S.solves ((j.e i).symm z) i ((j.e i).map_target hz)
  rw [(j.e i).right_inv hz] at h
  let ℓ := (LinearMap.proj k : (Fin n → ℂ) →ₗ[ℂ] ℂ).comp C.B.equivFun.toLinearMap
  obtain ⟨D,hD,_⟩ := h ℓ
  exact hD.continuousAt.continuousWithinAt

lemma scalar_square_integrable {D : Set ℂ} (hc : IsCompact D)
    {f : ℂ → Fin n → ℂ} (h : ContinuousOn f D) :
    MemLp (fun z => ‖f z‖) 2 (volume.restrict D) :=
  (memLp_two_iff_integrable_sq (h.norm.aestronglyMeasurable hc.measurableSet)).mpr
    ((h.norm.pow 2).integrableOn_compact hc)

lemma coeff_holder (C : GroupFrame G L n) (D : Set ℂ) (f g : ℂ → L)
    (hf : MemLp (fun z => ‖coordFn C f z‖) 2 (volume.restrict D))
    (hg : MemLp (fun z => ‖coordFn C g z‖) 2 (volume.restrict D)) :
    (∫ z in D, ‖coordFn C f z‖ * ‖coordFn C g z‖) ≤ discNorm C D f * discNorm C D g := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=volume.restrict D)
    (f:=fun z => ‖coordFn C f z‖) (g:=fun z => ‖coordFn C g z‖)
    Real.HolderConjugate.two_two (ae_of_all _ (fun z => norm_nonneg _))
    (ae_of_all _ (fun z => norm_nonneg _)) (by simpa using hf) (by simpa using hg)
  simpa only [discNorm,coordFn,Real.sqrt_eq_rpow,Real.rpow_two] using h

variable [CompactSpace X] [T2Space X] [PreconnectedSpace X]

omit [PreconnectedSpace X] in
theorem quotient_remainder (ξ : RealTangent j) (H : FixedPair P)
    (S : CurveSolution P) (u : cycles (asField H)) :
    4 * (phiMu P ξ (Quot.mk _ S) - phiMu P ξ (Quot.mk _ (reference H)) -
        omegaB H (thetaClass H ξ) ((gauges (asField H)).mkQ u)) =
      functional ξ (h2 S - h2 (reference H) - (2:ℂ) • mixed H ((gauges (asField H)).mkQ u)) := by
  rw [phiMu_mk,phiMu_mk,(hamiltonianHiggsVectorField.{0,_,_,_,_,_} ξ H).1,
    differential_eq,map_sub,map_sub,map_smul,smul_eq_mul]
  ring

def errorAlong (H : FixedPair P) (i : ι) (u : cycles (asField H))
    (δ a : ℂ → L) (z : ℂ) := δ z - u.val.2 i z - ⁅H.phi i z, a z⁆

omit [CompactSpace X] [T2Space X] [PreconnectedSpace X] in
lemma pointwise_remainder (H : FixedPair P) (S : CurveSolution P) (i : ι)
    (u : cycles (asField H)) (a : ℂ → L) (z : ℂ) :
    let δ := S.phi i - H.phi i
    let r := errorAlong H i u δ a
    let Q := h2 S - h2 (reference H) - (2:ℂ) • mixed H ((gauges (asField H)).mkQ u)
    ‖Q.val i z‖ ≤ ‖coordKilling C‖ *
      (‖coordFn C δ z‖ ^ 2 + 2 * (‖coordFn C r z‖ * ‖coordFn C (H.phi i) z‖)) := by
  intro δ r Q
  have he : Q.val i z = killingForm ℂ L (δ z) (δ z) +
       2 * killingForm ℂ L (r z) (H.phi i z) := by
    change killingForm ℂ L (S.phi i z) (S.phi i z) -
      killingForm ℂ L (H.phi i z) (H.phi i z) -
        (2:ℂ) • (mixed H ((gauges (asField H)).mkQ u)).val i z = _
    rw [mixed_mk,smul_eq_mul]
    have hh := quadratic_remainder (H.phi i z) (δ z) (u.val.2 i z) (a z)
    rwa [show H.phi i z + δ z = S.phi i z by simp [δ]] at hh
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_ofNat]
  apply (add_le_add (coordKilling_bound C (δ z) (δ z))
    (mul_le_mul_of_nonneg_left (coordKilling_bound C (r z) (H.phi i z))
      (show (0:ℝ) ≤ 2 from by norm_num))).trans_eq
  simp only [coordFn]
  ring

/-- A quantitative bound valid for all solutions and all cocycles. The
choice of correction a is arbitrary. Its only analytic condition is
that the resulting coefficient error be square integrable. -/
theorem hamiltonian_disc_bound (ξ : RealTangent j) (H : FixedPair P)
    (i : ι) (x : ℂ) (b : ℝ) (hb : 0 < b) (hD : closedBall x b ⊆ (j.e i).target) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : CurveSolution P) (u : cycles (asField H)) (a : ℂ → L),
      let D := closedBall x b
      let δ := S.phi i - H.phi i
      let r := errorAlong H i u δ a
      MemLp (fun z => ‖coordFn C r z‖) 2 (volume.restrict D) →
      ‖4 * (phiMu P ξ (Quot.mk _ S) - phiMu P ξ (Quot.mk _ (reference H)) -
        omegaB H (thetaClass H ξ) ((gauges (asField H)).mkQ u))‖ ≤
          K * (discNorm C D δ ^ 2 + 2 * (discNorm C D r * discNorm C D (H.phi i))) := by
  obtain ⟨B,hB,ht⟩ := functional_disk_bound ξ i x b hb hD
  refine ⟨B * ‖coordKilling C‖,mul_nonneg hB (coordKilling C).opNorm_nonneg,?_⟩
  intro S u a D δ r hr
  let Q := h2 S - h2 (reference H) - (2:ℂ) • mixed H ((gauges (asField H)).mkQ u)
  have hc : ContinuousOn (coordFn C (H.phi i)) D :=
    (smooth_coeff_cont (reference H) i).mono hD
  have hd : ContinuousOn (coordFn C δ) D := by
    rw [show δ = S.phi i - H.phi i from rfl,coordFn_sub]
    exact ((smooth_coeff_cont S i).mono hD).sub hc
  have hK : IsCompact D := isCompact_closedBall x b
  have hp := scalar_square_integrable hK hc
  have hd₂ := (scalar_square_integrable hK hd).integrable_sq
  have hprod : Integrable (fun z => ‖coordFn C r z‖ * ‖coordFn C (H.phi i) z‖)
      (volume.restrict D) := hr.integrable_mul hp
  have hi : Integrable (fun z => ‖Q.val i z‖) (volume.restrict D) :=
    (show ContinuousOn (Q.val i) D from fun z hz =>
      (Q.property.2.1 _ _ (hD hz)).continuousAt.continuousWithinAt).norm.integrableOn_compact hK
  rw [quotient_remainder,mul_assoc B]
  apply (ht Q).trans
  apply mul_le_mul_of_nonneg_left _ hB
  apply (integral_mono hi ((hd₂.add (hprod.const_mul 2)).const_mul ‖coordKilling C‖)
    (fun z => pointwise_remainder H S i u a z)).trans
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add hd₂ (hprod.const_mul 2),integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (coordKilling C).opNorm_nonneg
  have he : discNorm C D δ ^ 2 = ∫ z in D, ‖coordFn C δ z‖ ^ 2 := by
    exact Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))
  rw [he]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (coeff_holder C D r (H.phi i) hr hp) (by norm_num))

/-- All measured discrepancies after a pointwise infinitesimal change
of gauge. The gauge correction need not admit any global extension. -/
def gaugeErrors (H : FixedPair P) (i : ι) (u : cycles (asField H))
    (D : Set ℂ) (δ : ℂ → L) : Set ℝ :=
  {r | ∃ a : ℂ → L,
    MemLp (fun z => ‖coordFn C (errorAlong H i u δ a) z‖) 2 (volume.restrict D) ∧
    r = discNorm C D (errorAlong H i u δ a)}

omit [CompactSpace X] [T2Space X] [PreconnectedSpace X] in
theorem gaugeErrors_nonempty (H : FixedPair P) (i : ι) (u : cycles (asField H))
    (D : Set ℂ) (hD : IsCompact D) (hi : D ⊆ (j.e i).target)
    (S : CurveSolution P) :
    (gaugeErrors H i u D (S.phi i - H.phi i)).Nonempty := by
  have hv : ContinuousOn (coordFn C (u.val.2 i)) D := by
    apply continuousOn_pi.mpr
    intro k z hz
    let ℓ := (LinearMap.proj k : (Fin n → ℂ) →ₗ[ℂ] ℂ).comp C.B.equivFun.toLinearMap
    obtain ⟨_,h,_⟩ := u.property.2.2 i z (hi hz) ℓ
    exact h.continuousAt.continuousWithinAt
  refine ⟨_,0,?_,rfl⟩
  have he : errorAlong H i u (S.phi i - H.phi i) 0 = S.phi i - H.phi i - u.val.2 i := by
    funext z
    simp [errorAlong]
  rw [he,coordFn_sub,coordFn_sub]
  exact scalar_square_integrable hD (((smooth_coeff_cont S i).mono hi).sub
    ((smooth_coeff_cont (reference H) i).mono hi) |>.sub hv)

private lemma affine_sInf {B : Set ℝ} (hne : B.Nonempty)
    (x y p : ℝ) (hp : 0 ≤ p) (h : ∀ b ∈ B, x ≤ y + p * b) :
    x ≤ y + p * sInf B := by
  rcases hp.eq_or_lt with h0 | hpos
  · obtain ⟨b,hb⟩ := hne
    simpa [← h0] using h b hb
  have ht : (x-y)/p ≤ sInf B := by
    apply le_csInf hne
    intro b hb
    exact (div_le_iff₀ hpos).mpr (by linarith [h b hb])
  have := (div_le_iff₀ hpos).mp ht
  linarith

/-- The Hamiltonian remainder on the actual quotient, controlled on
a single arbitrarily small disc. The bound does not require a smoothly
varying choice of solutions, nor any regularity of a moduli atlas. -/
theorem hamiltonian_remainder (ξ : RealTangent j) (H : FixedPair P)
    (i : ι) (x : ℂ) (b : ℝ) (hb : 0 < b) (hD : closedBall x b ⊆ (j.e i).target) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : CurveSolution P) (u : cycles (asField H)),
      let D := closedBall x b
      let δ := S.phi i - H.phi i
      let R := gaugeErrors H i u D δ
      R.Nonempty ∧ 0 ≤ sInf R ∧
      ‖4 * (phiMu P ξ (Quot.mk _ S) - phiMu P ξ (Quot.mk _ (reference H)) -
        omegaB H (thetaClass H ξ) ((gauges (asField H)).mkQ u))‖ ≤
          K * (discNorm C D δ ^ 2 + 2 * (sInf R * discNorm C D (H.phi i))) := by
  obtain ⟨K,hK,hbnd⟩ := hamiltonian_disc_bound ξ H i x b hb hD
  refine ⟨K,hK,?_⟩
  intro S u D δ R
  have hne : R.Nonempty := gaugeErrors_nonempty H i u D (isCompact_closedBall _ _) hD S
  have hp : ∀ b ∈ R, 0 ≤ b := by
    rintro _ ⟨a,_,rfl⟩
    exact Real.sqrt_nonneg _
  refine ⟨hne,le_csInf hne hp,?_⟩
  have hf : 0 ≤ discNorm C D (H.phi i) := Real.sqrt_nonneg _
  rw [mul_add K,show K * (2 * (sInf R * discNorm C D (H.phi i))) =
    (K * 2 * discNorm C D (H.phi i)) * sInf R by ring]
  apply affine_sInf hne _ _ _ (by positivity)
  rintro _ ⟨a,ha,rfl⟩
  apply (hbnd S u a ha).trans_eq
  ring

end ComplexFiberBundle.Geometry.HodgeVariation.QuadraticControl
end
