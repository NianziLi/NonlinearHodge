import ComplexFiberBundle.Geometry.HodgeVariation.QuotientDiscrepancy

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


open Asymptotics
variable [CompactSpace X] [T2Space X] [PreconnectedSpace X]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma continuousRestriction_bound (C : GroupFrame G L n)
    {D : Set ℂ} [CompactSpace D] (hD : IsCompact D)
    (p : ℂ → L) (f : ContinuousMap D (Fin n → ℂ))
    (h : ∀ z : D, coordFn C p z = f z) :
    MemLp (fun z => ‖coordFn C p z‖) 2 (volume.restrict D) ∧
    discNorm C D p ≤ Real.sqrt (volume.real D) * ‖f‖ := by
  have hc : ContinuousOn (coordFn C p) D := by
    rw [continuousOn_iff_continuous_domRestrict]
    rw [show D.domRestrict (coordFn C p) = f from funext h]
    exact f.continuous
  refine ⟨scalar_square_integrable hD hc,?_⟩
  have hi : (∫ z in D, ‖coordFn C p z‖ ^ 2) ≤ ∫ _z in D, ‖f‖ ^ 2 := by
    refine setIntegral_mono_on ((hc.norm.pow 2).integrableOn_compact hD)
      (integrableOn_const hD.measure_lt_top.ne) hD.measurableSet ?_
    intro z hz
    have he : coordFn C p z = f ⟨z,hz⟩ := h ⟨z,hz⟩
    rw [he]
    exact pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm _) 2
  rw [setIntegral_const,smul_eq_mul] at hi
  have hh := Real.sqrt_le_sqrt hi
  rw [Real.sqrt_mul measureReal_nonneg,Real.sqrt_sq (norm_nonneg _)] at hh
  exact hh

omit [CompactSpace X] [T2Space X] [PreconnectedSpace X] in
lemma discrepancy_local_bound (H : FixedPair P) (i : ι) {D : Set ℂ} [CompactSpace D]
    (hc : IsCompact D) (S : CurveSolution P) (u : cycles (asField H)) (a : ℂ → L)
    (f g : ContinuousMap D (Fin n → ℂ))
    (hf : ∀ z : D, coordFn C (S.phi i - H.phi i) z = f z)
    (hg : ∀ z : D, C.B.equivFun (u.val.2 i z + ⁅H.phi i z,a z⁆) = g z) :
    discrepancy H i D (Quot.mk _ S) ((gauges (asField H)).mkQ u) ≤
      (Real.sqrt (volume.real D) * ‖f‖)^2 + Real.sqrt (volume.real D) * ‖f-g‖ := by
  let δ := S.phi i - H.phi i
  have he : ∀ z : D, coordFn C (errorAlong H i u δ a) z = (f-g) z := by
    intro z
    change C.B.equivFun (δ z - u.val.2 i z - ⁅H.phi i z,a z⁆) = f z - g z
    rw [← hf,← hg,sub_sub, map_sub]
    rfl
  obtain ⟨hr,hb⟩ := continuousRestriction_bound C hc _ _ he
  have hf' := (continuousRestriction_bound C hc _ _ hf).2
  let v := (gauges (asField H)).mkQ u
  have hbd : BddBelow (discrepancies H i D (Quot.mk _ S) v) :=
    ⟨0,fun b hb => discrepancies_nonneg H i D _ _ b hb⟩
  apply (csInf_le hbd ⟨S,u,rfl,rfl,_,⟨a,hr,rfl⟩,rfl⟩).trans
  exact add_le_add (pow_le_pow_left₀ (Real.sqrt_nonneg _) hf' 2) hb

/- A coefficient of a representative on just one closed disc suffices.
Only its derivative at the base point is required. Changes in the
infinitesimal frame may be arbitrary and may depend on the direction. -/
omit [CompactSpace X] [T2Space X] [PreconnectedSpace X] [FiniteDimensional ℝ E] in
theorem discrepancy_of_local_coeff (H : FixedPair P)
    (i : ι) {D : Set ℂ} [CompactSpace D] (hc : IsCompact D) (hi : D ⊆ (j.e i).target)
    (q : E → SolutionClass P) (τ : E →ₗ[ℝ] Vertical H)
    (f : E → ContinuousMap D (Fin n → ℂ)) (d : E →L[ℝ] ContinuousMap D (Fin n → ℂ))
    (hf : HasFDerivAt f d 0)
    (hH : ∀ z : D, coordFn C (H.phi i) z = f 0 z)
    (hs : ∀ᶠ t in 𝓝 0, ∃ S : CurveSolution P,
      Quot.mk _ S = q t ∧ ∀ z : D, coordFn C (S.phi i) z = f t z)
    (ht : ∀ t, ∃ (u : cycles (asField H)) (a : ℂ → L),
      (gauges (asField H)).mkQ u = τ t ∧
      ∀ z : D, C.B.equivFun (u.val.2 i z + ⁅H.phi i z,a z⁆) = d t z) :
    (fun t => discrepancy H i D (q t) (τ t)) =o[𝓝 0] fun t => t := by
  let A := Real.sqrt (volume.real D)
  have h1 : (fun t => f t - f 0) =O[𝓝 0] fun t => t := by
    simpa only [sub_zero] using hf.isBigO_sub
  have h2 : (fun t => f t - f 0 - d t) =o[𝓝 0] fun t => t := by
    simpa only [sub_zero] using hasFDerivAt_iff_isLittleO.mp hf
  have h3 := ((h1.norm_left.norm_right.const_mul_left A).pow 2).trans_isLittleO
    (isLittleO_norm_pow_id (by norm_num))
  have h4 := h3.add (h2.norm_left.const_mul_left A)
  apply IsBigO.trans_isLittleO _ h4
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hs] with t ht'
  obtain ⟨S,hq,hS⟩ := ht'
  obtain ⟨u,a,hτ,ha⟩ := ht t
  have hd : ∀ z : D, coordFn C (S.phi i - H.phi i) z = (f t - f 0) z := by
    intro z
    rw [coordFn_sub]
    change coordFn C (S.phi i) z - coordFn C (H.phi i) z = _
    rw [hS,hH]
    rfl
  have hn : 0 ≤ discrepancy H i D (q t) (τ t) :=
    le_csInf (discrepancies_nonempty H i D hc hi _ _) (discrepancies_nonneg H i D _ _)
  rw [Real.norm_eq_abs,abs_of_nonneg hn,one_mul,← hq,← hτ]
  exact (discrepancy_local_bound H i hc S u a _ _ hd ha).trans (le_abs_self _)

/-- The Hamiltonian formula from arbitrary quotient coordinates for
which the Higgs coefficient on one disc has the indicated first jet.
No derivative of the Dolbeault operator in this family is required. -/
theorem hasFDerivAt_of_local_coeff (ξ : RealTangent j) (H : FixedPair P)
    (i : ι) (x : ℂ) (b : ℝ) (hb : 0 < b) (hD : closedBall x b ⊆ (j.e i).target)
    (q : E → SolutionClass P) (τ : E →ₗ[ℝ] Vertical H)
    (h0 : q 0 = Quot.mk _ (reference H))
    (f : E → ContinuousMap (closedBall x b) (Fin n → ℂ))
    (d : E →L[ℝ] ContinuousMap (closedBall x b) (Fin n → ℂ))
    (hf : HasFDerivAt f d 0)
    (hH : ∀ z : closedBall x b, coordFn C (H.phi i) z = f 0 z)
    (hs : ∀ᶠ t in 𝓝 0, ∃ S : CurveSolution P,
      Quot.mk _ S = q t ∧ ∀ z : closedBall x b, coordFn C (S.phi i) z = f t z)
    (ht : ∀ t, ∃ (u : cycles (asField H)) (a : ℂ → L),
      (gauges (asField H)).mkQ u = τ t ∧
      ∀ z : closedBall x b, C.B.equivFun (u.val.2 i z + ⁅H.phi i z,a z⁆) = d t z) :
    HasFDerivAt (fun t => phiMu P ξ (q t))
      (((omegaB H (thetaClass H ξ)).restrictScalars ℝ).comp τ).toContinuousLinearMap 0 :=
  hasFDerivAt_of_discrepancy ξ H i x b hb hD q τ h0
    (discrepancy_of_local_coeff H i (isCompact_closedBall x b) hD q τ f d hf hH hs ht)

end ComplexFiberBundle.Geometry.HodgeVariation.QuadraticControl
end
