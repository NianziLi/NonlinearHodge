import ComplexFiberBundle.Geometry.HodgeVariation.HiggsDiscRemainder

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

/-- The cost of comparing a point of the solution quotient with
a tangent class. All representatives of both classes are allowed. -/
def discrepancies (H : FixedPair P) (i : ι) (D : Set ℂ)
    (q : SolutionClass P) (v : Vertical H) : Set ℝ :=
  {b | ∃ (S : CurveSolution P) (u : cycles (asField H)),
    Quot.mk _ S = q ∧ (gauges (asField H)).mkQ u = v ∧
    ∃ r ∈ gaugeErrors H i u D (S.phi i - H.phi i),
      b = discNorm C D (S.phi i - H.phi i) ^ 2 + r}

def discrepancy (H : FixedPair P) (i : ι) (D : Set ℂ)
    (q : SolutionClass P) (v : Vertical H) : ℝ :=
  sInf (discrepancies H i D q v)

omit [CompactSpace X] [T2Space X] [PreconnectedSpace X] in
lemma discrepancies_nonempty (H : FixedPair P) (i : ι) (D : Set ℂ)
    (hD : IsCompact D) (hi : D ⊆ (j.e i).target)
    (q : SolutionClass P) (v : Vertical H) :
    (discrepancies H i D q v).Nonempty := by
  obtain ⟨u,hu⟩ := (gauges (asField H)).mkQ_surjective v
  induction q using Quot.inductionOn with
  | _ S =>
    obtain ⟨b,hb⟩ := gaugeErrors_nonempty H i u D hD hi S
    exact ⟨_,S,u,rfl,hu,b,hb,rfl⟩

omit [CompactSpace X] [T2Space X] [PreconnectedSpace X] in
lemma discrepancies_nonneg (H : FixedPair P) (i : ι) (D : Set ℂ)
    (q : SolutionClass P) (v : Vertical H) :
    ∀ b ∈ discrepancies H i D q v, 0 ≤ b := by
  rintro b ⟨S,u,_,_,r,⟨a,_,rfl⟩,rfl⟩
  exact add_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)

private lemma mul_inf_bound {B : Set ℝ} (hne : B.Nonempty)
    (x p : ℝ) (hp : 0 < p) (h : ∀ b ∈ B, x ≤ p * b) :
    x ≤ p * sInf B := by
  rw [mul_comm,← div_le_iff₀ hp]
  exact le_csInf hne (fun b hb => (div_le_iff₀ hp).mpr (by simpa [mul_comm] using h b hb))

/-- A representative-independent remainder bound. The infimum is
taken simultaneously over the two quotients and the pointwise gauges. -/
theorem quotient_discrepancy_bound (ξ : RealTangent j) (H : FixedPair P)
    (i : ι) (x : ℂ) (b : ℝ) (hb : 0 < b) (hD : closedBall x b ⊆ (j.e i).target) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : SolutionClass P) (v : Vertical H),
      let D := closedBall x b
      0 ≤ discrepancy H i D q v ∧
      ‖phiMu P ξ q - phiMu P ξ (Quot.mk _ (reference H)) - omegaB H (thetaClass H ξ) v‖ ≤
        K * discrepancy H i D q v := by
  obtain ⟨B,hB,ht⟩ := hamiltonian_disc_bound ξ H i x b hb hD
  let D := closedBall x b
  let F := discNorm C D (H.phi i)
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  let K := (B+1) * (1+2*F)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro q v
  have hn := discrepancies_nonempty H i D (isCompact_closedBall _ _) hD q v
  refine ⟨le_csInf hn (discrepancies_nonneg H i D q v),mul_inf_bound hn _ _ hK ?_⟩
  rintro c ⟨S,u,rfl,rfl,r,⟨a,ha,rfl⟩,rfl⟩
  let d := discNorm C D (S.phi i - H.phi i) ^ 2
  let e := discNorm C D (errorAlong H i u (S.phi i - H.phi i) a)
  have hd : 0 ≤ d := sq_nonneg _
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have hr := ht S u a ha
  rw [norm_mul,Complex.norm_ofNat] at hr
  apply le_trans _ (hr.trans _)
  · exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
  change B * (d + 2 * (e * F)) ≤ (B+1) * (1+2*F) * (d+e)
  rw [mul_assoc (B+1)]
  apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
  nlinarith [mul_nonneg hF hd]

/-- Criterion for the ordinary Fréchet differential on a coordinate
domain. No curve of lifts and no section of the gauge quotient is used. -/
theorem hasFDerivAt_of_discrepancy (ξ : RealTangent j) (H : FixedPair P)
    (i : ι) (x : ℂ) (b : ℝ) (hb : 0 < b) (hD : closedBall x b ⊆ (j.e i).target)
    (q : E → SolutionClass P) (τ : E →ₗ[ℝ] Vertical H)
    (h0 : q 0 = Quot.mk _ (reference H))
    (h : (fun t => discrepancy H i (closedBall x b) (q t) (τ t)) =o[𝓝 0] fun t => t) :
    HasFDerivAt (fun t => phiMu P ξ (q t))
      (((omegaB H (thetaClass H ξ)).restrictScalars ℝ).comp τ).toContinuousLinearMap 0 := by
  obtain ⟨K,_,hK⟩ := quotient_discrepancy_bound ξ H i x b hb hD
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply IsBigO.trans_isLittleO _ h
  refine IsBigO.of_bound K (Eventually.of_forall ?_)
  intro t
  rw [zero_add,h0,Real.norm_eq_abs,abs_of_nonneg (hK (q t) (τ t)).1]
  exact (hK (q t) (τ t)).2

end ComplexFiberBundle.Geometry.HodgeVariation.QuadraticControl
end
