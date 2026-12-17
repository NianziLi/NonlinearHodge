import ComplexFiberBundle.Geometry.Hitchin.Variation.JointDeformation
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The fixed-curve holomorphic Higgs equation in a bounded model -/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry.HitchinSlice

variable {H K Y : Type*}
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- The holomorphic Higgs equation in affine fixed-curve coordinates
centered at a reference Higgs field. The first slot of the mixed
bracket is the Higgs field. Its normalization includes the factor in
CTW Lemma 4.9. -/
def fixedHiggsEquation (dbar : K →L[ℂ] Y) (bracket : K →L[ℂ] H →L[ℂ] Y) (φ : K)
    (p : H × K) : Y :=
  dbar (φ + p.2) + bracket (φ + p.2) p.1

/-- The two summands of the degree-one fixed-curve deformation operator. -/
def fixedHiggsLinearization (dbar : K →L[ℂ] Y) (bracket : K →L[ℂ] H →L[ℂ] Y) (φ : K) :
    H × K →L[ℂ] Y :=
  (bracket φ).coprod dbar

theorem fixedHiggsEquation_contDiff (dbar : K →L[ℂ] Y) (bracket : K →L[ℂ] H →L[ℂ] Y) (φ : K)
    {n : WithTop ℕ∞} : ContDiff ℂ n (fixedHiggsEquation dbar bracket φ) := by
  have h : ContDiff ℂ n (fun p : H × K => φ + p.2) := contDiff_const.add contDiff_snd
  exact (dbar.contDiff.comp h).add ((bracket.contDiff.comp h).clm_apply contDiff_fst)

/-- The product of both variations has derivative zero at the reference
point. The remaining terms give the fixed-curve case of CTW Lemma 4.9. -/
theorem fixedHiggsEquation_hasFDerivAt (dbar : K →L[ℂ] Y)
    (bracket : K →L[ℂ] H →L[ℂ] Y) (φ : K) :
    HasFDerivAt (fixedHiggsEquation dbar bracket φ) (fixedHiggsLinearization dbar bracket φ) 0 := by
  let P := ContinuousLinearMap.snd ℂ H K
  have h : HasFDerivAt (fun p : H × K => φ + p.2) P 0 :=
    (P.hasFDerivAt (x := 0)).const_add φ
  have hl := dbar.hasFDerivAt.comp (0 : H × K) h
  have hb := bracket.hasFDerivAt.comp (0 : H × K) h
  have hr := hb.clm_apply (hasFDerivAt_fst (𝕜 := ℂ) (p := (0 : H × K)))
  refine (hl.add hr).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro p
  change dbar p.2 + (bracket (φ + (0 : H × K).2) p.1 + bracket p.2 (0 : H × K).1) =
    bracket φ p.1 + dbar p.2
  simp [add_comm]

section Slice

variable {G E : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [CompleteSpace Y]
  (B : HilbertDeformation (𝕜 := ℂ) G E Y)

/-- The bounded affine equation supplies smoothness and the residual
derivative in the fixed-curve slice theorem. -/
theorem exists_fixedHiggs_solutionProduct
    (dbar : K →L[ℂ] Y) (bracket : K →L[ℂ] H →L[ℂ] Y) (φ : K)
    (holomorphic : dbar φ = 0)
    (coordinates : E ≃L[ℂ] H × K)
    (linearization : B.residual =
      (fixedHiggsLinearization dbar bracket φ).comp coordinates.toContinuousLinearMap)
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (act : G × E → E)
    (action_smooth : ContDiffAt ℂ n act 0)
    (action_derivative : HasFDerivAt act (B.gauge.coprod (ContinuousLinearMap.id ℂ E)) 0)
    (invariant : ∀ᶠ p : G × (B.Harmonic × B.Normal) in 𝓝 0,
      fixedHiggsEquation dbar bracket φ
        (coordinates (act (p.1, B.harmonicInclusion p.2.1 + (p.2.2 : E)))) = 0 ↔
      fixedHiggsEquation dbar bracket φ
        (coordinates (B.harmonicInclusion p.2.1 + (p.2.2 : E))) = 0)
    (identity : ∀ᶠ p : B.Harmonic × B.Normal in 𝓝 0,
      act (0, B.harmonicInclusion p.1 + (p.2 : E)) = B.harmonicInclusion p.1 + (p.2 : E)) :
    Nonempty (SolutionProduct n act (fun p => fixedHiggsEquation dbar bracket φ (coordinates p) = 0)
      0 B.harmonicInclusion) := by
  let preSlice := B.harmonicInclusion.coprod B.Normal.subtypeL
  let equations := fixedHiggsEquation dbar bracket φ ∘ coordinates
  have hEquations : ContDiff ℂ n equations :=
    (fixedHiggsEquation_contDiff dbar bracket φ).comp coordinates.contDiff
  have hOuter : HasFDerivAt (fixedHiggsEquation dbar bracket φ)
      (fixedHiggsLinearization dbar bracket φ) (coordinates (0 : E)) := by
    simpa only [map_zero] using fixedHiggsEquation_hasFDerivAt dbar bracket φ
  have hDerivative : HasFDerivAt equations B.residual 0 := by
    rw [linearization]
    exact hOuter.comp (0 : E) coordinates.toContinuousLinearMap.hasFDerivAt
  refine B.exists_solution_product_of_operators hn act preSlice equations
    0 (map_zero preSlice) ?_ hEquations.contDiffAt hDerivative
    preSlice.contDiff.contDiffAt preSlice.hasFDerivAt action_smooth action_derivative invariant identity
  simp [equations, fixedHiggsEquation, holomorphic]

end Slice

section Realization

open SemisimpleEnergy

variable {G E Z F T : Type*}
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup F] [Module ℂ F]
  [NormedAddCommGroup T] [NormedSpace ℂ T]
  {adj : H ≃ₛₗ[starRingEnd ℂ] K}

/-- The fixed-curve complex in the bounded equation model. Serre duality
gives surjectivity of the residual and the gauge estimate with a
compact remainder gives closed gauge range. -/
def fixedHiggsHilbertDeformation (D : GaugeDeformationComplex (Z := Z) (F := F) adj)
    (dbar : K →L[ℂ] Y) (bracket : K →L[ℂ] H →L[ℂ] Y) (φ : K) (gauge : G →L[ℂ] E)
    (gaugeCoordinates : G ≃ₗ[ℂ] Z) (coordinates : E ≃L[ℂ] H × K)
    (residualCoordinates : Y ≃ₗ[ℂ] F)
    (gauge_formula : ∀ u, coordinates (gauge u) = D.doubleZero (gaugeCoordinates u))
    (residual_formula : ∀ p, residualCoordinates (fixedHiggsLinearization dbar bracket φ p) =
      D.doubleOne p)
    (duality : (F ⧸ LinearMap.range D.doubleOne) ≃ₗ[ℂ] (LinearMap.ker D.doubleZero →ₗ[ℂ] ℂ))
    (remainder : G →L[ℂ] T) (compact : IsCompactOperator remainder) {c : NNReal}
    (estimate : ∀ u, ‖u‖ ≤ c * (‖gauge u‖ + ‖remainder u‖)) :
    HilbertDeformation (𝕜 := ℂ) G E Y := by
  let residual := (fixedHiggsLinearization dbar bracket φ).comp coordinates.toContinuousLinearMap
  have formula (u : E) : residualCoordinates (residual u) = D.doubleOne (coordinates u) :=
    residual_formula (coordinates u)
  have injective : Function.Injective gauge := by
    intro u v eq
    apply gaugeCoordinates.injective
    apply JointDeformation.fixedGauge_injective D
    rw [← gauge_formula u, ← gauge_formula v, eq]
  refine ⟨gauge, residual, ?_, injective, ?_, ?_⟩
  · intro u
    apply residualCoordinates.injective
    rw [formula, gauge_formula, D.double_sq, map_zero]
  · obtain ⟨_, lower⟩ := exists_lowerBound_of_compactRemainder gauge remainder injective compact estimate
    exact (gauge.antilipschitz_of_bound lower).isClosed_range gauge.uniformContinuous
  · intro y
    obtain ⟨p, hp⟩ := JointDeformation.fixedResidual_surjective_of_serre_duality D duality
      (residualCoordinates y)
    exact ⟨coordinates.symm p, residualCoordinates.injective (by
      rw [formula, coordinates.apply_symm_apply, hp])⟩

end Realization

end NonlinearHodge.PaperGeometry.HitchinSlice
