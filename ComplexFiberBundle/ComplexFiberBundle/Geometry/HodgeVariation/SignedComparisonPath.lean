import ComplexFiberBundle.Geometry.HodgeVariation.RawHodgeComparison

noncomputable section
open Complex LieAlgebra Filter
open scoped ContDiff Topology ComplexConjugate

namespace ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.RawHodgeComparison

set_option maxHeartbeats 2400000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] {J : AdjointFrames j L}
  {R : RealFormAtlas J} {Φ : HiggsField J}

/-- Simultaneous change from the minus to the plus marked comparison. -/
def opposite (Φ : HiggsField J) : HiggsField J where
  a i z := -Φ.a i z
  off i z h := by rw [Φ.off i z h,neg_zero]
  hol i z h l := by simpa only [map_neg] using! (Φ.hol i z h l).neg
  glue i k x hi hk := by rw [Φ.glue i k x hi hk,map_neg,smul_neg]

theorem scaled_opposite (Φ : HiggsField J) (i : ι) (z : ℂ) :
    (scaledHiggs (opposite Φ)).a i z = -(scaledHiggs Φ).a i z := smul_neg _ _

theorem adj_negative (R : RealFormAtlas J) (i : ι) (z : ℂ) (a : L) :
    R.adj i z (-a) = -R.adj i z a := by
  simp only [RealFormAtlas.adj,RealFormAtlas.sigma,inFiber,map_neg]

/-- On vertical harmonic pairs the sign change negates just the
second coefficient. -/
def flip (u : HarmonicPair R Φ) : HarmonicPair R (opposite Φ) := by
  refine ⟨(u.val.1,fun i z => (-1:ℂ) • u.val.2 i z),u.property.1,
    smul_form (-1) u.property.2.1,?_⟩
  intro i z hz
  obtain ⟨h₁,h₂⟩ := u.property.2.2 i z hz
  unfold doubleOne primeOne at *
  dsimp only
  have hbar := covBar_smul (-1) u.property.2.1 i z hz
  rw [hbar,scaled_opposite,adj_negative,neg_one_smul,neg_one_smul,
    neg_lie,neg_lie,lie_neg,neg_neg,h₂]
  exact ⟨sub_eq_zero.mpr (congrArg Neg.neg (sub_eq_zero.mp h₁)),rfl⟩

/-- Compact conjugation takes the whole fixed-reduction connection
path of F₋ to that of F₊. In particular its constant and linear terms
agree for these two comparisons. -/
theorem path_sign (u : HarmonicPair R Φ) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) (t : ℝ) :
    compact R i z (comparisonPath (rescale factor u) i z t) =
      comparisonPath (rescale factor (flip u)) i z t := by
  have h (b : L) : R.rho i z (R.frame b) = -R.frame (R.adj i z b) := by
    rw [frame_adj,neg_neg]
  simp only [compact,comparisonPath,rescale,flip,
    scaled_opposite,neg_one_smul,smul_neg,h,adj_add,adj_negative,R.adj_adj i z hz,
    sub_eq_add_neg,map_add,map_neg,neg_neg]
  apply Prod.ext <;> dsimp only <;> abel

theorem derivative_sign (u : HarmonicPair R Φ) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) :
    dSigmaH u i z = dH (flip u) i z := by
  have h := hasDerivAt_compact_path u i z hz
  exact (h.congr_of_eventuallyEq (Eventually.of_forall fun t =>
    (path_sign u i z hz t).symm)).deriv.symm

end ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
end