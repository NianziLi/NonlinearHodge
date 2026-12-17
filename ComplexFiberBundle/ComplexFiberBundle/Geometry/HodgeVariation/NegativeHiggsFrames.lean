import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalFramesEquality
import ComplexFiberBundle.Geometry.HodgeVariation.SignedHitchinMetric

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {P S E Z G ι κ η : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [Group G] [TopologicalSpace G] {A : Atlas P E S G ι} {j : CurveAtlas S κ}
    {H : Charts G Z η} {u : FixedTensor ι E Z}

/-- The same sections of the principal bundle give frames for the negated Higgs field. -/
def negative (U : FramedAtlas A j H u) : FramedAtlas A j H (Isom.rescale (-1) u) where
  σ := U.σ
  φ i z := -U.φ i z
  frame i z hz := by
    obtain ⟨⟨ht,hπ,hc,hs⟩,hπ'⟩ := U.frame i z hz
    refine ⟨⟨ht,hπ,hc,?_⟩,hπ'⟩
    intro k hk
    obtain ⟨hd,hf⟩ := hs k hk
    refine ⟨hd,fun v => ⟨(hf v).1,?_⟩⟩
    simp only [Isom.rescale,neg_one_smul,smul_neg]
    exact congrArg Neg.neg (hf v).2
  hol i z hz := (U.hol i z hz).neg
  glue := U.glue

omit [Group G] [TopologicalSpace G] in
theorem rescale_negative (a : ℂ) (u : FixedTensor ι E Z) :
    Isom.rescale a (Isom.rescale (-1) u) = Isom.rescale (-a) u := by
  simp only [Isom.rescale,smul_smul,mul_neg_one]

omit [Group G] in
theorem negative_table (U : FramedAtlas A j H u) (i : κ) (z : ℂ) :
    -(U.negative.table i z) = U.table i z := by
  by_cases hz : z ∈ (j.e i).target <;> simp [table,hz,negative]

section

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {J : AdjointFrames j L}

/-- Changing the sign of the Higgs field preserves the kernel of the
gauge differential. Its Dolbeault component is unchanged. -/
theorem opposite_kernel (p : HiggsData J)
    (h : ∀ s : Sec J, gaugeD p s = 0 → s = 0) :
    ∀ s : Sec J, gaugeD (oppositeData p) s = 0 → s = 0 := by
  intro s hs
  apply h s
  apply Prod.ext
  · have h₁ := congrArg Prod.fst hs
    exact h₁
  · apply Subtype.ext
    funext i z
    have he := gaugeD_bracket (oppositeData p) s i z
    rw [hs,higgs_negative,neg_lie] at he
    rw [gaugeD_bracket]
    exact neg_eq_zero.mp he.symm

end

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
