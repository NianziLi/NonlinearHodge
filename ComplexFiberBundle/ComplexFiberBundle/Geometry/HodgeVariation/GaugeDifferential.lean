import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange

noncomputable section
open Complex LieAlgebra Filter Set MeasureTheory
open scoped ContDiff ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} (P : HiggsData J)

def sectionDbarMap (P : HiggsData J) : Sec J →ₗ[ℂ] Bar J where
  toFun s := (dbarSection s).choose
  map_add' s t := by
    apply Subtype.ext
    funext i z
    by_cases hz : z ∈ (j.e i).target
    · exact dbarUnique P ((dbarSection (s+t)).choose_spec i z hz)
        (((dbarSection s).choose_spec i z hz).add ((dbarSection t).choose_spec i z hz))
    · exact ((dbarSection (s+t)).choose.property.1 i z hz).trans
        (((dbarSection s).choose + (dbarSection t).choose).property.1 i z hz).symm
  map_smul' a s := by
    apply Subtype.ext
    funext i z
    by_cases hz : z ∈ (j.e i).target
    · exact dbarUnique P ((dbarSection (a • s)).choose_spec i z hz)
        (((dbarSection s).choose_spec i z hz).scale a)
    · exact ((dbarSection (a • s)).choose.property.1 i z hz).trans
        ((a • (dbarSection s).choose).property.1 i z hz).symm

def gaugeBracket : Sec J →ₗ[ℂ] Hol J where
  toFun s := -⟨_,mixedBracket s ⟨_,q_form P⟩⟩
  map_add' s t := by
    apply Subtype.ext
    funext i z
    change -⁅s.val i z + t.val i z,higgsPart P i z⁆ = -⁅s.val i z,_⁆ + -⁅t.val i z,_⁆
    rw [add_lie,neg_add]
  map_smul' a s := by
    apply Subtype.ext
    funext i z
    change -⁅a • s.val i z,higgsPart P i z⁆ = a • (-⁅s.val i z,higgsPart P i z⁆)
    rw [smul_lie,smul_neg]

def gaugeD (P : HiggsData J) : Sec J →ₗ[ℂ] Bar J × Hol J :=
  (sectionDbarMap P).prod (gaugeBracket P)

theorem gaugeD_bar (s : Sec J) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    DbarAt (s.val i) z ((gaugeD P s).1.val i z) := by
  exact (dbarSection s).choose_spec i z hz

theorem gaugeD_bracket (s : Sec J) (i : ι) (z : ℂ) :
    (gaugeD P s).2.val i z = ⁅higgsPart P i z,s.val i z⁆ := by
  change -⁅s.val i z,higgsPart P i z⁆ = _
  exact lie_skew _ _

def gaugeDensity (u v : Bar J × Hol J) (i : ι) (z : ℂ) : ℝ :=
  (P.reduction.pair (u.1.val i z) (P.dag i z (v.1.val i z)) +
   P.reduction.pair (u.2.val i z) (P.dag i z (v.2.val i z))).re

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end