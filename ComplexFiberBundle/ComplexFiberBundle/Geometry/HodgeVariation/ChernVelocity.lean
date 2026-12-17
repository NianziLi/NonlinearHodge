import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalAdjointFrames

noncomputable section
open Set Filter
open scoped ContDiff Topology ComplexConjugate
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S G κ η Z : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}
  {j : CurveAtlas S κ}

/-- Real directional components of the right logarithmic derivative in
the identity chart. -/
def rightVelocity (H : Charts G Z η) (e : η) (f : ℂ → G) (z d : ℂ) : Z :=
  fderiv ℝ (fun w => H.c e (f w * (f z)⁻¹)) z d

def rightOne (H : Charts G Z η) (e : η) (f : ℂ → G) (z : ℂ) : Z :=
  (2:ℂ)⁻¹ • (rightVelocity H e f z 1 - Complex.I • rightVelocity H e f z Complex.I)

def rightBar (H : Charts G Z η) (e : η) (f : ℂ → G) (z : ℂ) : Z :=
  (2:ℂ)⁻¹ • (rightVelocity H e f z 1 + Complex.I • rightVelocity H e f z Complex.I)

variable [LieRing Z] [LieAlgebra ℂ Z] [FiniteDimensional ℂ Z] {J : AdjointFrames j Z}

open scoped Classical

def chernCoefficient (P : HiggsData J) (H : Charts G Z η) (e : η) (c : κ → ℂ → G)
    (i : κ) (z : ℂ) : Z :=
  if z ∈ (j.e i).target then -rightOne H e (c i) z - P.dag i z (rightBar H e (c i) z)
  else 0

theorem chernCoefficient_on (P : HiggsData J) (H : Charts G Z η) (e : η)
    (c : κ → ℂ → G) (i : κ) (z : ℂ) (hz : z ∈ (j.e i).target) :
    chernCoefficient P H e c i z =
      -rightOne H e (c i) z - P.dag i z (rightBar H e (c i) z) :=
  ite_eq_left hz

theorem chernCoefficient_off (P : HiggsData J) (H : Charts G Z η) (e : η)
    (c : κ → ℂ → G) (i : κ) (z : ℂ) (hz : z ∉ (j.e i).target) :
    chernCoefficient P H e c i z = 0 :=
  ite_eq_right hz

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
