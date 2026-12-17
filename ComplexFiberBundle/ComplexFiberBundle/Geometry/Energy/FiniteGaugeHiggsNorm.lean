import ComplexFiberBundle.Geometry.Energy.HorizontalEnergyComparison
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section
open Complex LieAlgebra Filter MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate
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
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

namespace GaugeEnergy
open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open Horizontal
variable {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace Y] {n : ℕ} {g : GroupFrame G L n} {Q : Principal g j Y}
  {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}

/-- A real surface coframe, a compact connection, and a Higgs form.
The connection is stored by its (0,1) coefficient in the *central*
holomorphic frames. Its complementary coefficient is determined by the
fixed compact reduction. The Higgs coefficient uses the moving coframe. -/
structure Config (Q : Principal g j Y) where
  b : BeltramiRep j
  valid : small b
  c : Bar Q.adjoint
  a : Hol Q.adjoint

/-- Compact principal gauges preserve the dagger in each adjoint fiber. -/
def CompactGauge (P : HiggsData Q.adjoint) (u : FiniteGauge Q) : Prop :=
  ∀ i x, x ∈ (j.e i).source → ∀ v,
    P.dag i (j.e i x) (g.Ad (gaugeFactor Q u.e i x)⁻¹ v) =
    g.Ad (gaugeFactor Q u.e i x)⁻¹ (P.dag i (j.e i x) v)

/-- Pull back both the Higgs form and connection by the same actual
finite smooth principal gauge. In the original holomorphic frames
the inhomogeneous term is u⁻¹∂̄u. -/
def Identified (P : HiggsData Q.adjoint) (S T : Config Q) : Prop :=
  ∃ u : FiniteGauge Q, CompactGauge P u ∧ ∀ i x, x ∈ (j.e i).source →
    S.b.v i (j.e i x) = T.b.v i (j.e i x) ∧
    S.a.val i (j.e i x) = g.Ad (gaugeFactor Q u.e i x)⁻¹ (T.a.val i (j.e i x)) ∧
    DbarAt (fun z => g.B.equivFun.symm (gaugeChart Q u.e i x z)) (j.e i x)
      (S.c.val i (j.e i x) - g.Ad (gaugeFactor Q u.e i x)⁻¹ (T.c.val i (j.e i x)))

abbrev GaugeClass (P : HiggsData Q.adjoint) := Quot (Identified P)

def point (P : HiggsData Q.adjoint) (S : Config Q) : GaugeClass P :=
  Quot.mk _ S

theorem gauge_density (P : HiggsData Q.adjoint) {S T : Config Q} (h : Identified P S T)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    chartDensity P S.a S.b i z = chartDensity P T.a T.b i z := by
  obtain ⟨u,hu,h⟩ := h
  let x := (j.e i).symm z
  have hx := (j.e i).map_target hz
  have he : j.e i x = z := (j.e i).right_inv hz
  obtain ⟨hb,ha,_⟩ := h i x hx
  have hd := hu i x hx
  rw [he] at hb ha hd
  rw [chartDensity,chartDensity,hb,normCross,normCross,ha,hd]
  let r := (gaugeFactor Q u.e i x)⁻¹
  exact congrArg (fun q : ℂ => 2 * det (T.b.v i z) * q.re)
    (killing_transport (g.aut r) (g.Ad_bracket r) _ _)

theorem gauge_energy (P : HiggsData Q.adjoint) {S T : Config Q} (h : Identified P S T)
    (M : Partition j) :
    chartEnergy P M S.a S.b = chartEnergy P M T.a T.b :=
  M.congr_density (gauge_density P h)

variable [T2Space X] [CompactSpace X]

/-- The squared Higgs norm on the finite gauge quotient of real
configurations. It is defined before restricting to Hitchin solutions. -/
def squaredNorm (P : HiggsData Q.adjoint) : GaugeClass P → ℝ :=
  let M := Classical.choice (partition_exists j)
  Quot.lift (fun S => chartEnergy P M S.a S.b) (fun _ _ h => gauge_energy P h M)

theorem squaredNorm_point (P : HiggsData Q.adjoint) (M : Partition j) (S : Config Q) :
    squaredNorm P (point P S) = chartEnergy P M S.a S.b :=
  chartEnergy_independent P _ M _ _

theorem norm_wedge (P : HiggsData Q.adjoint) (M : Partition j) (S : Config Q) :
    squaredNorm P (point P S) =
      M.integral (fun i z => wedgeDensity (realField P S.a S.b i z)
        (fun v => realField P S.a S.b i z (structureAt (S.b.v i z) v))) := by
  rw [squaredNorm_point P M]
  exact M.congr_density (density_is_wedge P S.a S.b S.valid)

end GaugeEnergy

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
