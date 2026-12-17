import ComplexFiberBundle.Geometry.Energy.MarkingProduct
import ComplexFiberBundle.Geometry.Energy.EnergyProduct
import ComplexFiberBundle.Geometry.Energy.GaugeEnergyCharts
import ComplexFiberBundle.Geometry.Energy.MarkedSemiharmonicEnergy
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

open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
variable {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace Y] {n : ℕ} {g : GroupFrame G L n} {Q : Principal g j Y}
  {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}
  [T2Space X] [CompactSpace X]

namespace ProductVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Nonempty X] (F : Family E j) (C : HitchinConnection P D)

variable {Z Y' : Type*} [TopologicalSpace Z] [TopologicalSpace Y']
  {σ : Z ≃ₜ X} {Q' : Principal g (remarked j σ) Y'}
  {P' : HiggsData Q'.adjoint}

/-- A finite change of marking on the principal bundle. -/
structure Over (Q : Principal g j Y) (σ : Z ≃ₜ X)
    (Q' : Principal g (remarked j σ) Y') where
  e : Y' ≃ₜ Y
  base_eq : ∀ p, Q.π (e p) = σ (Q'.π p)
  equivariant : ∀ p b, e (Q'.act p b) = Q.act (e p) b

def factor (U : Over Q σ Q') (i : ι) (z : ℂ) : G :=
  Q.tr i (U.e (Q'.s i (σ.symm ((j.e i).symm z))))

/-- The pullback of the conformal structure, compact reduction and
Higgs coefficient in the pulled-back coframe. This identification only
uses the fields that enter the norm. The connection is immaterial. -/
def PullsFields (s : Point F C) (U : Over Q σ Q') (S : GaugeEnergy.Config Q')
    (P' : HiggsData Q'.adjoint) : Prop :=
  ∀ i z, z ∈ (j.e i).target →
    S.b.v i z = (beltrami F s.x).v i z ∧
    S.a.val i z = g.Ad (factor U i z)⁻¹ ((Parametric.field F C s).val i z) ∧
    ∀ v, P'.dag i z (g.Ad (factor U i z)⁻¹ v) =
      g.Ad (factor U i z)⁻¹ ((alter P s.K).dag i z v)

omit [T2Space X] [CompactSpace X] in
theorem density_pull (s : Point F C) {U : Over Q σ Q'} {S : GaugeEnergy.Config Q'}
    (h : PullsFields F C s U S P') (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    chartDensity P' S.a S.b i z =
      chartDensity (alter P s.K) (Parametric.field F C s) (beltrami F s.x) i z := by
  obtain ⟨hb,ha,hd⟩ := h i z hz
  rw [chartDensity,chartDensity,hb,normCross,normCross,ha,hd]
  let r := (factor U i z)⁻¹
  exact congrArg (fun t : ℂ => 2 * det ((beltrami F s.x).v i z) * t.re)
    (killing_transport (g.aut r) (g.Ad_bracket r) _ _)

variable [T2Space Z] [CompactSpace Z]

theorem gauge_pull (M : Partition j) (s : Point F C) {U : Over Q σ Q'}
    {S : GaugeEnergy.Config Q'} (h : PullsFields F C s U S P') :
    GaugeEnergy.squaredNorm P' (GaugeEnergy.point P' S) = envelope F C M s.x := by
  rw [GaugeEnergy.squaredNorm_point P' (remarkedPartition σ M),chartEnergy,
    remarked_integral,← physical_extension F C M M s]
  exact M.congr_density (density_pull F C s h)

theorem solution_pull (M : Partition j) (x : GaugeEnergy.Solution P') (s : Point F C)
    {U : Over Q σ Q'} {S : GaugeEnergy.Config Q'} (h : PullsFields F C s U S P')
    (hx : GaugeEnergy.point P' S = x.val) :
    GaugeEnergy.energy P' x = envelope F C M s.x := by
  rw [GaugeEnergy.energy,← hx]
  exact gauge_pull F C M s h

/-- Every local reading of the marked solution classes has the same full
partial Fréchet derivative. Neither the gauges nor the reductions are
required to vary continuously with the base parameter. -/
theorem solution_rate (M N : Partition j) (x : E → GaugeEnergy.Solution P')
    (hx : ∀ᶠ y in 𝓝 (0:E), ∃ (s : Point F C) (U : Over Q σ Q')
      (S : GaugeEnergy.Config Q'), s.x = y ∧ PullsFields F C s U S P' ∧
        GaugeEnergy.point P' S = (x y).val) :
    HasFDerivAt (fun y => GaugeEnergy.energy P' (x y)) (fderiv ℝ (envelope F C M) 0) 0 ∧
    ∀ (u : E) (m : BeltramiRep j), classOf m = classOf (direction F u) →
      fderiv ℝ (fun y => GaugeEnergy.energy P' (x y)) 0 u = 2 * beltramiInner P N m ∧
      2 * beltramiInner P N m =
        4 * (phiMu Q (classOf m) (Quot.mk _ (reference (centralPair Q P)))).re := by
  have hd : HasFDerivAt (fun y => GaugeEnergy.energy P' (x y))
      (fderiv ℝ (envelope F C M) 0) 0 := by
    apply (envelope_jet F C M).differentiableAt.hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [hx] with y hy
    obtain ⟨s,U,S,hs,h,hx⟩ := hy
    rw [solution_pull F C M (x y) s h hx,hs]
  refine ⟨hd,?_⟩
  intro u m hm
  rw [hd.fderiv,envelope_rate,← hm]
  have hh := (principalVariation Q C M N m).2
  exact ⟨hh.symm,hh⟩

end ProductVariation
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
