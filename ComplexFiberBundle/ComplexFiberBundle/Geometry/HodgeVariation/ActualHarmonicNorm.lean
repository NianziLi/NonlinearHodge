import ComplexFiberBundle.Geometry.HodgeVariation.HarmonicNormRegular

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
open ComplexFiberBundle.Geometry.Energy
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open ProductVariation

variable [T2Space X] [CompactSpace X] [ConnectedSpace X]
    {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
    {n : ℕ} {g₀ : GroupFrame G L n}
    {M W : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {Qw : W → Principal g₀ j Y}
    {Pw : ∀ w, HiggsData (Qw w).adjoint}
    {Dw : ∀ w, PrincipalJet (Qw w).adjoint}

/-- Choose an actual solution wherever one exists. No continuity of
this choice is used. -/
def harmonicPoint (F : Family M j) (c : ∀ w, HitchinConnection (Pw w) (Dw w))
    (w : W) (m : M) : Parametric.Point F (c w) :=
  choosePoint (F := F) (c := c) m w

variable {F : Family M j} {c : ∀ w, HitchinConnection (Pw w) (Dw w)}

/-- A local reading of the Higgs field and its compact adjoint in
the coframe of the marked surface. The gauge comparing the two
readings may depend arbitrarily on both variables and the chart. -/
def ReadsSolution (F : Family M j) (c : ∀ w, HitchinConnection (Pw w) (Dw w))
    (a b : M × W → ι → ℂ → L) (v : M × W) : Prop :=
  ∃ (h : admissible (F.m v.1) 1) (K : Choices (Pw v.2))
      (hK : IsHarmonic (c v.2) (F.m v.1) 1 h K),
    let p : Parametric.Point F (c v.2) := ⟨v.1,h,K,hK⟩
    ∀ i z, z ∈ (j.e i).target →
      ∃ R : L ≃ₗ[ℂ] L, (∀ u w, R ⁅u,w⁆ = ⁅R u,R w⁆) ∧
        a v i z = R ((field F (c v.2) p).val i z) ∧
        b v i z = R ((alter (Pw v.2) K).dag i z ((field F (c v.2) p).val i z))

variable {a b : M × W → ι → ℂ → L}

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] in
theorem ReadsSolution.energy (N : Partition j) {v : M × W}
    (hr : ReadsSolution F c a b v) :
    (harmonicPoint F c v.2 v.1).x = v.1 ∧
    productEnergy N (harmonicPoint F c) v = N.integral (frameDensity F a b v) := by
  obtain ⟨h,K,hK,he⟩ := hr
  let p : Parametric.Point F (c v.2) := ⟨v.1,h,K,hK⟩
  have hp : (harmonicPoint F c v.2 v.1).x = v.1 :=
    choosePoint_covers (F := F) (c := c) v.1 v.2 ⟨p,rfl⟩
  refine ⟨hp,?_⟩
  exact (norm_independent F (c v.2) N N (t := p) hp).trans (by
    apply N.congr_density
    intro i z hz
    obtain ⟨R,hR,ha,hb⟩ := he i z hz
    unfold frameDensity
    rw [ha,hb]
    change _ = 2 * det _ * (killingForm ℂ L (R _) (R _)).re
    rw [killing_transport R hR]
    rfl)

theorem actual_harmonic_norm (N : Partition j)
    (hs : ∀ᶠ v in 𝓝 (0,0), ReadsSolution F c a b v)
    (ha : RegularField j (0,0) a) (hb : RegularField j (0,0) b) :
    coversBase (harmonicPoint F c) ∧
    ContDiffAt ℝ 2 (productEnergy N (harmonicPoint F c)) (0,0) := by
  have he := hs.mono fun _ h => h.energy N
  constructor
  · rw [nhds_prod_eq] at he
    obtain ⟨U,hU,V,hV,h⟩ := Filter.mem_prod_iff.mp he
    filter_upwards [hV] with w hw
    filter_upwards [hU] with m hm
    exact (h (show (m,w) ∈ U ×ˢ V from ⟨hm,hw⟩)).1
  · exact (frame_integral_regular F N ha hb).congr_of_eventuallyEq
      (he.mono fun _ h => h.2)

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
