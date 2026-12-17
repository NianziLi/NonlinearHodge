import ComplexFiberBundle.Algebra.LieGroups.CartanCoordinatesOnCosets
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open ComplexFiberBundle.Algebra.LieGroups

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open private regularChart globalProduct from ComplexFiberBundle.Algebra.LieGroups.CartanCoordinatesReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ,E) ∞ G] [IsTopologicalGroup G]

/-- The polar representative of the right compact coset is a smooth
function of any lift. -/
theorem polar_coset_lift (hG : IsComplexReductive E G) (K : Subgroup G)
    (hK : IsMaximalCompact K) :
    ∃ p : G → G, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ p ∧
      (∀ g, g⁻¹ * p g ∈ K) ∧ (∀ g h, g⁻¹ * h ∈ K → p g = p h) := by
  have : LieGroup 𝓘(ℝ,E) ∞ G := cartanRealLieGroup hG
  obtain ⟨c,graph,_,hol,di⟩ := regularChart hG
  have span := (cartanCosetDiffeomorphisms_iff_spanning hG K hK).mpr
    (cartanCoordinatesOnCosets hG K hK)
  choose u v _hu hv he using globalProduct hG K hK c graph hol di span
  let D := compactLie c K hK.1
  let e := fun X : D => c.exp (Complex.I • (X : E))
  have mem (X : D) : (X : E) ∈ subgroupLie E G K := by
    rw [← cartanCompactLieCoe hG c graph K hK.1]
    exact X.property
  have exp (X : D) : ExpGraph E G (Complex.I • (X : E)) (e X) :=
    (graph _ _).mpr rfl
  have uniq (X Y : D) (a b : K)
      (h : (e X * (a : G))⁻¹ * (e Y * (b : G)) ∈ K) : e X = e Y := by
    have eq := cartanCoordinateUniqueOnCosets hG K hK ⊤ (mem X) (mem Y)
      (exp X) (exp Y) a b (QuotientGroup.eq.mpr ⟨⟨_,h⟩,Subgroup.mem_top _,rfl⟩)
    exact congrArg e (Subtype.ext eq)
  let p := fun g => e (u g g)
  have hp (g : G) : p g * (v g g : G) = g := (he g).self_of_nhds
  refine ⟨p,?_,?_,?_⟩
  · intro g
    have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun z => z * (v g z : G)⁻¹) g :=
      contMDiffAt_id.mul (hv g).inv
    apply hs.congr_of_eventuallyEq
    filter_upwards [he g] with z hz
    have hu : p z = e (u g z) := by
      apply uniq (u z z) (u g z) (v z z) (v g z)
      change (p z * (v z z : G))⁻¹ * _ ∈ K
      rw [hp,show e (u g z) * (v g z : G) = z from hz,inv_mul_cancel]
      exact K.one_mem
    exact (eq_mul_inv_iff_mul_eq.mpr ((congrArg (· * (v g z : G)) hu).trans hz))
  · intro g
    have hg := eq_mul_inv_iff_mul_eq.mpr (hp g)
    rw [hg,inv_mul_cancel_left]
    exact K.inv_mem (v g g).property
  · intro g h hgh
    apply uniq (u g g) (u h h) (v g g) (v h h)
    change (p g * (v g g : G))⁻¹ * (p h * (v h h : G)) ∈ K
    rwa [hp,hp]

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end