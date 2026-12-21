import NonlinearBKNMorphism.Geometry.Correspondence.DolbeaultWitness
import NonlinearBKNMorphism.Geometry.HodgeVariation.SliceNijenhuis

/-!
# The integrability test of Remark 2.6

The quotient Dolbeault operator determines an antiholomorphic plane in
the complexified tangent bundle. Its involutivity is equivalent to the
vanishing of the Nijenhuis tensor in each real chart.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Graphs.DolbeaultModel

open ComplexCoordinates Linearization.Curved

set_option maxHeartbeats 150000

universe u v w z
variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y) (D : QuotientDbar P) (p : X)
  {x : X} {z : B × V}

local notation "M" => B × V
local notation "IX" => 𝓘(ℝ,B × V)
local notation "e" => chartAt (B × V) p

open NonlinearHodge.PaperGeometry.ComplexConnections
local notation "A" => antiPlane P D
variable {a b : (t : X) → antiPlane P D t}

open ComplexFiberBundle.Geometry.HodgeVariation

/-- For one pair of sections only their real values at the test point
enter the Nijenhuis obstruction. -/
theorem bracket_iff_nijenhuis (hx : x ∈ (e).source)
    (ha : SmoothComplexAt B V (fun t => (a t).val) x)
    (hb : SmoothComplexAt B V (fun t => (b t).val) x) :
    RepresentsBracket P D a b x ↔
      SliceNN.nijenhuis (j P D p) (e x) (rCoord P D p a (e x)) (rCoord P D p b (e x)) = 0 := by
  have hz := (e).map_source hx
  have hJ := ((smooth P D p).contDiffAt ((e).open_target.mem_nhds hz)).differentiableAt (by simp)
  have hi (c : (t : X) → A t) : iCoord P D p c =ᶠ[𝓝 (e x)]
      fun y => j P D p y (rCoord P D p c y) := by
    filter_upwards [(e).open_target.eventually_mem hz] with y hy
    exact iCoord_eq P D p hy c
  rw [witness_iff P D p hx ha hb, graph_iff (square P D p hz)]
  unfold commutator SliceNN.nijenhuis
  rw [bracket_defect hJ (square P D p hz) (coord_diff P D p hx ha).1
    (coord_diff P D p hx hb).1 (hi a) (hi b), neg_eq_zero]

/-- The intrinsic scalar bracket criterion is exactly the vanishing
of the Nijenhuis tensor of the induced total almost complex structure. -/
theorem integrable_iff : BracketClosed B V (antiPlane P D) ↔
    ∀ (q : X) (z : M), z ∈ (chartAt (B × V) q).target →
      ∀ v w, SliceNN.nijenhuis (j P D q) z v w = 0 := by
  rw [bracketClosed_iff_mfderiv]
  constructor
  · intro h q z hz v w
    have hx := (chartAt (B × V) q).map_target hz
    have hv := graphAxis_smooth P D q hx v
    have hw := graphAxis_smooth P D q hx w
    have hn := (bracket_iff_nijenhuis P D q hx hv hw).mp (h _ _ _ hv hw)
    rw [(chartAt (B × V) q).right_inv hz,rCoord_graphAxis P D q hz,
      rCoord_graphAxis P D q hz] at hn
    exact hn
  · intro h c d t hc hd
    have hx := mem_chart_source (B × V) t
    exact (bracket_iff_nijenhuis P D t hx hc hd).mpr
      (h t _ ((chartAt (B × V) t).map_source hx) _ _)

end NonlinearBKNMorphism.Graphs.DolbeaultModel
