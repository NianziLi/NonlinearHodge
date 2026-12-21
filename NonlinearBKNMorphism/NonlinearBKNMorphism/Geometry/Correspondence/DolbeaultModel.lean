import NonlinearBKNMorphism.Geometry.Correspondence.BundleGraph
import NonlinearBKNMorphism.Geometry.Subfibrations.InducedSmooth
import NonlinearBKNMorphism.Geometry.Graphs.InducedTransition
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The almost complex endomorphism of the quotient operator in a real chart

Its smoothness follows from the moving-lift property of the operator.
No choice of a smooth global splitting is required.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Graphs.DolbeaultModel

open ComplexCoordinates Linearization.Curved

set_option maxHeartbeats 1100000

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
local instance finiteBase : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

/-- The conjugate of the induced almost complex structure by the
derivative of the preferred real chart. -/
def j (z : M) : M →L[ℝ] M :=
  (realD M M (e) ((e).symm z)).comp
    (((dolbeaultJ P D).J ((e).symm z)).toContinuousLinearMap.comp
      (realD M M (e).symm z))

/-- The tangent field whose coordinate in this chart is a fixed vector. -/
def axis (v : M) (x : X) : RealT B V x := realD M M (e).symm (e x) v

/-- Read a vector field at the inverse chart point. -/
def read (W : (x : X) → RealT B V x) (z : M) : M :=
  realD M M (e) ((e).symm z) (W ((e).symm z))

section
omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B] [FiniteDimensional ℝ V]
  [T2Space X] [SecondCountableTopology X]

theorem forward (hx : x ∈ (e).source) : ContMDiffAt IX IX ∞ (e) x :=
  contMDiffOn_chart.contMDiffAt ((e).open_source.mem_nhds hx)

theorem backward (hz : z ∈ (e).target) : ContMDiffAt IX IX ∞ (e).symm z :=
  contMDiffOn_chart_symm.contMDiffAt ((e).open_target.mem_nhds hz)

theorem chart_left (hx : x ∈ (e).source) (v : M) :
    realD M M (e).symm (e x) (realD M M (e) x v) = v :=
  realD_left_inv (e) hx ((forward p hx).mdifferentiableAt (by simp))
    ((backward p ((e).map_source hx)).mdifferentiableAt (by simp)) v

theorem chart_right (hz : z ∈ (e).target) (v : M) :
    realD M M (e) ((e).symm z) (realD M M (e).symm z v) = v :=
  realD_left_inv (e).symm hz ((backward p hz).mdifferentiableAt (by simp))
    ((forward p ((e).map_target hz)).mdifferentiableAt (by simp)) v

theorem axis_smooth (hx : x ∈ (e).source) (v : M) : SmoothTangentAt B V (axis p v) x := by
  let d := chartAt (B × V) x
  have hd : x ∈ d.source := mem_chart_source _ _
  have dd : ContMDiffOn IX IX ∞ d d.source := contMDiffOn_chart
  have hk : ContDiffAt ℝ ∞ (d ∘ (e).symm) (e x) :=
    ((dd.contMDiffAt (d.open_source.mem_nhds hd)).comp_of_eq
      (backward p ((e).map_source hx)) ((e).left_inv hx)).contDiffAt
  have h := ((hk.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := v))).comp_contMDiffAt (forward p hx)
  apply h.congr_of_eventuallyEq
  filter_upwards [(e).open_source.eventually_mem hx,d.open_source.eventually_mem hd] with t ht hd'
  have df : MDifferentiableAt IX IX d ((e).symm (e t)) := by
    rw [(e).left_inv ht]
    exact (dd.contMDiffAt (d.open_source.mem_nhds hd')).mdifferentiableAt (by simp)
  have k := realD_comp (e t) df ((backward p ((e).map_source ht)).mdifferentiableAt (by simp))
  rw [realD_model,(e).left_inv ht] at k
  exact (DFunLike.congr_fun k v).symm

theorem read_axis (hz : z ∈ (e).target) (v : M) : read p (axis p v) z = v := by
  unfold read axis
  rw [(e).right_inv hz]
  exact chart_right p hz v

theorem read_smooth {W : (y : X) → RealT B V y}
    (hz : z ∈ (e).target) (hW : SmoothTangentAt B V W ((e).symm z)) :
    ContDiffAt ℝ ∞ (read p W) z :=
  ((tangent_eval (forward p ((e).map_target hz)) hW).comp z (backward p hz)).contDiffAt

end

theorem read_j (hz : z ∈ (e).target) (W : (y : X) → RealT B V y) :
    read p (fun y => Sections.inducedJ P D y (W y)) z = j P D p z (read p W z) := by
  have h := chart_left p ((e).map_target hz) (W ((e).symm z))
  rw [(e).right_inv hz] at h
  change _ = realD M M (e) ((e).symm z)
    ((dolbeaultJ P D).J ((e).symm z)
      (realD M M (e).symm z (realD M M (e) ((e).symm z) (W ((e).symm z)))))
  rw [h]
  rfl

theorem smooth : ContDiffOn ℝ ∞ (j P D p) (e).target := by
  apply contDiffOn_clm_apply.mpr
  intro v z hz
  have h := Subfibrations.induced_smooth D (axis_smooth p ((e).map_target hz) v)
  apply (read_smooth p hz h).contDiffWithinAt.congr _ (by rw [read_j P D p hz,read_axis p hz])
  intro q hq
  rw [read_j P D p hq,read_axis p hq]

theorem square (hz : z ∈ (e).target) (v : M) : j P D p z (j P D p z v) = -v := by
  let W := axis p v
  have hw : read p W z = v := read_axis p hz v
  rw [← hw,← read_j P D p hz,← read_j P D p hz]
  unfold read
  simp only [inducedJ_square]
  exact map_neg (realD M M (e) ((e).symm z)) (W ((e).symm z))

end NonlinearBKNMorphism.Graphs.DolbeaultModel
