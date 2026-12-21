import NonlinearBKNMorphism.Geometry.Correspondence.OperatorOfTotalJ
import NonlinearBKNMorphism.Geometry.Correspondence.ConnectionFields
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianBundle

/-!
# Smooth action of the almost complex structures on tangent bundles

A tangent vector along a map need not extend to a vector field on the
target. Working on the tangent bundle avoids any rank condition.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Graphs.Hamiltonian
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open Filter
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)


namespace Cartesian

universe a

variable {D : Type u} {M : Type a} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ D] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]
  (p : M → S) (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)

local notation "E" => D × V
attribute [local instance] baseChangeRank baseChangeReal

open Graphs
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.DolbeaultOperators

local notation "C" => Cartesian p P.f
local notation "IM" => 𝓘(ℝ,D)
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IE" => 𝓘(ℝ,D × V)
local notation "IS" => 𝓘(ℝ,B)

set_option maxHeartbeats 1200000

open TopologicalSpace Bundle

local notation "TX" => TangentBundle IX X
local notation "TM" => TangentBundle IM M
local notation "TF" => ModelWithCorners.tangent IX
local notation "TD" => ModelWithCorners.tangent IM

private theorem read_tangent {A N : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace N] [ChartedSpace A N] [IsManifold 𝓘(ℝ,A) ∞ N] (x : N)
    (y : TangentBundle 𝓘(ℝ,A) N) (hy : y.1 ∈ (chartAt A x).source) :
    (trivializationAt A (TangentSpace 𝓘(ℝ,A)) x y).2 =
      realD A A (chartAt A x) y.1 y.2 := by
  have hm : y.1 ∈ (trivializationAt A (TangentSpace 𝓘(ℝ,A)) x).baseSet := hy
  have er := Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hm y.2
  rw [← er,
    TangentBundle.continuousLinearMapAt_trivializationAt hy]
  rfl

theorem tangent_dolbeault (d : QuotientDbar P) :
    ContMDiff TF TF ∞ (fun u : TX => (⟨u.1,(dolbeaultJ P d).J u.1 u.2⟩ : TX)) := by
  intro u
  let x := u.1
  let c := chartAt (B × V) x
  have hx : x ∈ c.source := mem_chart_source _ _
  have hid : ContMDiffAt TF TF ∞ id u := contMDiffAt_id
  obtain ⟨hb,hf⟩ := contMDiffAt_totalSpace_iff.mp hid
  have hbase : ContMDiffAt TF IX ∞ (fun v : TX => v.1) u := hb
  have dc := DolbeaultModel.forward x hx
  have hj := (DolbeaultModel.smooth P d x).contDiffAt (c.open_target.mem_nhds (c.map_source hx))
  have hg := hj.comp_contMDiffAt (f := fun v : TX => c v.1) (x := u) (dc.comp u hbase)
  refine contMDiffAt_totalSpace_iff.mpr ⟨hb,?_⟩
  apply (hg.clm_apply hf).congr_of_eventuallyEq
  filter_upwards [hbase.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hx)] with v hv
  exact (read_tangent (A := B × V) x ⟨v.1,(dolbeaultJ P d).J v.1 v.2⟩ hv).trans
    ((inCoordinates_apply (dolbeaultJ P d).endomorphism x (x := v.1) hv v.2).symm.trans
      (congrArg (DolbeaultModel.j P d x (c v.1)) (read_tangent x v hv).symm))

omit [T2Space M] [SecondCountableTopology M] in
theorem tangent_base :
    ContMDiff TD TD ∞ (fun u : TM => (⟨u.1,(complexJ D M).J u.1 u.2⟩ : TM)) := by
  intro u
  let x := u.1
  let c := chartAt D x
  have hx : x ∈ c.source := mem_chart_source _ _
  have hid : ContMDiffAt TD TD ∞ id u := contMDiffAt_id
  obtain ⟨hb,hf⟩ := contMDiffAt_totalSpace_iff.mp hid
  have hbase : ContMDiffAt TD IM ∞ (fun v : TM => v.1) u := hb
  let J : D →L[ℝ] D := (Complex.I • ContinuousLinearMap.id ℂ D).restrictScalars ℝ
  refine contMDiffAt_totalSpace_iff.mpr ⟨hb,?_⟩
  apply (J.contDiff.contDiffAt.comp_contMDiffAt hf).congr_of_eventuallyEq
  filter_upwards [hbase.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hx)] with v hv
  have hc : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,D) 1 c v.1 :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hv)
  have hr : ContMDiffAt IM IM ∞ c v.1 :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hv)
  exact (read_tangent (A := D) x ⟨v.1,(complexJ D M).J v.1 v.2⟩ hv).trans
    ((complexJ_mfderiv (hc.mdifferentiableAt one_ne_zero)
      (hr.mdifferentiableAt (by simp)) v.2).trans
      (congrArg J (read_tangent x v hv).symm))

end Cartesian
end NonlinearBKNMorphism.Subfibrations
