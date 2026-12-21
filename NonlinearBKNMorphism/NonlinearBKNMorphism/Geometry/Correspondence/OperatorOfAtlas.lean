import NonlinearBKNMorphism.Geometry.Correspondence.OperatorOfTotalJ

/-!
# The quotient operator of a compatible complex atlas

The total almost complex structure acts smoothly on moving tangent
vectors by conjugation in the complex coordinates. The recovered
operator satisfies the scalar bracket condition by the chart
criterion for the Nijenhuis tensor.
-/

noncomputable section

namespace NonlinearBKNMorphism.Graphs.DolbeaultModel

open Filter TopologicalSpace Sections ComplexCoordinates
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open scoped Manifold ContDiff Topology

set_option maxHeartbeats 450000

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
  {P : ComplexFiberBundleOver B V X S Y}
  (I : TotalJ P)

local instance atlasRealFinite : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
local notation "M" => B × V
local notation "IX" => 𝓘(ℝ,B × V)

variable {E : Type*} [NormedAddCommGroup E] [rE : NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] (C : Cover I.endomorphism E)

/-- A compatible smooth atlas makes the given almost complex structure
smooth on arbitrary moving real vectors. -/
theorem smooth_of_cover (hC : C.Smooth)
    (A : (t : X) → RealT B V t) (x : X) (hA : SmoothTangentAt B V A x) :
    SmoothTangentAt B V (fun t => I.J t (A t)) x := by
  let c := C.atPoint x
  let a := chartAt (B × V) x
  have hx : x ∈ c.e.source := C.mem x
  have hx' : x ∈ a.source := mem_chart_source _ _
  have hc := (hC x).contMDiffAt (c.e.open_source.mem_nhds hx)
  have hi := (c.smooth_symm (hC x)).contMDiffAt
    (c.e.open_target.mem_nhds (c.e.map_source hx))
  have da : ContMDiffOn IX IX ∞ a a.source := contMDiffOn_chart
  have h : ContDiffAt ℝ ∞ (a ∘ c.e.symm) (c.e x) :=
    ((da.contMDiffAt (a.open_source.mem_nhds hx')).comp_of_eq hi (c.e.left_inv hx)).contDiffAt
  have hd := (h.fderiv_right (m := ∞) (by simp)).comp_contMDiffAt hc
  let L := Complex.I • ContinuousLinearMap.id ℝ E
  have da' := forward x hx'
  have di := backward x (a.map_source hx')
  have g : ContDiffAt ℝ ∞ (c.e ∘ a.symm) (a x) :=
    (hc.comp_of_eq di (a.left_inv hx')).contDiffAt
  have dg := (g.fderiv_right (m := ∞) (by simp)).comp_contMDiffAt da'
  have hiA := L.contDiff.contDiffAt.comp_contMDiffAt (dg.clm_apply hA)
  apply (hd.clm_apply hiA).congr_of_eventuallyEq
  filter_upwards [c.e.open_source.eventually_mem hx,a.open_source.eventually_mem hx']
    with t ht ht'
  have dt : MDifferentiableAt IX IX a (c.e.symm (c.e t)) := by
    rw [c.e.left_inv ht]
    exact (da.contMDiffAt (a.open_source.mem_nhds ht')).mdifferentiableAt (by simp)
  have k := realD_comp (c.e t) dt
    ((c.inverse _ (c.e.map_source ht)).mdifferentiableAt (by simp))
  rw [realD_model,c.e.left_inv ht] at k
  have dc : MDifferentiableAt IX 𝓘(ℝ,E) c.e (a.symm (a t)) := by
    rw [a.left_inv ht']
    exact (c.forward _ ht).mdifferentiableAt (by simp)
  have k' := realD_comp (a t) dc
    ((backward x (a.map_source ht')).mdifferentiableAt (by simp))
  rw [realD_model,a.left_inv ht'] at k'
  have ke : fderiv ℝ (c.e ∘ a.symm) (a t) (realD M M a t (A t)) = realD M E c.e t (A t) :=
    (DFunLike.congr_fun k' _).trans (congrArg (realD M E c.e t) (chart_left x ht' (A t)))
  change realD M M a t (I.endomorphism t (A t)) =
    fderiv ℝ (a ∘ c.e.symm) (c.e t)
      (Complex.I • fderiv ℝ (c.e ∘ a.symm) (a t) (realD M M a t (A t)))
  rw [ke]
  exact ((congrArg (realD M M a t) (c.left ht (I.endomorphism t (A t))).symm).trans
    (DFunLike.congr_fun k _).symm).trans
      (congrArg (fderiv ℝ (a ∘ c.e.symm) (c.e t)) (c.cr t ht (A t)))

/-- A compatible smooth cover recovers exactly one quotient operator. -/
theorem existsUnique_operator (hC : C.Smooth) :
    ∃! D : QuotientDbar P, dolbeaultJ P D = I :=
  existsUnique_operator_of_smooth I (smooth_of_cover I C hC)

/-- The operator recovered from the cover is integrable in the
scalar-function sense of the original Dolbeault structure. -/
theorem operator_bracketClosed (hC : C.Smooth) {D : QuotientDbar P}
    (hD : dolbeaultJ P D = I) : BracketClosed B V (antiPlane P D) := by
  have hr : NormedSpace.restrictScalars ℝ ℂ E = rE := by
    apply NormedSpace.ext
    funext t y
    exact IsScalarTower.algebraMap_smul ℂ t y
  subst rE
  subst I
  exact (nijenhuis_iff P D).mpr (C.nijenhuis_zero hC (smooth_endomorphism P D))

/-- Existence and uniqueness with both the specified total complex
structure and involutivity on the nose. -/
theorem existsUnique_integrable_operator (hC : C.Smooth) :
    ∃! D : QuotientDbar P, dolbeaultJ P D = I ∧ BracketClosed B V (antiPlane P D) := by
  obtain ⟨D,hD,hu⟩ := existsUnique_operator I C hC
  exact ⟨D,⟨hD,operator_bracketClosed I C hC hD⟩,fun d hd => hu d hd.1⟩

end NonlinearBKNMorphism.Graphs.DolbeaultModel
