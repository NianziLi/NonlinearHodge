import NonlinearBKNMorphism.Geometry.Graphs.PreferredCover
import NonlinearBKNMorphism.Geometry.Linearization.HiggsCoefficient
import NonlinearBKNMorphism.Geometry.HarmonicMetric.SectionUnitary
import NonlinearBKNMorphism.Cohomology.Sections.ChernDegree
import Mathlib.LinearAlgebra.Determinant

/-!
# The holomorphic determinant of the vertical tangent

Let the complex structure on the total space realize the Dolbeault
splitting. The vertical block of the complex derivative of a change of
adapted coordinates is precisely the change of frame on the actual
vertical tangent. Its determinant is the scalar transition function
in the convention eⱼ = gᵢⱼ eᵢ of the line-bundle Chern construction.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {D : QuotientDbar P}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner

namespace VerticalDet

variable (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)
  (hD : RealizesDbar P D) (i j k : X) {x : X}

local notation "IM" => 𝓘(ℂ,B × E)
local notation "IR" => 𝓘(ℝ,B × E)

omit [FiniteDimensional ℝ E] in
private theorem smooth_det {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {p : A} {T : A → E →L[ℂ] E} (h : ∀ b, ContDiffAt ℂ ∞ (fun y => T y b) p) :
    ContDiffAt ℂ ∞ (fun y => LinearMap.det (T y).toLinearMap) p := by
  classical
  let b := Module.finBasis ℂ E
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply', LinearMap.toMatrix_apply]
  apply ContDiffAt.sum
  intro σ _
  apply contDiffAt_const.mul
  apply contDiffAt_prod
  intro r _
  let L := (b.coord (σ r)).toContinuousLinearMap
  exact L.contDiff.contDiffAt.comp p (h (b r))

/-- A transition acts from the coordinates in chart j to those in chart i. -/
def change (y : B × E) : E →L[ℂ] E :=
  (ContinuousLinearMap.snd ℂ B E).comp
    ((fderiv ℂ ((C.atPoint i).e ∘ (C.atPoint j).e.symm) y).comp
      (ContinuousLinearMap.inr ℂ B E))

def jacobian (x : X) : ℂ :=
  LinearMap.det (change C i j ((C.atPoint j).e x)).toLinearMap

omit [FiniteDimensional ℂ E] in
theorem total_vertical (hx : x ∈ (C.atPoint i).e.source) (a : P.T10 x) :
    realD (B × E) (B × E) (C.atPoint i).e x (realRepresentative x a).val =
      (0,(C.product hC i).frame hx a) := by
  refine Prod.ext (C.base_read i hx _) ?_
  refine (C.fiber_read hC i hx _).symm.trans ?_
  have e := (C.product hC i).coordinate_graph hx (realRepresentative x a)
  exact e.symm.trans (congrArg ((C.product hC i).frame hx) (graph10_representative x a))

omit [FiniteDimensional ℂ E] in
/-- The coordinate Jacobian transports every intrinsic vertical vector. -/
theorem change_frame (hi : x ∈ (C.atPoint i).e.source) (hj : x ∈ (C.atPoint j).e.source)
    (a : P.T10 x) :
    change C i j ((C.atPoint j).e x) ((C.product hC j).frame hj a) =
      (C.product hC i).frame hi a := by
  let c := C.atPoint j
  let d := C.atPoint i
  let v : X → B × E := fun _ => (realRepresentative x a).val
  have hy : id (c.e.symm (c.e x)) ∈ d.e.source := by
    rw [id_eq,c.e.left_inv hj]
    exact hi
  have h := c.related d (f := id) mdifferentiable_id (by simp)
    (a := v) (b := v) (by simp) (c.e.map_source hj) hy
  simp only [ComplexCoordinates.Chart.field,Function.comp_apply,
    c.e.left_inv hj,d.e.left_inv hi,Function.id_comp] at h
  have hh : fderiv ℂ (d.e ∘ c.e.symm) (c.e x) (0,(C.product hC j).frame hj a) =
      (0,(C.product hC i).frame hi a) := by
    rw [← total_vertical C hC i hi a,← total_vertical C hC j hj a]
    exact h
  exact congrArg Prod.snd hh

omit [FiniteDimensional ℂ E] in
theorem change_eq (hi : x ∈ (C.atPoint i).e.source) (hj : x ∈ (C.atPoint j).e.source) :
    (change C i j ((C.atPoint j).e x)).toLinearMap =
      (((C.product hC j).frame hj).symm.trans ((C.product hC i).frame hi)).toLinearMap := by
  apply LinearMap.ext
  intro a
  obtain ⟨b,rfl⟩ := ((C.product hC j).frame hj).surjective a
  exact (change_frame C hC i j hi hj b).trans
    (congrArg ((C.product hC i).frame hi) (((C.product hC j).frame hj).symm_apply_apply b).symm)

omit [FiniteDimensional ℂ E] in
include hC in
theorem diagonal (hi : x ∈ (C.atPoint i).e.source) : jacobian C i i x = 1 := by
  rw [jacobian,change_eq C hC i i hi hi]
  simp

omit [FiniteDimensional ℂ E] in
include hC in
theorem cocycle (hi : x ∈ (C.atPoint i).e.source) (hj : x ∈ (C.atPoint j).e.source)
    (hk : x ∈ (C.atPoint k).e.source) :
    jacobian C i j x * jacobian C j k x = jacobian C i k x := by
  unfold jacobian
  rw [← LinearMap.det_comp]
  congr 1
  apply LinearMap.ext
  intro a
  obtain ⟨b,rfl⟩ := ((C.product hC k).frame hk).surjective a
  change change C i j _ (change C j k _ _) = change C i k _ _
  rw [change_frame C hC j k hj hk,change_frame C hC i j hi hj,change_frame C hC i k hi hk]

private theorem transition_smooth {y : B × E} (hy : y ∈ (C.atPoint j).e.target)
    (hx : (C.atPoint j).e.symm y ∈ (C.atPoint i).e.source) :
    ContDiffAt ℂ ∞ ((C.atPoint i).e ∘ (C.atPoint j).e.symm) y := by
  let _ := FiniteDimensional.completeSpace ℂ (B × E)
  let c := C.atPoint j
  let d := C.atPoint i
  let U := (c.e.symm.trans d.e).source
  have ho : IsOpen U := (c.e.symm.trans d.e).open_source
  have ha := MultiComplexRegularity.differentiableOn_contDiffOn_complex
    ho ((c.transition d).differentiableOn one_ne_zero)
  exact ha.contDiffAt (ho.mem_nhds ⟨hy,hx⟩)

variable [IsManifold 𝓘(ℂ,B × E) 1 X]

omit [FiniteDimensional ℂ E] in
include hD in
theorem chart_holomorphic (hx : x ∈ (C.atPoint i).e.source) :
    MDifferentiableAt IM IM (C.atPoint i).e x := by
  let a := (preferredCover (dolbeaultJ P D) hD).atPoint x
  have ha : x ∈ a.e.source := mem_chart_source _ _
  have hi : id (a.e.symm (a.e x)) ∈ (C.atPoint i).e.source := by
    rw [id_eq,a.e.left_inv ha]
    exact hx
  have h := a.holomorphic (C.atPoint i) (f := id) (a.e.map_source ha) hi
    mdifferentiableAt_id (by simp)
  exact ⟨((C.atPoint i).e.continuousAt hx).continuousWithinAt,h.differentiableWithinAt⟩

include hD in
private theorem jacobian_holomorphic (hi : x ∈ (C.atPoint i).e.source)
    (hj : x ∈ (C.atPoint j).e.source) :
    MDifferentiableAt IM 𝓘(ℂ,ℂ) (jacobian C i j) x := by
  let f := (C.atPoint i).e ∘ (C.atPoint j).e.symm
  let y := (C.atPoint j).e x
  have hx : (C.atPoint j).e.symm y ∈ (C.atPoint i).e.source := by
    unfold y
    rw [(C.atPoint j).e.left_inv hj]
    exact hi
  have hf : ContDiffAt ℂ ∞ f y := transition_smooth C i j ((C.atPoint j).e.map_source hj) hx
  have hh : ContDiffAt ℂ ∞ (fun p => LinearMap.det (change C i j p).toLinearMap) y := by
    apply smooth_det
    intro b
    exact ((hf.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := ((0:B),b)))).snd
  exact
    (mdifferentiableAt_iff_differentiableAt.mpr
      (hh.differentiableAt (by simp))).comp x (chart_holomorphic C hD j hj)

include hD in
/-- Smoothness and the complex Cauchy–Riemann equation on the full
intersection, as required by the scalar atlas. -/
theorem regular (hi : x ∈ (C.atPoint i).e.source) (hj : x ∈ (C.atPoint j).e.source) :
    Bochner.Line.Regular (B := B × E) (jacobian C i j) x := by
  have dc := jacobian_holomorphic C hD i j hi hj
  have hs := Subfibrations.holomorphic_smoothOn
    ((C.atPoint i).e.open_source.inter (C.atPoint j).e.open_source)
    (g := jacobian C i j)
      (fun p hp => (jacobian_holomorphic C hD i j hp.1 hp.2).mdifferentiableWithinAt)
  have hr := Subfibrations.smoothAt_of_complex (hs.contMDiffAt
    (((C.atPoint i).e.open_source.inter (C.atPoint j).e.open_source).mem_nhds ⟨hi,hj⟩))
  exact ⟨hr,fun v => Subfibrations.complexJ_mfderiv dc
    (hr.mdifferentiableAt (by simp)) v⟩

end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
