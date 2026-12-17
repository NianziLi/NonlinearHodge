import ComplexFiberBundle.Geometry.PeriodMaps.ActualPullbackMarkings
import ComplexFiberBundle.Geometry.PeriodMaps.RelativePeriodComparison
import ComplexFiberBundle.Geometry.PeriodMaps.HorizontalLineRealization

/-! The analytic and horizontal tests use horizontal line atlases on
the actual open pullback. They require no extension across its boundary. -/

noncomputable section
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open Filter Set Topology
open scoped Manifold ContDiff unitInterval
namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

universe u v w
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

variable {S : Type v} [TopologicalSpace S] {f : X → S} {s : S}
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : ProductMark f s) (u₀ : E → ↥D.U)

namespace ProductMark

abbrev domain (B : Set E) := ↥(D.actualProj u₀ ⁻¹' B)

def domainProj (B : Set E) : D.domain u₀ B → E := fun y => D.actualProj u₀ y.val

def domainFrames {B : Set E} (A : FrameCover (D.domain u₀ B)) (t : E) (ht : t ∈ B) :
    FrameCover (CurveFiber f (u₀ t).val) :=
  A.comap (fun x => ⟨D.actualInclusion u₀ t x,ht⟩)
    ((D.continuous_actualInclusion u₀ t).subtype_mk _)

def represents (P : ∀ t, FlatFiber f (u₀ t).val) (B : Set E)
    (A : FrameCover (D.domain u₀ B)) : Prop :=
  ∀ t (ht : t ∈ B), ∃ h : (D.domainFrames u₀ A t ht).absolute,
    flatClass ⟨D.domainFrames u₀ A t ht,h⟩ = P t

/-- Analytic families of flat holomorphic lines. The local horizontal
frame changes are holomorphic in the parameter, with no vertical
dependence. -/
def holomorphicLines (P : ∀ t, FlatFiber f (u₀ t).val) (B : Set E) : Prop :=
  ∃ A : FrameCover (D.domain u₀ B), A.relativeOn (D.domainProj u₀ B) B ∧
    D.represents u₀ P B A

/-- The relative connections admit a flat extension in all directions. -/
def horizontalLines (P : ∀ t, FlatFiber f (u₀ t).val) (B : Set E) : Prop :=
  ∃ A : FrameCover (D.domain u₀ B), A.absolute ∧ D.represents u₀ P B A

theorem realizeFamily (P : ∀ t, FlatFiber f (u₀ t).val) (B : Set E)
    (h : D.holomorphicLines u₀ P B) :
    ∃ A : FrameCover (D.domain u₀ B), D.represents u₀ P B A ∧
      A.relativeTests (D.domainProj u₀ B) B := by
  obtain ⟨A,ha,r⟩ := h
  exact ⟨A,r,ha.tests⟩

theorem toOpen (P : ∀ t, FlatFiber f (u₀ t).val) (B : Set E) :
    (D.relativeFamily u₀ P B → D.holomorphicLines u₀ P B) ∧
      (D.absoluteFamily u₀ P B → D.horizontalLines u₀ P B) := by
  constructor
  · rintro ⟨A,h,r⟩
    exact ⟨A.comap Subtype.val continuous_subtype_val,
      A.pullRelative Subtype.val continuous_subtype_val h,r⟩
  · rintro ⟨A,h,r⟩
    refine ⟨A.comap Subtype.val continuous_subtype_val,?_,r⟩
    intro i j y hi hj
    exact (continuous_subtype_val.tendsto y).eventually
      (h i.val j.val y.val y.property hi hj)

theorem fromOpen (P : ∀ t, FlatFiber f (u₀ t).val) (W B : Set E)
    (hW : IsOpen W) (hBW : closure B ⊆ W) :
    (D.holomorphicLines u₀ P W → D.relativeFamily u₀ P B) ∧
      (D.horizontalLines u₀ P W → D.absoluteFamily u₀ P B) := by
  have aux (A : FrameCover (D.domain u₀ W)) (r : D.represents u₀ P W A) :
      ∃ C : FrameCover (D.ActualPullback u₀), D.realizes u₀ C P B ∧
        (A.relativeOn (D.domainProj u₀ W) W → C.relativeOn (D.actualProj u₀) B) ∧
        (A.absolute → C.absoluteOn (D.actualProj u₀ ⁻¹' B)) := by
    obtain ⟨C,e,a,b⟩ := FrameCover.extend_inside (D.actualProj u₀)
      (D.continuous_actualProj u₀) W B hW hBW A
    refine ⟨C,?_,a,b⟩
    intro t ht
    have eq : D.onFiber u₀ C t = D.domainFrames u₀ A t (hBW (subset_closure ht)) :=
      e (D.actualInclusion u₀ t) (D.continuous_actualInclusion u₀ t) (fun _ => ht)
    rw [eq]
    exact r _ _
  constructor
  · rintro ⟨A,h,r⟩
    obtain ⟨C,s,hc,_⟩ := aux A r
    exact ⟨C,hc h,s⟩
  · rintro ⟨A,h,r⟩
    obtain ⟨C,s,_,hc⟩ := aux A r
    exact ⟨C,hc h,s⟩

end ProductMark

namespace FlatComparison
variable (C : FlatComparison.{u,v,w} f)
    (l : ∀ s, HasLocalContractions (CurveFiber f s))
    (P : ∀ t, Q f (u₀ t).val)

theorem analytic_open (hu : Continuous u₀) (B : Set E) (ho : IsOpen B) :
    D.holomorphicLines u₀ (fun t => C.atlas l _ (P t)) B ↔
      ∀ x ∈ B, HolTorusAt (fun t => D.quotientCoord (u₀ t) (P t)) x := by
  constructor
  · intro h x hx
    obtain ⟨W,hw,hW,hsub⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds hx)
    have hV : closure (interior W) ⊆ B :=
      (closure_minimal interior_subset hW).trans hsub
    exact (C.family_iff l D u₀ P hu _ isOpen_interior).mp
      ((D.fromOpen u₀ _ _ _ ho hV).1 h) x (mem_interior_iff_mem_nhds.mpr hw)
  · exact fun h => (D.toOpen u₀ _ _).1 ((C.family_iff l D u₀ P hu B ho).mpr h)

theorem horizontal_open (hu : Continuous u₀) (B : Set E) (ho : IsOpen B) :
    D.horizontalLines u₀ (fun t => C.atlas l _ (P t)) B ↔
      ∀ x ∈ B, constantAt (fun t => D.quotientCoord (u₀ t) (P t)) x := by
  constructor
  · intro h x hx
    obtain ⟨W,hw,hW,hsub⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds hx)
    have hV : closure (interior W) ⊆ B :=
      (closure_minimal interior_subset hW).trans hsub
    exact (C.absolute_iff l D u₀ P hu _ isOpen_interior).mp
      ((D.fromOpen u₀ _ _ _ ho hV).2 h) x (mem_interior_iff_mem_nhds.mpr hw)
  · exact fun h => (D.toOpen u₀ _ _).2 ((C.absolute_iff l D u₀ P hu B ho).mpr h)

end FlatComparison

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
end
