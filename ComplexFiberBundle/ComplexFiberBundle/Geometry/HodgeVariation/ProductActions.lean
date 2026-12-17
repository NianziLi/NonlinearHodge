import ComplexFiberBundle.Geometry.HodgeVariation.InvariantComponent

noncomputable section
open Filter Topology Set TopologicalSpace
open scoped ContDiff Manifold
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.ProductComparison
open DiskMotion DiskMotion.LocalDirections
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates SurfaceMarking
open SurfaceMarking.MarkedSeparation SurfaceMarking.MarkedGluing SurfaceMarking.MarkedOrbit
open SurfaceMarking.MarkedPatch SurfaceMarking.MarkedAtlas

universe u v
variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  {ι κ : Type} {D : CurveDisks X ι}
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {M : Cover D B κ} {E : M.Embeddings}
  {S : Type v} [TopologicalSpace S] [ChartedSpace SurfaceMarking.Plane S]
  {o : SurfaceOrientation S} {m : S ≃ₜ X}

set_option maxHeartbeats 2400000

namespace ActionGerm
variable (H : ActionGerm E)

def shift (k : ↥(automorphisms X)) (b : H.model.base) : H.model.base :=
  ⟨(H.d k (H.incl b)).val,_,H.invariant k (H.incl_component b),rfl⟩

theorem incl_shift (k : ↥(automorphisms X)) (b : H.model.base) :
    H.incl (H.shift k b) = H.d k (H.incl b) := rfl

abbrev baseAction : MulAction ↥(automorphisms X) H.model.base where
  smul := H.shift
  one_smul b := H.incl_inj (H.laws _ (H.incl_mem b)).1
  mul_smul k l b := H.incl_inj ((H.laws _ (H.incl_mem b)).2.2 k l).1

def transport (k : ↥(automorphisms X)) (q : H.model.base × X) :=
  (H.shift k q.1,H.p k (H.incl q.1) q.2)

abbrev totalAction : MulAction ↥(automorphisms X) (H.model.base × X) where
  smul := H.transport
  one_smul q := by
    have h := H.laws _ (H.incl_mem q.1)
    exact Prod.ext (H.incl_inj h.1) (congrArg (fun e : X ≃ₜ X => e q.2) h.2.1)
  mul_smul k l q := by
    have h := (H.laws _ (H.incl_mem q.1)).2.2 k l
    exact Prod.ext (H.incl_inj h.1) (congrArg (fun e : X ≃ₜ X => e q.2) h.2)

theorem shift_continuous (k : ↥(automorphisms X)) : Continuous (H.shift k) := by
  have hd : Continuous (H.d k ∘ H.incl) := continuous_iff_continuousAt.mpr fun b =>
    ((H.maps k _ (H.incl_mem b)).2.1).comp (f := H.incl) H.incl_continuous.continuousAt
  exact hd.subtype_val.subtype_mk _

theorem transport_continuous (k : ↥(automorphisms X)) : Continuous (H.transport k) := by
  let f := fun q : H.model.base × X => (H.incl q.1,q.2)
  have cf : Continuous f := (H.incl_continuous.comp continuous_fst).prodMk continuous_snd
  refine ((H.shift_continuous k).comp continuous_fst).prodMk ?_
  exact continuous_iff_continuousAt.mpr fun q =>
    ((H.maps k _ (H.incl_mem q.1)).2.2.1 q.2).comp (f := f) cf.continuousAt

theorem continuous_action :
    letI := H.totalAction
    ContinuousConstSMul ↥(automorphisms X) (H.model.base × X) := by
  let _ := H.totalAction
  exact ⟨H.transport_continuous⟩

end ActionGerm

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.ProductComparison
end
