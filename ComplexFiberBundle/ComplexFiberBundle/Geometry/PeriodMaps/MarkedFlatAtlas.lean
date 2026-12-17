import ComplexFiberBundle.Geometry.PeriodMaps.OpenHorizontalFamilies

/-! Topological marking changes on horizontal holomorphic atlases. Their
local constancy on the integral homology model will give the flat
structure, and the relative analytic criterion specifies the complex
structure on the total family. -/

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

/-- Pull back a horizontal atlas along a continuous map. The transition
functions are locally constant, so no holomorphicity of the marking is needed. -/
def pullAtlas (e : X ≃ₜ Y) (A : AbsoluteLine Y) : AbsoluteLine X :=
  ⟨A.val.comap e e.continuous,
    fun i j y hi hj => (e.continuous.tendsto y).eventually (A.2 (e i) (e j) (e y) hi hj)⟩

def changeAtlas (e : X ≃ₜ Y) : FlatModuli Y → FlatModuli X :=
  Quotient.lift (fun A => flatClass (pullAtlas e A)) (by
    intro A B h
    obtain ⟨m,hm⟩ := h
    exact Quotient.sound ⟨m ∘ e,A.val.pullParallel _ e e.continuous hm⟩)

theorem change_transport (e : X ≃ₜ Y) (a : HasLocalContractions X)
    (b : HasLocalContractions Y) (P : FlatModuli Y) :
    atlasEquiv a (changeAtlas e P) = pullLine e (atlasEquiv b P) := by
  induction P using Quotient.inductionOn with | h A =>
  exact congrArg line ((carries_transport (pullAtlas e A)).unique
    ((carries_transport A).comap (cm e)))

private theorem undo {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
      (e : U ≃ₜ V) : Function.LeftInverse (changeAtlas e.symm) (changeAtlas e) := by
    intro P
    induction P using Quotient.inductionOn with | h A =>
    exact congrArg flatClass (show pullAtlas e.symm (pullAtlas e A) = A from
      Subtype.ext (A.val.comap_homeo_cancel e))

theorem change_bijective (e : X ≃ₜ Y) : Function.Bijective (changeAtlas e) := by
  exact ⟨(undo e).injective,(undo e.symm).surjective⟩

variable {S : Type v} [TopologicalSpace S] {f : X → S}
    {s t : S} (D : ProductMark f s)

def ProductMark.flatCoord (y : ↥D.U) : FlatFiber f y.val ≃ FlatFiber f s :=
  Equiv.ofBijective (changeAtlas (D.homeo y)) (change_bijective _)

namespace FlatComparison

variable (C : FlatComparison.{u,v,w} f) (l : ∀ y, HasLocalContractions (CurveFiber f y))

theorem flat_product (y : ↥D.U) (p : Q f y.val) :
    D.flatCoord y (C.atlas l _ p) = C.atlas l s (D.quotientCoord y p) := by
  apply (atlasEquiv (l s)).injective
  exact (change_transport (D.homeo y) _ _ _).trans
    (((congrArg (D.deRhamCoord y) (C.lift_atlas l _ p)).trans
      (C.markedFormula s D y p)).trans (C.lift_atlas l s _).symm)

include C l in
theorem flat_change (R : ProductMark f t) (y : S) (hy : y ∈ D.U ∩ R.U) (P : FlatFiber f y) :
    D.flatCoord ⟨y,hy.1⟩ P =
      changeAtlas (D.switchMap R y hy) (R.flatCoord ⟨y,hy.2⟩ P) := by
  apply (atlasEquiv (l s)).injective
  rw [change_transport _ _ (l t)]
  have e := change_transport (D.homeo ⟨y,hy.1⟩) (l s) (l y) P
  have g := change_transport (R.homeo ⟨y,hy.2⟩) (l t) (l y) P
  exact e.trans ((C.lineTransition s t D R y hy (atlasEquiv (l y) P)).trans
    (congrArg (pullLine (D.switchMap R y hy)) g.symm))

include C l in
theorem constant_change (R : ProductMark f t) (y : S) (hy : y ∈ D.U ∩ R.U) :
    ∀ᶠ z in 𝓝 y, ∀ hz : z ∈ D.U ∩ R.U,
      changeAtlas (D.switchMap R z hz) = changeAtlas (D.switchMap R y hy) := by
  filter_upwards [C.fixedTransition s t D R y hy] with z hz
  intro h
  funext P
  apply (atlasEquiv (l s)).injective
  rw [change_transport _ _ (l t),change_transport _ _ (l t)]
  apply (C.data s).a.holonomyEquiv.injective
  change monodromy _ = monodromy _
  rw [line_pull,line_pull,hz h]

end FlatComparison

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
end
