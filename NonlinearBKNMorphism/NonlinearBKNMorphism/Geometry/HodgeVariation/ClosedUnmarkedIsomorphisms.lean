import NonlinearBKNMorphism.Geometry.HodgeVariation.ClosedMarkedComparisons
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
  {S : Type v} [TopologicalSpace S] [CompactSpace S]
  (C : A → Curve.{u,v} S) (D : B → Curve.{u,v} S) (P : Gauge A S) (Q : Gauge B S)

def leftBase (z : ↥(comparisons P Q)) := z.val.1.1
def rightBase (z : ↥(comparisons P Q)) := z.val.1.2

def fiberMap (z : ↥(comparisons P Q)) :
    (C (leftBase P Q z)).X ≃ₜ (D (rightBase P Q z)).X :=
  ((C _).mark.symm.trans (comparison P Q z)).trans (D _).mark

/-- Invariance of the moving distances under *unmarked*
biholomorphisms of fibers. -/
def Invariant (C : A → Curve.{u,v} S) (D : B → Curve.{u,v} S)
    (P : Gauge A S) (Q : Gauge B S) : Prop :=
  ∀ x y, ∀ f : (C x).X ≃ₜ (D y).X, HolomorphicMap f → HolomorphicMap f.symm →
    ∀ s t, Q.d y ((D y).mark.symm (f ((C x).mark s))) ((D y).mark.symm (f ((C x).mark t))) =
      P.d x s t

theorem forward_closed (hc : MovingCharts C) (hd : MovingCharts D) :
    IsClosed {z | HolomorphicMap (fiberMap C D P Q z)} := by
  apply holomorphic_closed (a := leftBase P Q) (b := rightBase P Q)
    (fiberMap C D P Q) hc hd continuous_subtype_val.fst.fst continuous_subtype_val.fst.snd
  simp only [fiberMap,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  exact evaluation P Q

theorem backward_closed (hc : MovingCharts C) (hd : MovingCharts D) :
    IsClosed {z | HolomorphicMap (fiberMap C D P Q z).symm} := by
  apply holomorphic_closed (a := rightBase P Q) (b := leftBase P Q)
    (fun z => (fiberMap C D P Q z).symm) hd hc continuous_subtype_val.fst.snd
      continuous_subtype_val.fst.fst
  simp only [fiberMap,Homeomorph.symm_trans_apply,Homeomorph.symm_symm,Homeomorph.symm_apply_apply]
  exact inverse_evaluation P Q

def encode (h : Invariant C D P Q) (x : A) (y : B)
    (f : (C x).X ≃ₜ (D y).X) (hf : HolomorphicMap f) (hi : HolomorphicMap f.symm) :
    ↥(comparisons P Q) := by
  let k := ((C x).mark.trans f).trans (D y).mark.symm
  refine ⟨((x,y),k,k.symm),fun s t => ?_⟩
  have he : Q.d y (k s) (k (k.symm t)) = P.d x s (k.symm t) := h x y f hf hi s _
  rw [Homeomorph.apply_symm_apply] at he
  exact he

theorem decode (h : Invariant C D P Q) (x : A) (y : B)
    (f : (C x).X ≃ₜ (D y).X) (hf : HolomorphicMap f) (hi : HolomorphicMap f.symm) :
    (fiberMap C D P Q (encode C D P Q h x y f hf hi) : (C x).X ≃ₜ (D y).X) = f := by
  ext w
  change (D y).mark ((D y).mark.symm (f ((C x).mark ((C x).mark.symm w)))) = f w
  exact ((D y).mark.apply_symm_apply _).trans (congrArg f ((C x).mark.apply_symm_apply w))

/-- The locus of unmarked biholomorphic fibers is closed. -/
theorem unmarked_closed (hc : MovingCharts C) (hd : MovingCharts D)
    (h : Invariant C D P Q) :
    IsClosed {z : A × B | ∃ f : (C z.1).X ≃ₜ (D z.2).X,
      HolomorphicMap f ∧ HolomorphicMap f.symm} := by
  convert closed_projection P Q _
    ((forward_closed C D P Q hc hd).inter (backward_closed C D P Q hc hd)) using 1
  ext z
  constructor
  · rintro ⟨f,hf,hi⟩
    refine ⟨encode C D P Q h z.1 z.2 f hf hi,?_,rfl⟩
    change HolomorphicMap (fiberMap C D P Q _) ∧ HolomorphicMap (fiberMap C D P Q _).symm
    rw [decode]
    exact ⟨hf,hi⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨fiberMap C D P Q w,hw⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
end
