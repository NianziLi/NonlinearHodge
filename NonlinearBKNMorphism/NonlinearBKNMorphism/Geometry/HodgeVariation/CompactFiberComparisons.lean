import NonlinearBKNMorphism.Geometry.HodgeVariation.HausdorffMarkedAtlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

variable {A B S : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace S]

/-- Only the separation and continuity properties of a moving distance
are used in the compactness argument. -/
structure Gauge (A S : Type*) [TopologicalSpace A] [TopologicalSpace S] where
  d : A → S → S → ℝ
  cont : Continuous (fun z : A × S × S => d z.1 z.2.1 z.2.2)
  zero : ∀ (a : A) (s t : S), d a s t = 0 ↔ s = t

variable (P : Gauge A S) (Q : Gauge B S)

abbrev ComparisonSpace (A B S : Type*) := (A × B) × (S → S) × (S → S)

/-- Keep both directions in a compact ambient product. The equation with
a fixed pair of test points involves no evaluation at a moving point. -/
def comparisons : Set (ComparisonSpace A B S) :=
  {z | ∀ s t, Q.d z.1.2 (z.2.1 s) t = P.d z.1.1 s (z.2.2 t)}

theorem comparisons_closed : IsClosed (comparisons P Q) := by
  unfold comparisons
  simp only [ofPred_forall]
  refine isClosed_iInter fun s => isClosed_iInter fun t => ?_
  have ha : Continuous (fun z : ComparisonSpace A B S => (z.1.2,z.2.1 s,t)) := by fun_prop
  have hb : Continuous (fun z : ComparisonSpace A B S => (z.1.1,s,z.2.2 t)) := by fun_prop
  exact isClosed_eq (Q.cont.comp ha) (P.cont.comp hb)

variable [CompactSpace S]

/-- Closedness after forgetting the two comparison functions follows
by compactness of the full product of copies of the surface. -/
theorem closed_projection :
    IsClosedMap (fun z : ↥(comparisons P Q) => z.val.1) :=
  isClosedMap_fst_of_compactSpace.comp (comparisons_closed P Q).isClosedMap_subtype_val

/-- A map to a compact space is continuous if its graph is closed. -/
private theorem continuous_closed_graph {Z : Type*} [TopologicalSpace Z]
    {k : Z → S} (h : IsClosed {z : Z × S | k z.1 = z.2}) : Continuous k := by
  apply continuous_iff_isClosed.mpr
  intro U hU
  have he : k ⁻¹' U = Prod.fst '' ({z : Z × S | k z.1 = z.2} ∩ Prod.snd ⁻¹' U) := by
    ext z
    constructor
    · intro hz
      exact ⟨(z,k z),⟨rfl,hz⟩,rfl⟩
    · rintro ⟨⟨w,y⟩,⟨hwy,hy⟩,rfl⟩
      change k w = y at hwy
      exact show k w ∈ U from hwy.symm ▸ (show y ∈ U from hy)
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (h.inter (hU.preimage continuous_snd))

/-- Although arbitrary functions in the ambient compact product need
not be continuous, evaluation on the comparison space is jointly continuous. -/
theorem evaluation :
    Continuous (fun z : ↥(comparisons P Q) × S => z.1.val.2.1 z.2) := by
  apply continuous_closed_graph
  have hh : ∀ t : S, IsClosed {z : (↥(comparisons P Q) × S) × S |
      Q.d z.1.1.val.1.2 z.2 t = P.d z.1.1.val.1.1 z.1.2 (z.1.1.val.2.2 t)} := by
    intro t
    have h : Continuous (fun z : (↥(comparisons P Q) × S) × S => z.1.1.val) := by fun_prop
    apply isClosed_eq
    · exact Q.cont.comp (h.fst.snd.prodMk (continuous_snd.prodMk continuous_const))
    · exact P.cont.comp (h.fst.fst.prodMk
        ((continuous_snd.comp continuous_fst).prodMk ((continuous_apply t).comp h.snd.snd)))
  convert isClosed_iInter hh using 1
  ext z
  simp only [mem_ofPred_eq,mem_iInter]
  constructor
  · intro he t
    rw [← he]
    exact z.1.1.property _ _
  · intro h
    apply (Q.zero _ _ _).mp
    rw [z.1.1.property,← h]
    exact (Q.zero _ _ _).mpr rfl

theorem inverse_evaluation :
    Continuous (fun z : ↥(comparisons P Q) × S => z.1.val.2.2 z.2) := by
  apply continuous_closed_graph
  have hh : ∀ s : S, IsClosed {z : (↥(comparisons P Q) × S) × S |
      Q.d z.1.1.val.1.2 (z.1.1.val.2.1 s) z.1.2 = P.d z.1.1.val.1.1 s z.2} := by
    intro s
    have h : Continuous (fun z : (↥(comparisons P Q) × S) × S => z.1.1.val) := by fun_prop
    apply isClosed_eq
    · exact Q.cont.comp (h.fst.snd.prodMk
        (((continuous_apply s).comp h.snd.fst).prodMk (continuous_snd.comp continuous_fst)))
    · exact P.cont.comp (h.fst.fst.prodMk (continuous_const.prodMk continuous_snd))
  convert isClosed_iInter hh using 1
  ext z
  simp only [mem_ofPred_eq,mem_iInter]
  constructor
  · intro he s
    rw [← he]
    exact z.1.1.property _ _
  · intro h
    apply (P.zero _ _ _).mp
    rw [← h,z.1.1.property]
    exact (P.zero _ _ _).mpr rfl

def comparison (z : ↥(comparisons P Q)) : S ≃ₜ S where
  toFun := z.val.2.1
  invFun := z.val.2.2
  left_inv s := by
    apply Eq.symm
    exact (P.zero _ _ _).mp ((z.property s _).symm.trans ((Q.zero _ _ _).mpr rfl))
  right_inv t := by
    exact (Q.zero _ _ _).mp ((z.property _ t).trans ((P.zero _ _ _).mpr rfl))
  continuous_toFun := (evaluation P Q).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (inverse_evaluation P Q).comp (continuous_const.prodMk continuous_id)

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
end
