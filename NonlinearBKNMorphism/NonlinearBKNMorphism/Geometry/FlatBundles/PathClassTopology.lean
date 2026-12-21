import NonlinearBKNMorphism.Geometry.Coverings.UniversalCoverExistence
import Mathlib.Topology.Subpath

/-! The path-class topology and open projection to a locally path connected base. -/

open Set Filter
open scoped Topology unitInterval
open Path.Homotopic

noncomputable section

namespace ComplexFiberBundle.Geometry.FlatBundles.PathCover

set_option maxHeartbeats 2400000

universe u

variable {S : Type u} [TopologicalSpace S] {o : S}

/-- A point above x is a homotopy class of paths to x from o. -/
structure Total (o : S) where
  point : S
  label : Path.Homotopic.Quotient o point

def Step (U : Set S) (a b : Total o) : Prop :=
  ∃ γ : Path a.point b.point, (∀ t, γ t ∈ U) ∧
    a.label.trans (Path.Homotopic.Quotient.mk γ) = b.label

variable {U V : Set S} {a b c : Total o}

theorem Step.left (h : Step U a b) : a.point ∈ U := by
  obtain ⟨γ,hγ,_⟩ := h
  simpa only [γ.source] using hγ 0

theorem Step.right (h : Step U a b) : b.point ∈ U := by
  obtain ⟨γ,hγ,_⟩ := h
  simpa only [γ.target] using hγ 1

theorem Step.mono (h : Step U a b) (u : U ⊆ V) : Step V a b := by
  obtain ⟨γ,hγ,h⟩ := h
  exact ⟨γ,fun t => u (hγ t),h⟩

theorem Step.self (h : a.point ∈ U) : Step U a a :=
  ⟨Path.refl _,fun _ => h,by simp⟩

theorem Step.rev (h : Step U a b) : Step U b a := by
  obtain ⟨γ,hγ,e⟩ := h
  refine ⟨γ.symm,fun t => hγ (unitInterval.symm t),?_⟩
  rw [← e,Path.Homotopic.Quotient.mk_symm,Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.trans_refl]

theorem Step.thenStep (h : Step U a b) (k : Step U b c) : Step U a c := by
  obtain ⟨γ,hγ,e⟩ := h
  obtain ⟨δ,hδ,d⟩ := k
  refine ⟨γ.trans δ,?_,?_⟩
  · intro t
    rw [Path.trans_apply]
    split
    · exact hγ _
    · exact hδ _
  · rw [Path.Homotopic.Quotient.mk_trans,← Path.Homotopic.Quotient.trans_assoc,e,d]

/-- Neighborhoods contain every extension of the indicated path class
by paths staying in some open neighborhood of the endpoint. -/
instance totalTopology : TopologicalSpace (Total o) where
  IsOpen W := ∀ a ∈ W, ∃ U : Set S, IsOpen U ∧ a.point ∈ U ∧ ∀ b, Step U a b → b ∈ W
  isOpen_univ _ _ := ⟨univ,isOpen_univ,mem_univ _,fun _ _ => mem_univ _⟩
  isOpen_inter A B hA hB a ha := by
    obtain ⟨U,hU,haU,inA⟩ := hA a ha.1
    obtain ⟨V,hV,haV,inB⟩ := hB a ha.2
    exact ⟨U ∩ V,hU.inter hV,⟨haU,haV⟩,fun b hb =>
      ⟨inA b (hb.mono inter_subset_left),inB b (hb.mono inter_subset_right)⟩⟩
  isOpen_sUnion A h a ha := by
    obtain ⟨W,hW,ha⟩ := mem_sUnion.mp ha
    obtain ⟨U,hU,haU,inside⟩ := h W hW a ha
    exact ⟨U,hU,haU,fun b hb => mem_sUnion.mpr ⟨W,hW,inside b hb⟩⟩

theorem openCriterion {W : Set (Total o)} : IsOpen W ↔
    ∀ a ∈ W, ∃ U : Set S, IsOpen U ∧ a.point ∈ U ∧ ∀ b, Step U a b → b ∈ W := Iff.rfl

theorem projectionContinuous : Continuous (Total.point : Total o → S) := by
  apply continuous_def.mpr
  intro U hU
  exact openCriterion.mpr fun _ ha => ⟨U,hU,ha,fun _ h => h.right⟩

theorem projectionOpen [LocallyPathConnectedSpace S] :
    IsOpenMap (Total.point : Total o → S) := by
  intro W hW
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨U,hU,haU,inside⟩ := openCriterion.mp hW a ha
  filter_upwards [pathComponentIn_mem_nhds (hU.mem_nhds haU)] with x hx
  obtain ⟨γ,hγ⟩ := (show JoinedIn U a.point x from hx)
  exact ⟨⟨x,a.label.trans (.mk γ)⟩,inside _ ⟨γ,hγ,rfl⟩,rfl⟩

theorem openSheet (hU : IsOpen U) (a : Total o) : IsOpen {b | Step U a b} :=
  openCriterion.mpr fun _ h => ⟨U,hU,h.right,fun _ k => h.thenStep k⟩

end ComplexFiberBundle.Geometry.FlatBundles.PathCover

end
