import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorVertical
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Sections and their moving components

A section is represented by its value in the preferred frame at each
point. Smoothness refers to its map to the actual total space.
In every local frame the components are smooth in base coordinates.
-/

noncomputable section

open Filter Bundle
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.ClassicalBundles.Vector

namespace Atlas

set_option maxHeartbeats 450000

variable {B S V ι : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace S] [ChartedSpace B S]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : Atlas B S V ι) {s : S} {i j : ι}


/-- Assemble the preferred fiber components of a section. -/
def graph (u : S → V) (s : S) := A.point s (u s)

theorem proj_graph (u : S → V) (s : S) : A.proj (A.graph u s) = s := rfl

theorem graph_surjective (u : S → A.Total) (h : ∀ s, A.proj (u s) = s) :
    ∃ w : S → V, u = A.graph w := by
  refine ⟨fun t => (u t).2,?_⟩
  funext t
  change u t = A.point t ((u t).2)
  have e := h t
  generalize u t = y at e ⊢
  obtain ⟨r,v⟩ := y
  change r = t at e
  subst t
  rfl

def Smooth (u : S → V) : Prop := ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,B × V) ∞ (A.graph u)

theorem smooth_at_iff (hi : s ∈ A.baseSet i) (u : S → V) :
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B × V) ∞ (A.graph u) s ↔
      ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,V) ∞ (fun t => A.frame i t (u t)) s := by
  rw [modelWithCornersSelf_prod]
  let e := A.realBundle.localTriv i
  let _ : MemTrivializationAtlas e := ⟨⟨i,rfl⟩⟩
  exact e.contMDiffAt_section_iff (IB := 𝓘(ℝ,B)) (s := fun t => (show A.realBundle.Fiber t from u t)) hi

/-- Expression in the base chart centered at s and the i-th frame. -/
def localValue (u : S → V) (i : ι) (s : S) (z : B) : V :=
  A.frame i ((chartAt B s).symm z) (u ((chartAt B s).symm z))

def transition (i j : ι) (s : S) (z : B) : V →L[ℂ] V :=
  A.coordChange i j ((chartAt B s).symm z)

theorem localValue_center (u : S → V) (i : ι) (s : S) :
    A.localValue u i s (chartAt B s s) = A.frame i s (u s) := by
  unfold localValue
  rw [(chartAt B s).left_inv (mem_chart_source _ _)]

theorem localValue_preferred (u : S → V) (s : S) :
    A.localValue u (A.indexAt s) s (chartAt B s s) = u s := by
  rw [A.localValue_center,A.frame_preferred]

theorem transition_center (i j : ι) (s : S) :
    A.transition i j s (chartAt B s s) = A.coordChange i j s := by
  unfold transition
  rw [(chartAt B s).left_inv (mem_chart_source _ _)]

theorem localValue_change (hi : s ∈ A.baseSet i) (hj : s ∈ A.baseSet j) (u : S → V) :
    A.localValue u j s =ᶠ[𝓝 (chartAt B s s)]
      fun z => A.transition i j s z (A.localValue u i s z) := by
  have hs := mem_chart_source B s
  have h := (chartAt B s).symm.continuousAt ((chartAt B s).map_source hs)
  have he : (chartAt B s).symm (chartAt B s s) ∈ A.baseSet i ∩ A.baseSet j := by
    rw [(chartAt B s).left_inv hs]
    exact ⟨hi,hj⟩
  filter_upwards [h.eventually
    (((A.isOpen_baseSet i).inter (A.isOpen_baseSet j)).eventually_mem he)] with z hz
  exact (A.change_frame hz.1 hz.2 _).symm

variable [IsManifold 𝓘(ℝ,B) ∞ S]

theorem chart_inverse_smooth (s : S) :
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (chartAt B s).symm (chartAt B s s) :=
  contMDiffOn_chart_symm.contMDiffAt
    ((chartAt B s).open_target.mem_nhds ((chartAt B s).map_source (mem_chart_source _ _)))

theorem localValue_smooth (hi : s ∈ A.baseSet i) {u : S → V} (hu : A.Smooth u) :
    ContDiffAt ℝ ∞ (A.localValue u i s) (chartAt B s s) :=
  (((A.smooth_at_iff hi u).mp (hu s)).comp_of_eq
    (chart_inverse_smooth s) ((chartAt B s).left_inv (mem_chart_source _ _))).contDiffAt

theorem transition_smooth (hi : s ∈ A.baseSet i) (hj : s ∈ A.baseSet j) :
    ContDiffAt ℝ ∞ (A.transition i j s) (chartAt B s s) :=
  ((A.change_smooth hi hj).comp_of_eq
    (chart_inverse_smooth s) ((chartAt B s).left_inv (mem_chart_source _ _))).contDiffAt

end Atlas
end NonlinearBKNMorphism.ClassicalBundles.Vector
