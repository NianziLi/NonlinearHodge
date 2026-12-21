import NonlinearBKNMorphism.Geometry.HodgeVariation.MarkedPatchCoordinates
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedAtlas
open MarkedGluing MarkedPoints MarkedPatch

universe u v

variable {V M ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {D : ι → Opens V} (b : ∀ i, D i) (α : ∀ i, D i → M)
  (inj : ∀ i, Function.Injective (α i))

/-- Local parameters on a set, without assuming any topology on the set. -/
def localChart (inj : ∀ i, Function.Injective (α i)) (i : ι) : PartialEquiv M V := by
  classical
  exact {
    toFun := fun y => (switch id (α i) (b i) y).val
    invFun := fun z => if h : z ∈ D i then α i ⟨z,h⟩ else α i (b i)
    source := range (α i)
    target := D i
    map_source' := fun _ _ => Subtype.property _
    map_target' := fun x h => by rw [dite_eq_left (show x ∈ D i from h)];exact mem_range_self _
    left_inv' := fun x h => by
      rw [dite_eq_left (Subtype.property _)]
      exact switch_spec (b i) (show x ∈ overlap id (α i) from h)
    right_inv' := fun x h => by
      rw [dite_eq_left (show x ∈ D i from h)]
      exact congrArg Subtype.val (inj i (switch_spec (b i)
        (show α i ⟨x,h⟩ ∈ overlap id (α i) from mem_range_self _)))
  }

omit [NormedSpace ℂ V] in
theorem chart_inv (i : ι) (x : D i) :
    (localChart b α inj i).symm x.val = α i x := by
  classical
  change (if h : x.val ∈ D i then α i ⟨x.val,h⟩ else α i (b i)) = α i x
  rw [dite_eq_left x.property]

omit [NormedSpace ℂ V] in
theorem change_source (i j : ι) :
    ((localChart b α inj i).symm.trans (localChart b α inj j)).source =
      Subtype.val '' overlap (α i) (α j) := by
  ext z
  change (z ∈ D i ∧ (localChart b α inj i).symm z ∈ range (α j)) ↔ _
  constructor
  · rintro ⟨h,hz⟩
    refine ⟨⟨z,h⟩,?_,rfl⟩
    change α i ⟨z,h⟩ ∈ range (α j)
    rw [← chart_inv b α inj i ⟨z,h⟩]
    exact hz
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.property,(chart_inv b α inj i x).symm ▸
      (show α i x ∈ range (α j) from hx)⟩

omit [NormedSpace ℂ V] in
theorem change_agrees (i j : ι) {x : D i} (hx : x ∈ overlap (α i) (α j)) :
    ((localChart b α inj i).symm.trans (localChart b α inj j)) x.val =
      (switch (α i) (α j) (b j) x).val := by
  change (localChart b α inj j) ((localChart b α inj i).symm x.val) = _
  rw [chart_inv]
  apply congrArg Subtype.val
  apply inj j
  exact (switch_spec (b j) (show α i x ∈ overlap id (α j) from hx)).trans
    (switch_spec (b j) hx).symm

def Compatible (b : ∀ i, D i) (α : ∀ i, D i → M) : Prop :=
  ∀ i j, IsOpen (overlap (α i) (α j)) ∧
    ContMDiffOn 𝓘(ℂ,V) 𝓘(ℂ,V) 1 (switch (α i) (α j) (b j)) (overlap (α i) (α j))

theorem change_regular (h : Compatible b α) (i j : ι) :
    let f := (localChart b α inj i).symm.trans (localChart b α inj j)
    IsOpen f.source ∧ ContDiffOn ℂ 1 f f.source := by
  let f := (localChart b α inj i).symm.trans (localChart b α inj j)
  obtain ⟨ho,hc⟩ := h i j
  change IsOpen f.source ∧ ContDiffOn ℂ 1 f f.source
  have he : f.source = Subtype.val '' overlap (α i) (α j) := change_source b α inj i j
  rw [he]
  refine ⟨(D i).isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ ho,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  apply ContDiffAt.contDiffWithinAt
  apply contMDiffAt_iff_contDiffAt.mp
  apply (contMDiffAt_subtype_iff (U := D i) (f := f) (x := x)).mp
  have hg := (hc x hx).contMDiffAt (ho.mem_nhds hx)
  have hval : ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) 1 (Subtype.val : D j → V) := contMDiff_subtype_val
  apply ((hval _).comp x hg).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hx] with y hy
  exact change_agrees b α inj i j hy

/-- Charted space obtained from the parameter images and their transition maps. -/
def core (cov : ∀ m, ∃ i, m ∈ range (α i)) (h : Compatible b α) : ChartedSpaceCore V M where
  atlas := range (localChart b α inj)
  chartAt := fun m => localChart b α inj (Classical.choose (cov m))
  mem_chart_source := fun m => Classical.choose_spec (cov m)
  chart_mem_atlas := fun _ => mem_range_self _
  open_source := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact (change_regular b α inj h i j).1
  continuousOn_toFun := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact (change_regular b α inj h i j).2.continuousOn

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedAtlas
end
