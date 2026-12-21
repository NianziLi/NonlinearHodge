import NonlinearBKNMorphism.Geometry.HodgeVariation.SmoothMarkedCenters
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedAtlas
open MarkedGluing MarkedPoints MarkedPatch

universe u v

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {ι : Type*} (F : ι → Patch.{u,v} V o) [CompactSpace S] [T2Space S]

/-- Having an extension of each unmarked fiber isomorphism for these
families in their original products suffices for all re-markings. -/
theorem regular_parameters {g : ℕ} (hg : HasGenus S g) (h2 : 2 ≤ g)
    (ext : ∀ i j, Extends V V o (F i).m (F j).m) :
    Compatible (D := fun k : ι × DirectDiffeo o => (F k.1).D)
      (fun k => (F k.1).center) (fun k => parameter (F k.1) k.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  let A := parameter (F i) a
  let B := parameter (F j) b
  let α := classifier o (F i).analytic (remark (F i).m a)
  let β := classifier o (F j).analytic (remark (F j).m b)
  have inj : Function.Injective β := fun _ _ h =>
    parameter_injective (F j) hg h2 b (Subtype.ext h)
  obtain ⟨ho,hd⟩ := open_and_holomorphic (F i).analytic (F j).analytic
    (remark_extends (ext i j) a b) inj (F j).center
  have he : overlap A B = overlap α β := by
    ext x
    exact ⟨fun ⟨y,h⟩ => ⟨y,congrArg Subtype.val h⟩,fun ⟨y,h⟩ => ⟨y,Subtype.ext h⟩⟩
  change IsOpen (overlap A B) ∧
    ContMDiffOn 𝓘(ℂ,V) 𝓘(ℂ,V) 1 (switch A B (F j).center) (overlap A B)
  rw [he]
  refine ⟨ho,hd.congr ?_⟩
  intro x hx
  have hf : x ∈ overlap A B := he.symm ▸ hx
  apply inj
  exact (congrArg Subtype.val (switch_spec (F j).center hf)).trans
    (switch_spec (F j).center hx).symm

/-- Construct the topology and complex atlas on all smoothly marked
classes from the local families. Every class occurs at a center, even
though the center hypothesis forgets the marking. -/
theorem atlas_from_centers {g : ℕ} (hg : HasGenus S g) (h2 : 2 ≤ g)
    (hc : Centers F) (ext : ∀ i j, Extends V V o (F i).m (F j).m) :
    Realized (D := fun k : ι × DirectDiffeo o => (F k.1).D)
      (fun k => parameter (F k.1) k.2) ∧
    ∀ c : ↥(smoothClasses.{u,v} o), ∃ (i : ι) (a : DirectDiffeo o),
      parameter (F i) a (F i).center = c := by
  refine ⟨?_,centers_cover F hc⟩
  refine realize (D := fun k : ι × DirectDiffeo o => (F k.1).D) (fun k => (F k.1).center) _ (fun k => parameter_injective (F k.1) hg h2 k.2)
    ?_ (regular_parameters F hg h2 ext)
  intro c
  obtain ⟨i,a,h⟩ := centers_cover F hc c
  exact ⟨(i,a),(F i).center,h⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedAtlas
end
