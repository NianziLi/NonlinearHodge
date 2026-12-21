import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledProjectiveTangent
import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledProjectiveTrivial

/-!
# Connectedness of the ruled family and its fibres

The projective fibres are continuous images of the Riemann sphere.
The inverse image of a connected subset under a closed surjection
with connected fibres is connected. Apply this first to the elliptic
curve over a point and then to the whole product base.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled

open Filter Set Topology Examples DegreeChange
open scoped Manifold ContDiff NonlinearBKNMorphism.Examples.Square

local notation "J" => 𝓘(ℂ,ℂ)
local notation "F" => (ℂ × ℂ)

local notation "M" => ((ℂ × ℂ) × ℂ)
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

namespace Atlas
variable (A : Atlas S)

local notation "K" => 𝓘(ℂ,M)
local notation "P" => (ModelWithCorners.prod J J)
local notation "V" => (ModelWithCorners.prod P 𝓘(ℂ,F))


private theorem connected_inverse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsClosedMap f) (h : ∀ y, IsConnected (f ⁻¹' {y}))
    {s : Set Y} (hs : IsConnected s) : IsConnected (f ⁻¹' s) := by
  have surj : Function.Surjective f := fun y => (h y).nonempty
  refine ⟨hs.nonempty.preimage' (by rw [range_eq_univ.mpr surj];exact subset_univ _),?_⟩
  apply isPreconnected_closed_iff.mpr
  intro u v hu hv hc h₁ h₂
  have cov : s ⊆ f '' u ∪ f '' v := by
    intro y hy
    obtain ⟨x,rfl⟩ := surj y
    rcases hc (show x ∈ f ⁻¹' s from hy) with hxu|hxv
    · exact Or.inl ⟨x,hxu,rfl⟩
    · exact Or.inr ⟨x,hxv,rfl⟩
  obtain ⟨x,hx,hxu⟩ := h₁
  obtain ⟨y,hy,hyv⟩ := h₂
  obtain ⟨z,hz,⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ :=
    (isPreconnected_closed_iff.mp hs.isPreconnected) (f '' u) (f '' v)
      (hf u hu) (hf v hv) cov ⟨f x,hx,x,hxu,rfl⟩ ⟨f y,hy,y,hyv,rfl⟩
  have sub : f ⁻¹' {z} ⊆ f ⁻¹' s := preimage_mono (singleton_subset_iff.mpr hz)
  obtain ⟨w,hw,he⟩ := (isPreconnected_closed_iff.mp (h z).isPreconnected)
    u v hu hv (sub.trans hc) ⟨a,ea,ha⟩ ⟨b,eb,hb⟩
  exact ⟨w,sub hw,he⟩

theorem proj_fiber_connected (x : S × Square.Torus) : IsConnected (A.proj ⁻¹' {x}) := by
  let i := A.core.indexAt x
  let e := A.product i
  let j : Sphere → A.Projective := fun p => e.symm (x,p)
  have hi : x ∈ A.domain i := A.core.mem_baseSet_at x
  have hj : Continuous j := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hp : (x,p) ∈ e.target := ⟨hi,mem_univ _⟩
    exact (e.continuousAt_symm hp).comp (continuousAt_const.prodMk continuousAt_id)
  have he : range j = A.proj ⁻¹' {x} := by
    ext p
    constructor
    · rintro ⟨w,rfl⟩
      rfl
    intro hp
    have h : p ∈ e.source := by
      change A.proj p = x at hp
      change A.proj p ∈ A.domain i
      rwa [hp]
    refine ⟨(e p).2,?_⟩
    change A.proj p = x at hp
    change e.symm (x,(e p).2) = p
    rw [← hp]
    exact e.left_inv h
  rw [← he]
  exact isConnected_range hj

local instance torusConnected : ConnectedSpace Square.Torus :=
  Square.covering.surjective.connectedSpace Square.covering.continuous

variable [T2Space S]

theorem proj_connected_inverse {s : Set (S × Square.Torus)} (hs : IsConnected s) :
    IsConnected (A.proj ⁻¹' s) := by
  let : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  exact connected_inverse A.proj_proper.isClosedMap A.proj_fiber_connected hs

theorem base_fiber_connected (s : S) : IsConnected (A.base ⁻¹' {s}) := by
  have he : A.base ⁻¹' {s} = A.proj ⁻¹' ({s} ×ˢ (univ : Set Square.Torus)) := by
    ext p
    simp [base]
  rw [he]
  exact A.proj_connected_inverse ((isConnected_singleton (x := s)).prod
    (isConnected_univ (α := Square.Torus)))

instance projectiveConnected [ConnectedSpace S] : ConnectedSpace A.Projective :=
  connectedSpace_iff_univ.mpr (A.proj_connected_inverse isConnected_univ)

end Atlas
end NonlinearBKNMorphism.Polarized.Jumping.Ruled
