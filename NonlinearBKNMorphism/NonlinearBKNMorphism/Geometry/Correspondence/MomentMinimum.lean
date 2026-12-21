import NonlinearBKNMorphism.Geometry.Correspondence.CriticalHessian
import NonlinearBKNMorphism.Geometry.Correspondence.LowerLinkHessian
import NonlinearBKNMorphism.Geometry.Correspondence.MinimumPlane
import NonlinearBKNMorphism.Geometry.Correspondence.PrimitiveExtension

/-!
# The bottom set and continuation across level sets

Near a local minimum a Hamiltonian in a linearizing chart has a
plane of minima. At all other points the strictly lower set approaches
from one local component. These alternatives suffice to continue
normalized primitives through all levels.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy

open Filter Set
open scoped Manifold Topology ContDiff

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]

def minima (f : X → ℝ) : Set X := {x | IsLocalMin f x}

omit [NormedSpace ℝ E] in
theorem minima_of_chart (f : X → ℝ) (e : OpenPartialHomeomorph X E)
    {x : X} (hx : x ∈ e.source) : x ∈ minima f ↔ e x ∈ minima (f ∘ e.symm) := by
  change (∀ᶠ y in 𝓝 x, f x ≤ f y) ↔
    (∀ᶠ z in 𝓝 (e x), f (e.symm (e x)) ≤ f (e.symm z))
  rw [e.left_inv hx]
  constructor
  · intro h
    have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      simpa only [e.left_inv hx] using (e.symm.continuousAt (e.map_source hx)).tendsto
    exact ht.eventually h
  · intro h
    filter_upwards [(e.continuousAt hx).eventually h,e.open_source.eventually_mem hx] with y hy hs
    rwa [e.left_inv hs] at hy

theorem lower_component {f : X → ℝ} {x : X} (h : LowerLink f x) :
    x ∈ closure {y | f y < f x} ∧
    ∀ O ∈ 𝓝 x, ∃ W ∈ 𝓝 x, ∀ y ∈ W, f y < f x →
      ∀ z ∈ W, f z < f x → z ∈ connectedComponentIn (O ∩ {w | f w < f x}) y := by
  refine ⟨h.1,fun O ho => ?_⟩
  obtain ⟨V,hv,_,hh⟩ := h.2 O ho
  refine ⟨V,hv,?_⟩
  intro y hy hfy z hz hfz
  obtain ⟨A,hA,ha,hya,hza⟩ := hh y hy z hz hfy hfz
  exact ha.subset_connectedComponentIn hya hA hza

section Atlas
variable [ChartedSpace E X]

/-- Local alternatives measured in the topology of the original space. -/
def BottomOrLower (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (f : X → ℝ) (x : X) : Prop :=
  (x ∈ minima f ∧ ∃ e : OpenPartialHomeomorph X E, x ∈ e.source ∧
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) 1 e.symm (e x) ∧
    ∃ S : Submodule ℝ E, ∀ᶠ y in 𝓝 x, y ∈ minima f ↔ e y ∈ S) ∨
  (LowerLink f x ∧ ∀ᶠ y in 𝓝 x, y ∉ minima f)

variable {f : X → ℝ} (h : ∀ x, BottomOrLower E f x)
include h

theorem minima_closed : IsClosed (minima f) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact ((h x).resolve_left (fun hu => hx hu.1)).2

theorem good_levels : Primitive.Good f (minima f) := by
  intro x
  rcases h x with ⟨hx,_⟩ | ⟨hl,hn⟩
  · have hx' : ∀ᶠ y in 𝓝 x, f x ≤ f y := hx
    refine Or.inl ⟨hx,?_⟩
    filter_upwards [hx',hx'.eventually_nhds] with y hy hu
    exact ⟨hy,fun he => show ∀ᶠ z in 𝓝 y, f y ≤ f z from he.symm ▸ hu⟩
  · exact Or.inr ⟨hn.self_of_nhds,lower_component hl⟩

theorem minima_chart (x : X) (hx : x ∈ minima f) :
    ∃ e : OpenPartialHomeomorph X E, x ∈ e.source ∧
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) 1 e.symm (e x) ∧
      ∃ S : Submodule ℝ E, ∀ᶠ y in 𝓝 x, y ∈ minima f ↔ e y ∈ S :=
  ((h x).resolve_right (fun hr => hr.2.self_of_nhds hx)).2

end Atlas

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {A : E →L[ℂ] E} {Ω : E → E →L[ℝ] E →L[ℝ] ℝ}

/-- In the semipositive case the minimum set itself agrees locally
with the kernel. -/
theorem LinearMoment.bottom (h : LinearMoment f A Ω)
    (hp : ∀ u, A u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) 0 u u) :
    0 ∈ minima f ∧ ∀ᶠ y in 𝓝 0, y ∈ minima f ↔ A y = 0 := by
  let S := LinearMap.ker (A.restrictScalars ℝ).toLinearMap
  obtain ⟨hb,hk⟩ := minimum_plane f S h.smooth h.critical_of_kernel hp
  refine ⟨hb.mono (fun _ h' => h'.1),?_⟩
  filter_upwards [hb,hb.eventually_nhds,hk] with y hy hm hh
  constructor
  · exact fun (hmin : IsLocalMin f y) => hh.mp hmin.fderiv_eq_zero
  · intro hz
    change ∀ᶠ z in 𝓝 y, f y ≤ f z
    rw [hy.2.mpr hz]
    exact hm.mono (fun _ h' => h'.1)

end NonlinearBKNMorphism.ProjectiveMonodromy
