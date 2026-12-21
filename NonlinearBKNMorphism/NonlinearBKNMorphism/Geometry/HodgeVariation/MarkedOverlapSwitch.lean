import NonlinearBKNMorphism.Geometry.HodgeVariation.UnmarkedPatchExtension
import NonlinearBKNMorphism.Geometry.HodgeVariation.SmoothChartPaths
import Mathlib.Topology.Algebra.MulAction

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedPatch
open MarkedGluing MarkedPoints

universe u v
variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}

section SetMaps
variable {A B C T : Type*}

def overlap (α : A → T) (β : B → T) := α ⁻¹' range β

def switch (α : A → T) (β : B → T) (b : B) (x : A) : B := by
  classical
  exact if h : x ∈ overlap α β then Classical.choose (show ∃ y, β y = α x from h) else b

theorem switch_spec {α : A → T} {β : B → T} (b : B) {x : A} (hx : x ∈ overlap α β) :
    β (switch α β b x) = α x := by
  rw [switch,dite_eq_left hx]
  exact Classical.choose_spec (show ∃ y, β y = α x from hx)

theorem switch_mem {α : A → T} {β : B → T} (b : B) {x : A} (hx : x ∈ overlap α β) :
    switch α β b x ∈ overlap β α :=
  ⟨x,(switch_spec b hx).symm⟩

theorem switch_left {α : A → T} {β : B → T} (a : A) (b : B)
    (inj : Function.Injective α) {x : A} (hx : x ∈ overlap α β) :
    switch β α a (switch α β b x) = x :=
  inj ((switch_spec a (switch_mem b hx)).trans (switch_spec b hx))

/-- The change of parameters is canonical even on a triple overlap. -/
theorem switch_cocycle {α : A → T} {β : B → T} {γ : C → T} (b : B) (c : C)
    (inj : Function.Injective γ) {x : A} (hβ : x ∈ overlap α β) (hγ : x ∈ overlap α γ) :
    switch β γ c (switch α β b x) = switch α γ c x := by
  have hm : switch α β b x ∈ overlap β γ :=
    ⟨switch α γ c x,(switch_spec c hγ).trans (switch_spec b hβ).symm⟩
  exact inj ((switch_spec c hm).trans ((switch_spec b hβ).trans (switch_spec c hγ).symm))

end SetMaps

variable {A B : Type*} {X Y : Type u} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y]
  {p : X → A} {q : Y → B}
  [∀ a, ChartedSpace ℂ (Fiber p a)] [∀ b, ChartedSpace ℂ (Fiber q b)]
  {m : ∀ a, S ≃ₜ Fiber p a} {n : ∀ b, S ≃ₜ Fiber q b}

def Extends (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [ChartedSpace V A] [ChartedSpace W B]
    (o : SurfaceOrientation S) (m : ∀ a, S ≃ₜ Fiber p a) (n : ∀ b, S ≃ₜ Fiber q b) : Prop :=
  ∀ (x : A) (y : B) (f : Fiber p x ≃ₜ Fiber q y), HolomorphicMap f → HolomorphicMap f.symm →
    Nonempty (Extension V W o m n f)

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [ChartedSpace V A] [ChartedSpace W B]
  [IsManifold 𝓘(ℝ,V) ∞ A] [IsManifold 𝓘(ℝ,W) ∞ B]

omit [IsManifold 𝓘(ℝ,W) ∞ B] in
theorem open_and_holomorphic
    (hx : ∀ a, ComplexAtlas (Fiber p a)) (hy : ∀ b, ComplexAtlas (Fiber q b))
    (ext : Extends V W o m n)
    (inj : Function.Injective (classifier o hy n)) (b : B) :
    IsOpen (overlap (classifier o hx m) (classifier o hy n)) ∧
    ContMDiffOn 𝓘(ℂ,V) 𝓘(ℂ,W) 1 (switch (classifier o hx m) (classifier o hy n) b)
      (overlap (classifier o hx m) (classifier o hy n)) := by
  let α := classifier o hx m
  let β := classifier o hy n
  have localResult (x : A) (hx' : x ∈ overlap α β) :
      overlap α β ∈ 𝓝 x ∧ ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,W) 1 (switch α β b) x := by
    obtain ⟨y,he⟩ := hx'
    obtain ⟨f⟩ := class_eq.mp he.symm
    obtain ⟨E⟩ := ext x y f.e f.hol f.inv
    have hm : ∀ᶠ z in 𝓝 x, α z = β (E.base z) := E.nearbyClass hx hy f.marked
    refine ⟨hm.mono (fun z h => ⟨E.base z,h.symm⟩),?_⟩
    apply (E.analytic x E.mem).congr_of_eventuallyEq
    filter_upwards [hm] with z hz
    exact inj ((switch_spec b (show z ∈ overlap α β from ⟨E.base z,hz.symm⟩)).trans hz)
  exact ⟨isOpen_iff_mem_nhds.mpr fun x h => (localResult x h).1,
    fun x h => (localResult x h).2.contMDiffWithinAt⟩

/-- The elementary chart criterion applied to two marked families.
Extension is required only for unmarked biholomorphisms of single
fibers, and only over a neighborhood of the chosen source point. -/
theorem transitionOfInjection
    (hx : ∀ a, ComplexAtlas (Fiber p a)) (hy : ∀ b, ComplexAtlas (Fiber q b))
    (h₁ : Extends V W o m n) (h₂ : Extends W V o n m)
    (ia : Function.Injective (classifier o hx m)) (ib : Function.Injective (classifier o hy n))
    (a : A) (b : B) :
    ∃ e : OpenPartialHomeomorph A B,
      e.source = overlap (classifier o hx m) (classifier o hy n) ∧
      e.target = overlap (classifier o hy n) (classifier o hx m) ∧
      (∀ x ∈ e.source, classifier o hy n (e x) = classifier o hx m x) ∧
      ContMDiffOn 𝓘(ℂ,V) 𝓘(ℂ,W) 1 e e.source ∧
      ContMDiffOn 𝓘(ℂ,W) 𝓘(ℂ,V) 1 e.symm e.target := by
  let α := classifier o hx m
  let β := classifier o hy n
  obtain ⟨hs,hf⟩ := open_and_holomorphic hx hy h₁ ib b
  obtain ⟨ht,hg⟩ := open_and_holomorphic hy hx h₂ ia a
  let e : PartialEquiv A B := {
    toFun := switch α β b
    invFun := switch β α a
    source := overlap α β
    target := overlap β α
    map_source' := fun _ h => switch_mem b h
    map_target' := fun _ h => switch_mem a h
    left_inv' := fun _ h => switch_left a b ia h
    right_inv' := fun _ h => switch_left b a ib h
  }
  exact ⟨⟨⟨e,hf.continuousOn,hg.continuousOn⟩,hs,ht⟩,
    rfl,rfl,fun _ h => switch_spec b h,hf,hg⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedPatch
end
