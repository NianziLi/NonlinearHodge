import NonlinearBKNMorphism.Geometry.Correspondence.PrimitiveExtension
import NonlinearBKNMorphism.Geometry.Correspondence.PrimitivePaths
import NonlinearBKNMorphism.Geometry.Correspondence.PrimitivePoincare

/-!
Global exactness of a smooth closed real one-form on a compact manifold
with connected local lower links. The primitive is normalized by vanishing
on the entire local minimum set.
-/

noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff

namespace NonlinearBKNMorphism.Primitive

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X]

open Coupling.Global

variable {η : X → E →L[ℝ] ℝ} {a : Potential X} {f : X → ℝ} {M : Set X}

theorem Potential.Represents.constant (ha : a.Represents η)
    (hz : ∀ x ∈ M, η x = 0) (hp : LocalPaths E M) :
    ∀ x ∈ M, ∀ᶠ y in 𝓝[M] x, a.g x y = a.g x x := by
  intro x hx
  apply hp.constant hx
  filter_upwards [(a.isOpen x).eventually_mem (a.mem x)] with y hy hm
  have hd := (ha x y hy).2
  rwa [hz y hm] at hd

/-- A topological primitive is smooth and has the prescribed differential
because each local comparison adds only a constant. -/
theorem Potential.Represents.regular (ha : a.Represents η) {G : X → ℝ}
    (hG : ∀ i x, x ∈ a.U i → ∀ᶠ y in 𝓝 x, G y - a.g i y = G x - a.g i x) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ G ∧ ∀ x, D E ℝ G x = η x := by
  have h (x : X) : G =ᶠ[𝓝 x] (a.g x + fun _ => G x - a.g x x) := by
    filter_upwards [hG x x (a.mem x)] with y hy
    change G y = a.g x y + (G x - a.g x x)
    linarith
  constructor
  · intro x
    exact ((ha x x (a.mem x)).1.add contMDiffAt_const).congr_of_eventuallyEq (h x)
  · intro x
    have hc := hasMFDerivAt_const (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ)) (G x - a.g x x) x
    have hd := (ha x x (a.mem x)).2.add hc
    have he := (hd.congr_of_eventuallyEq_abuse (h x)).mfderiv
    erw [add_zero (η x)] at he
    exact he

/-- Exactness for a closed real one-form. All derivatives in the conclusion
are manifold derivatives. No choice of a primitive is required as input. -/
theorem ClosedOne.exact [IsManifold 𝓘(ℝ,E) ∞ X] [CompactSpace X] [T2Space X]
    (hη : ClosedOne η) (hf : Continuous f) (hM : IsClosed M) (h : Good f M)
    (hz : ∀ x ∈ M, η x = 0) (hp : LocalPaths E M) :
    ∃ G : X → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ G ∧
      (∀ x, D E ℝ G x = η x) ∧ ∀ x ∈ M, G x = 0 := by
  obtain ⟨a,ha⟩ := hη.potential
  obtain ⟨G,hzero,hG⟩ := a.exists_primitive hf hM h (ha.constant hz hp)
  obtain ⟨hs,hd⟩ := ha.regular hG
  exact ⟨G,hs,hd,hzero⟩

end NonlinearBKNMorphism.Primitive
