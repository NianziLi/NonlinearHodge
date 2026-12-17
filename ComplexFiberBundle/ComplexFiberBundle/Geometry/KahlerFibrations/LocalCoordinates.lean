import Mathlib.Topology.OpenPartialHomeomorph.Basic

open Set Filter Topology

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

/-- Continuous inverse germs give an open chart without changing the
underlying functions away from the chosen neighborhoods. -/
theorem localCoordinates {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {g : Y → X} {x : X} {y : Y} (hf : f x = y) (hg : g y = x)
    (cf : ∀ᶠ p in 𝓝 x, ContinuousAt f p) (cg : ∀ᶠ q in 𝓝 y, ContinuousAt g q)
    (left : ∀ᶠ p in 𝓝 x, g (f p) = p) (right : ∀ᶠ q in 𝓝 y, f (g q) = q) :
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧
      (∀ p, e p = f p) ∧ ∀ q, e.symm q = g q := by
  obtain ⟨A,hA,hoA,hx⟩ := _root_.eventually_nhds_iff.mp (cf.and left)
  obtain ⟨B,hB,hoB,hy⟩ := _root_.eventually_nhds_iff.mp (cg.and right)
  let e : OpenPartialHomeomorph X Y := {
    toFun := f
    invFun := g
    source := A ∩ f ⁻¹' B
    target := B ∩ g ⁻¹' A
    map_source' := fun p h => ⟨h.2,show g (f p) ∈ A by rw [(hA p h.1).2]; exact h.1⟩
    map_target' := fun q h => ⟨h.2,show f (g q) ∈ B by rw [(hB q h.1).2]; exact h.1⟩
    left_inv' := fun p h => (hA p h.1).2
    right_inv' := fun q h => (hB q h.1).2
    open_source := isOpen_iff_mem_nhds.mpr (fun p h =>
      inter_mem (hoA.mem_nhds h.1) ((hA p h.1).1 (hoB.mem_nhds h.2)))
    open_target := isOpen_iff_mem_nhds.mpr (fun q h =>
      inter_mem (hoB.mem_nhds h.1) ((hB q h.1).1 (hoA.mem_nhds h.2)))
    continuousOn_toFun := fun p h => (hA p h.1).1.continuousWithinAt
    continuousOn_invFun := fun q h => (hB q h.1).1.continuousWithinAt }
  have h : y ∈ e.target := ⟨hy,show g y ∈ A by rwa [hg]⟩
  refine ⟨e,⟨hx,show f x ∈ B by rw [hf]; exact h.1⟩,fun _ => rfl,fun _ => rfl⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
