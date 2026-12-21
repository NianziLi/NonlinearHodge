import NonlinearBKNMorphism.Examples.Sections.TorusCharts

/-!
# Holomorphic descent data over a base curve and a square elliptic curve

In the frame labelled by `i` the elliptic coordinate is a lift `z` to
the universal cover. Changing to the frame `j` may also replace the lift
by `z + c`, where `c` belongs to the square lattice.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled

open scoped Manifold ContDiff

/-- The matrix cocycle is written from the old frame to the new frame.
The pointwise holomorphy condition tests on constant column vectors. -/
structure Atlas (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] where
  U : S → Set S
  isOpen : ∀ i, IsOpen (U i)
  mem : ∀ s, s ∈ U s
  change : S → S → ℂ → S → ℂ → (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)
  identity : ∀ i s, s ∈ U i → ∀ z v, change i i 0 s z v = v
  comp : ∀ i j k s, s ∈ U i → s ∈ U j → s ∈ U k →
    ∀ c ∈ Examples.Square.lattice, ∀ d ∈ Examples.Square.lattice, ∀ z v,
      change j k d s (z+c) (change i j c s z v) = change i k (c+d) s z v
  hol : ∀ i j s, s ∈ U i → s ∈ U j → ∀ c ∈ Examples.Square.lattice, ∀ z v,
    ContMDiffAt (𝓘(ℂ,ℂ).prod 𝓘(ℂ,ℂ)) 𝓘(ℂ,ℂ × ℂ) ∞
      (fun p : S × ℂ => change i j c p.1 p.2 v) (s,z)

end NonlinearBKNMorphism.Polarized.Jumping.Ruled
