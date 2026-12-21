import NonlinearBKNMorphism.Analysis.Schwarz.Relative
import NonlinearBKNMorphism.Analysis.Schwarz.Local
import NonlinearBKNMorphism.Geometry.FlatBundles.HolomorphicMonodromy

/-!
# Holomorphic equivariant maps and monodromy fixed points

For a flat associated bundle we represent sections by equivariant maps on
the connected cover. We use the complex manifolds and holomorphic maps of
the companion paper.
-/

noncomputable section

open NonlinearHodge.PaperGeometry
open scoped Manifold

namespace NonlinearBKNMorphism.Schwarz

universe u

variable (Γ : Type*) [Group Γ] (P Y : ComplexManifold.{u})
    [MulAction Γ P.carrier] [MulAction Γ Y.carrier]

/-- Holomorphic sections, expressed by their lifts to the covering. -/
abbrev EquivariantSection :=
  {f : ComplexManifold.HolomorphicMap P Y // ∀ (γ : Γ) x, f (γ • x) = γ • f x}

variable [PreconnectedSpace P.carrier]

/-- Evaluation at a lift of the base point and its inverse, the constant
equivariant map. -/
def equivariantEquivFixed (x₀ : P.carrier)
    (hz : ∀ f : EquivariantSection Γ P Y, ∀ x,
      mfderiv 𝓘(ℂ, P.model) 𝓘(ℂ, Y.model) f.val x = 0) :
    EquivariantSection Γ P Y ≃ MulAction.fixedPoints Γ Y.carrier where
  toFun f := ⟨f.val x₀, fun γ => by
    rw [← f.property]
    exact (locallyConstant_of_zero f.val.holomorphic (hz f)).apply_eq_of_preconnectedSpace _ _⟩
  invFun y := ⟨⟨fun _ => y.val, mdifferentiable_const⟩, fun γ _ => (y.property γ).symm⟩
  left_inv f := by
    apply Subtype.ext
    apply ComplexManifold.HolomorphicMap.ext
    intro x
    exact (locallyConstant_of_zero f.val.holomorphic (hz f)).apply_eq_of_preconnectedSpace x₀ x
  right_inv _ := rfl

variable {M E V ι : Type*} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 2 M]
  [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Corollary 3.22 in the equivariant description of sections. The input
records the vertical differential in local frames on the cover and the
Chern–Lu identity on the base. The source and target frames may be chosen
separately at every point of the cover. -/
def fixedPointsOfCurvature (x₀ : P.carrier)
    (π : P.carrier → M) (B : M → Module.Basis ι ℂ E) (hM : CompactSpace M)
    {μ κ : ℝ} (hm : 0 ≤ μ) (hk : 0 ≤ κ) (hpos : 0 < μ + κ)
    (h : ∀ f : EquivariantSection Γ P Y,
      ∃ (v : M → ι → V) (T : M → KahlerTensor V) (grad base : M → ℝ),
        (∀ x : P.carrier, ∃ (C : Module.Basis ι ℂ P.model) (U : Y.model ≃ₗ[ℂ] V),
          ∀ i, U (mfderiv 𝓘(ℂ, P.model) 𝓘(ℂ, Y.model) f.val x (C i)) = v (π x) i) ∧
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (energy v) ∧
        ChernLu B v grad base (fun p x y => -(T p).K x y) ∧
        (∀ p, 0 ≤ grad p) ∧ (∀ p, μ * energy v p ≤ base p) ∧
        (∀ p x, κ * ‖x‖ ^ 4 ≤ (T p).K x x)) :
    EquivariantSection Γ P Y ≃ MulAction.fixedPoints Γ Y.carrier := by
  apply equivariantEquivFixed Γ P Y x₀
  intro f x
  obtain ⟨v, T, grad, base, hcol, he, hLu, hg, hb, hf⟩ := h f
  have hz := flatOfCurvature B v T hM he hLu hg hm hb hk hf hpos
  obtain ⟨C, U, hu⟩ := hcol x
  apply ContinuousLinearMap.coe_injective
  apply C.ext
  intro i
  apply U.injective
  change U (mfderiv 𝓘(ℂ, P.model) 𝓘(ℂ, Y.model) f.val x (C i)) = U 0
  rw [hu, hz, map_zero]

end NonlinearBKNMorphism.Schwarz
