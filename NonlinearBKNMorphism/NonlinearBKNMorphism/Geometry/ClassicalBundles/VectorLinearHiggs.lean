import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorHiggs

/-!
# Linearized Higgs field of the vector bundle

The fiber connection is trivial in each linear frame. Differentiating
the signed infinitesimal action in that frame gives the negative of the
original endomorphism on the fiber.
-/

noncomputable section

open Filter Bundle
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.ClassicalBundles.Vector

namespace Atlas

set_option maxHeartbeats 450000

universe u
variable {B V : Type u} {S ι : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace S] [ChartedSpace B S]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedSpace ℂ B] [IsManifold 𝓘(ℝ,B) ∞ S]
  {A : Atlas B S V ι} {s : S} {i j : ι}

open NzLean.DifferentialGeometry.Lemma232
open NzLean.ComplexGeometry.AssociatedBundle
open NonlinearBKNMorphism.Linearization

namespace Higgs

variable (T : Higgs A)

omit [IsManifold 𝓘(ℝ,B) ∞ S]

/-- The linearized field on the true vertical kernel, obtained by the
same vertical differentiation as the nonlinear construction. -/
def linearized (u : S → V) (s : S) (v : B) : Module.End ℂ (A.Vertical s (u s)) :=
  let e := A.iota s (u s)
  let i := A.indexAt s
  let M := linearHiggs 0 (field (T.part i s v)) (A.localValue u i s) (chartAt B s s)
  e.toLinearMap.comp (M.toLinearMap.comp e.symm.toLinearMap)

theorem linearized_apply (u : S → V) (s : S) (v : B) (z : V) :
    T.linearized u s v (A.iota s (u s) z) = A.iota s (u s) (-(T.action s v z)) := by
  simp only [linearized,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,vectorLinearizedHiggs,T.part_center]
  rfl

theorem linearized_eq (u : S → V) (s : S) (v : B) :
    (A.iota s (u s)).symm.toLinearMap.comp
      ((T.linearized u s v).comp (A.iota s (u s)).toLinearMap) =
        -(T.action s v).toLinearMap := by
  apply LinearMap.ext
  intro z
  change (A.iota s (u s)).symm (T.linearized u s v (A.iota s (u s) z)) = _
  rw [T.linearized_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem linearized_frame (hi : s ∈ A.baseSet i) (u : S → V) (v : B)
    (r : A.Vertical s (u s)) :
    A.readVertical i (T.linearized u s v r) =
      linearHiggs 0 (field (T.part i s v)) (A.localValue u i s)
        (chartAt B s s) (A.readVertical i r) := by
  obtain ⟨z,rfl⟩ := (A.iota s (u s)).surjective r
  rw [T.linearized_apply,read_iota,read_iota,vectorLinearizedHiggs,T.part_center,
    map_neg,neg_apply,T.action_frame hi]

end Higgs
end Atlas
end NonlinearBKNMorphism.ClassicalBundles.Vector
