import NonlinearBKNMorphism.Geometry.Correspondence.CompleteCoordinates
import NonlinearBKNMorphism.Geometry.Correspondence.LinearOrbits
import NonlinearBKNMorphism.Geometry.Correspondence.SectionFiniteness
import NonlinearBKNMorphism.Geometry.Correspondence.SectionMatrices

/-!
# Automorphisms preserving the hyperplane line bundle

Express a pullback isomorphism in affine trivializations of O(1).
It induces a weighted pullback on all global holomorphic sections.
The dual matrices act on the complete embedding, and projection
recovers regular orbit coordinates for the original embedding.
-/

noncomputable section
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles
open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow
open LinearSlice AffineCoordinates Equivariance JointAuxiliary
open scoped Manifold ContDiff Topology
open Filter Set

namespace NonlinearBKNMorphism.ProjectiveMonodromy

universe u
variable {I J : Type} [Fintype I] [Fintype J] {Y : ComplexManifold.{u}}
    {K : KahlerBase.{u}} {L M : ReductiveOfKahlerType K}

/-- A holomorphic isomorphism from the pullback of O(1) to O(1).
The scalar is recorded using the possibly discontinuous lifts.
Its expression in the indicated local trivializations is holomorphic. -/
def Coordinates.LineLift (c : Coordinates Y I)
    (f : Y.carrier → Y.carrier) (a : Y.carrier → ℂ) : Prop :=
  (∀ x, a x ≠ 0) ∧
    ∀ x, ∀ U W : V I →L[ℂ] ℂ, U (c.lift x) ≠ 0 → W (c.lift (f x)) ≠ 0 →
      MDifferentiableAt 𝓘(ℂ,Y.model) 𝓘(ℂ,ℂ)
        (fun y => a y * W (c.lift (f y)) / U (c.lift y)) x

theorem Coordinates.LineLift.pull {c : Coordinates Y I}
    {f : Y.carrier → Y.carrier} {a : Y.carrier → ℂ} (h : c.LineLift f a)
    (hf : MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) f)
    (s : Y.carrier → ℂ) (hs : s ∈ c.sections) :
    (fun x => a x * s (f x)) ∈ c.sections := by
  intro x U hu
  let W := innerSL ℂ (c.lift (f x))
  have hw : W (c.lift (f x)) ≠ 0 := inner_self_ne_zero.mpr (c.nonzero _)
  have hd := (c.section_diff hs _ W hw).comp x (hf x)
  apply ((h.2 x U W hu hw).mul hd).congr_of_eventuallyEq
  filter_upwards [(hf x).continuousAt.eventually ((c.open_nonzero W).eventually_mem hw)] with y hy
  change a y * s (f y) / U (c.lift y) =
    (a y * W (c.lift (f y)) / U (c.lift y)) * (s (f y) / W (c.lift (f y)))
  change W (c.lift (f y)) ≠ 0 at hy
  rw [div_mul_eq_mul_div,mul_assoc,mul_comm (W _),div_mul_cancel₀ _ hy]

/-- Each automorphism preserves the hyperplane bundle up to isomorphism.
No linearization of the group action on that bundle is specified. -/
def Polarized (L : ReductiveOfKahlerType K) (c : Coordinates L.Y I) : Prop :=
  ∀ g : L.G.Points, ∃ a, c.LineLift (L.act g) a

namespace Polarized

variable {c : Coordinates L.Y I} (h : Polarized L c)

theorem complete_element (b : Module.Basis J ℂ c.sections) (g : L.G.Points)
    {a : L.Y.carrier → ℂ} (ha : c.LineLift (L.act g) a) :
    ∃ R : (J → ℂ) ≃ₗ[ℂ] (J → ℂ), ∀ x, R ((c.completeEmbedding b).lift x).ofLp =
      a x • ((c.completeEmbedding b).lift (L.act g x)).ofLp := by
  have hf : MDifferentiable 𝓘(ℂ,L.Y.model) 𝓘(ℂ,L.Y.model) (L.act g) :=
    (show ComplexManifold.HolomorphicMap L.Y L.Y from (L.action g).asIso.hom).holomorphic
  have hg : Function.Surjective (L.act g) := by
    intro y
    refine ⟨L.act g⁻¹ y,?_⟩
    have he : L.act g (L.act g⁻¹ y) = L.act (g*g⁻¹) y := by
      unfold ReductiveOfKahlerType.act
      rw [map_mul]
      rfl
    rw [he,mul_inv_cancel]
    unfold ReductiveOfKahlerType.act
    rw [map_one]
    rfl
  exact section_matrix b (L.act g) hg a ha.1 (ha.pull hf)

include h in
theorem complete_linear (b : Module.Basis J ℂ c.sections) :
    LinearOrbits L (c.completeEmbedding b) := by
  intro g
  obtain ⟨a,ha⟩ := h g
  obtain ⟨R,hR⟩ := complete_element b g ha
  exact ⟨R,fun x => ⟨a x,ha.1 x,hR x⟩⟩

theorem regular_of_complete (b : Module.Basis J ℂ c.sections)
    (hR : LinearOrbits L (c.completeEmbedding b)) : RegularOrbits (L := L) c := by
  let e := WithLp.linearEquiv 2 ℂ (I → ℂ)
  let d := WithLp.linearEquiv 2 ℂ (J → ℂ)
  let P := e.toLinearMap.comp ((c.completeProjection b).toLinearMap.comp d.symm.toLinearMap)
  intro y
  apply linear_coordinates (hR.regular y) P
  intro g
  refine ⟨1,one_ne_zero,?_⟩
  rw [one_smul]
  exact congrArg (fun v => v.ofLp) (c.completeProjection_lift b (L.act g y))

include h in
theorem regular [CompactSpace L.Y.carrier] : RegularOrbits (L := L) c := by
  let _ := c.finite_sections
  let b := Module.finBasis ℂ c.sections
  exact regular_of_complete b (h.complete_linear b)

end Polarized
end NonlinearBKNMorphism.ProjectiveMonodromy
