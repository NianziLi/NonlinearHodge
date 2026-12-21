import NonlinearBKNMorphism.Analysis.ChernLu.CartanCurvature

/-!
# The central element giving the Toledo functional

The invariant form identifies the primitive of the orbit cocycle with
a unique Lie algebra element. Its bracket acts by the complex structure
on the tangent directions and vanishes on the stabilizer.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Bochner Coupling.Global Coupling.Associated Semisimple NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff InnerProductSpace

attribute [local instance high] InnerProductSpace.complexToReal

namespace CartanPair

variable {G E V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {p : E →L[ℝ] V} (A : CartanPair G p)

theorem nondegenerate : Function.Injective A.B := by
  intro x y h
  have hh (v : E) : A.B (x-y) v = 0 := by rw [map_sub A.B,h,sub_self,zero_apply]
  have hz : p (x-y) = 0 := by
    have hu := hh (A.i (p (x-y)))
    rw [A.symmetric,A.metric] at hu
    exact inner_self_eq_zero.mp hu
  by_contra hn
  exact (A.negative _ hz (sub_ne_zero.mpr hn)).ne (hh _)

theorem central_element (χ : E →L[ℝ] ℝ)
    (hχ : ∀ a b : E, χ (commutator G a b) = ⟪Complex.I • p a,p b⟫_ℝ) :
    ∃! Z : E, χ = A.B Z ∧ p Z = 0 ∧
      ∀ a, commutator G Z a = A.i (Complex.I • p a) := by
  have hd : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _).finrank_eq]
    simp
  have hs : Function.Surjective A.B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := A.B.toLinearMap) hd).mp A.nondegenerate
  obtain ⟨Z,hZ⟩ := hs χ
  have he (a : E) : commutator G Z a = A.i (Complex.I • p a) := by
    apply A.nondegenerate
    ext b
    rw [← bracket_apply,A.assoc,bracket_apply,hZ,hχ,A.metric]
  have hz : p Z = 0 := by
    have hx : commutator G Z Z = 0 := by
      have h : (2 : ℝ) • commutator G Z Z = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp (commutator_swap _ _)
      exact (smul_eq_zero.mp h).resolve_left (by norm_num)
    have hu := congrArg p (he Z)
    rw [hx,map_zero,A.right] at hu
    exact (smul_eq_zero.mp hu.symm).resolve_left Complex.I_ne_zero
  exact ⟨Z,⟨hZ.symm,hz,he⟩,fun z h => A.nondegenerate (h.1.symm.trans hZ.symm)⟩

end CartanPair

namespace HomogeneousOrbit

universe u

variable {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]
    {Y : ComplexManifold.{u}} {η : Subfibrations.TwoForm Y.model Y.carrier}
    (P : HomogeneousOrbit G E η)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)
    (hd : Subfibrations.ClosedTwo η)
    (A : CartanPair G (P.projection hη)) (hG : GroupSemisimple G E)

local instance : FiniteDimensional ℝ Y.model := Module.Finite.trans (R := ℝ) ℂ Y.model

theorem character_formula :
    ∃! Z : E, (P.character hG hη.1 hd).χ = A.B Z ∧
      D E Y.model P.π 1 Z = 0 ∧
      (∀ a, D E Y.model P.π 1 a = 0 → commutator G Z a = 0) ∧
      ∀ v, commutator G Z (A.i v) = A.i (Complex.I • v) := by
  obtain ⟨Z,⟨hZ,hp,he⟩,_⟩ := A.central_element (P.functional hG hη.1 hd)
    (fun a b => (P.on_bracket hG hη.1 hd a b).trans (P.projection_form hη a b).symm)
  have hv (a : E) : P.projection hη a = 0 ↔ D E Y.model P.π 1 a = 0 := by
    change unitary η hη (P.π 1) (D E Y.model P.π 1 a) = 0 ↔ _
    exact map_eq_zero_iff _ (unitary η hη (P.π 1)).injective
  refine ⟨Z,⟨hZ,(hv _).mp hp,?_,?_⟩,fun z h => A.nondegenerate (h.1.symm.trans hZ)⟩
  · intro a ha
    rw [he,(hv _).mpr ha,smul_zero,map_zero]
  · intro v
    rw [he,A.right]

end HomogeneousOrbit
end NonlinearBKNMorphism.ChernLu.Normal
