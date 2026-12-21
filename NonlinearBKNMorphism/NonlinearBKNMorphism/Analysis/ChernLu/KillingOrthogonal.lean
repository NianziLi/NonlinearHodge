import NonlinearBKNMorphism.Analysis.ChernLu.KillingToledo

/-!
# Orthogonality of the semisimple factors

An equivariant endomorphism is symmetric for the Killing form.
It is also symmetric for the pullback of the invariant metric.
Indeed, the Killing dual Z of the symplectic cocycle acts invertibly
on the quotient. Both Z and its image under the endomorphism belong
to the isotropy algebra and act by skew endomorphisms there.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Filter Bochner Coupling.Global Coupling.Associated Semisimple NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology InnerProductSpace

attribute [local instance high] InnerProductSpace.complexToReal

universe u

variable {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]

namespace Semisimple

open LieAlgebra

theorem centroid_killing {A : E →L[ℝ] E}
    (he : ∀ g : G, ∀ x : E, A (adjoint E g x) = adjoint E g (A x)) (x y : E) :
    killing G E (A x) y = killing G E x (A y) := by
  let _ := tangentRing G E
  let _ := tangentAlgebra G E
  change killingForm ℝ E (A x) y = killingForm ℝ E x (A y)
  have h₁ : ad ℝ E (A x) = (ad ℝ E x).comp A.toLinearMap := by
    ext b
    change Semisimple.bracket G E (A x) b = Semisimple.bracket G E x (A b)
    rw [bracket_apply,bracket_apply,centroid_swap he]
  have h₂ : ad ℝ E (A y) = A.toLinearMap.comp (ad ℝ E y) := by
    ext b
    change Semisimple.bracket G E (A y) b = A (Semisimple.bracket G E y b)
    rw [bracket_apply,bracket_apply,centroid_swap he,centroid he]
  rw [killingForm_apply_apply,killingForm_apply_apply,h₁,h₂]
  rfl

theorem killing_dual (hG : GroupSemisimple G E) (χ : E →L[ℝ] ℝ) :
    ∃ Z : E, ∀ a b : E, killing G E (commutator G Z a) b = χ (commutator G a b) := by
  let _ := tangentRing G E
  let _ := tangentAlgebra G E
  let _ : LieAlgebra.IsSemisimple ℝ E := hG
  let e := (killingForm ℝ E).toDual (IsKilling.killingForm_nondegenerate ℝ E)
  let Z := e.symm χ.toLinearMap
  have h (v : E) : killingForm ℝ E Z v = χ v := DFunLike.congr_fun (e.apply_symm_apply _) v
  have he (a b : E) : commutator G a b = ⁅a,b⁆ := (bracket_apply G E a b).symm
  refine ⟨Z,?_⟩
  intro a b
  rw [he,he]
  change killingForm ℝ E ⁅Z,a⁆ b = _
  exact (LieModule.traceForm_apply_lie_apply ℝ E E Z a b).trans (h _)

end Semisimple

namespace HomogeneousOrbit

variable {Y : ComplexManifold.{u}} {η : Subfibrations.TwoForm Y.model Y.carrier}
    (P : HomogeneousOrbit G E η)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)
    (hd : Subfibrations.ClosedTwo η) (hG : GroupSemisimple G E)
    (hk : IsCompact (P.isotropy : Set G))

local instance : FiniteDimensional ℝ Y.model := Module.Finite.trans (R := ℝ) ℂ Y.model

omit [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E] in
theorem vertical_iff (a : E) :
    P.projection hη a = 0 ↔ D E Y.model P.π 1 a = 0 := by
  change unitary η hη (P.π 1) _ = 0 ↔ _
  exact map_eq_zero_iff _ (unitary η hη (P.π 1)).injective

include hd hG hk in
theorem central_surjective :
    ∃ Z : E, P.projection hη Z = 0 ∧
      Function.Surjective (fun a => P.projection hη (commutator G Z a)) := by
  let p := P.projection hη
  obtain ⟨Z,hZ⟩ := killing_dual hG (P.functional hG hη.1 hd)
  let L := Semisimple.bracket G E Z
  have he (a b : E) : killing G E (L a) b = ⟪Complex.I • p a,p b⟫_ℝ := by
    unfold L
    rw [bracket_apply,hZ,P.on_bracket]
    exact (P.projection_form hη a b).symm
  have hker (a : E) (ha : p (L a) = 0) : p a = 0 := by
    have h₀ : L a = 0 := by
      by_contra hn
      have hh := P.killing_negative hG hk (L a) ((P.vertical_iff hη _).mp ha) hn
      rw [he,ha,inner_zero_right] at hh
      exact lt_irrefl _ hh
    obtain ⟨b,hb⟩ := P.projection_surjective hη (Complex.I • p a)
    change p b = _ at hb
    have h := he a b
    rw [h₀,map_zero,zero_apply,hb] at h
    exact (smul_eq_zero.mp (inner_self_eq_zero.mp h.symm)).resolve_left Complex.I_ne_zero
  refine ⟨Z,hker Z ?_,?_⟩
  · have h₀ : (2 : ℝ) • L Z = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp (CartanPair.anti_bracket Z Z)
    rw [(smul_eq_zero.mp h₀).resolve_left (by norm_num),map_zero]
  · let T := (p.comp L).toLinearMap
    have hle : LinearMap.ker T ≤ LinearMap.ker p.toLinearMap := fun a ha => hker a ha
    have hf := Submodule.finrank_mono hle
    have h₁ := T.finrank_range_add_finrank_ker
    have h₂ := p.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (show Function.Surjective p.toLinearMap from
      P.projection_surjective hη),finrank_top] at h₂
    have hs : Function.Surjective T :=
      LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le _) (by omega)))
    intro y
    obtain ⟨x,hx⟩ := hs y
    exact ⟨x,by change p (commutator G Z x) = y; rw [← bracket_apply]; exact hx⟩

def originMetric : E →L[ℝ] E →L[ℝ] ℝ :=
  let p := P.projection hη
  ((ContinuousLinearMap.compL ℝ E (Model Y.model) ℝ).flip p).comp ((innerSL ℝ).comp p)

omit [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E] in
theorem originMetric_apply (x y : E) :
    P.originMetric hη x y = ⟪P.projection hη x,P.projection hη y⟫_ℝ := rfl

variable (ho : P.Holomorphic)

omit [FiniteDimensional ℝ E] in
include ho in
theorem originMetric_invariant (g : G) (hg : g ∈ P.isotropy) (x y : E) :
    P.originMetric hη (adjoint E g x) (adjoint E g y) = P.originMetric hη x y := by
  have hi : P.π g⁻¹ = P.π 1 := P.isotropy.inv_mem hg
  have he := P.generator_inner ho hη x y g⁻¹
  rw [hi,inv_inv,P.generator_center,P.generator_center] at he
  rw [P.originMetric_apply,P.originMetric_apply,real_inner_eq_re_inner ℂ,
    real_inner_eq_re_inner ℂ,← he]
  rfl

include hd hG hk ho in
theorem centroid_metric {A : E →L[ℝ] E}
    (he : ∀ g : G, ∀ x : E, A (adjoint E g x) = adjoint E g (A x)) (x y : E) :
    P.originMetric hη (A x) y = P.originMetric hη x (A y) := by
  obtain ⟨Z,hZ,hs⟩ := P.central_surjective hη hd hG hk
  obtain ⟨z,hz⟩ := hs (P.projection hη x)
  let p := P.projection hη
  change p (commutator G Z z) = p x at hz
  have h : p (A (commutator G Z z)) = p (A x) := by
    have hn : p (commutator G Z z - x) = 0 := by rw [map_sub,hz,sub_self]
    have h₁ := P.centroid_vertical hη hd hG he hn
    rw [map_sub A,map_sub] at h₁
    exact sub_eq_zero.mp h₁
  have hi := P.originMetric_invariant hη ho
  have h₁ := P.vertical_skew _ hi ((P.vertical_iff hη _).mp
    (P.centroid_vertical hη hd hG he hZ)) z y
  have h₂ := P.vertical_skew _ hi ((P.vertical_iff hη _).mp hZ) z (A y)
  rw [centroid_swap he,centroid_swap he,centroid he Z z] at h₁
  have h₃ := add_right_cancel (h₁.trans h₂.symm)
  unfold p at h hz
  rw [P.originMetric_apply,P.originMetric_apply,h,hz] at h₃
  exact h₃

end HomogeneousOrbit
end NonlinearBKNMorphism.ChernLu.Normal
