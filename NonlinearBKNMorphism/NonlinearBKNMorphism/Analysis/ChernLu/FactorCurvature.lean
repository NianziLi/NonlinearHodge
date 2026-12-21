import NonlinearBKNMorphism.Analysis.ChernLu.KillingRank

/-!
# The curvature normalization on the given factors

The Cartan triple system has the same irreducible tangent factors
as the homogeneous quotient. In particular the minimum of the
holomorphic sectional curvature can be imposed directly on the
factors of the given Lie algebra decomposition.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.HomogeneousOrbit

open Filter Bochner Coupling.Global Coupling.Associated Semisimple NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology InnerProductSpace

attribute [local instance high] InnerProductSpace.complexToReal

universe u

variable {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]
    {Y : ComplexManifold.{u}} {η : Subfibrations.TwoForm Y.model Y.carrier}
    {P : HomogeneousOrbit G E η}
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)
    (hd : Subfibrations.ClosedTwo η) (hG : GroupSemisimple G E)
    (hk : IsCompact (P.isotropy : Set G))
    {ι : Type*} [DecidableEq ι] [Fintype ι] (L : P.TangentFactors ι)

local instance : FiniteDimensional ℝ Y.model := Module.Finite.trans (R := ℝ) ℂ Y.model

namespace TangentFactors

local notation "V" => Model Y.model
local notation "p" => P.projection hη

omit [Fintype ι] in
theorem ideal (i : ι) (a : E) {b : E} (hb : b ∈ L.space i) :
    commutator G a b ∈ L.space i := by
  let _ := L.internal.chooseDecomposition
  have he := centroid (fun g => factorMap_equivariant L.space (adjoint E g)
    (fun j => L.stable j g) i) a b
  rw [factorMap_id L.space i b hb] at he
  rw [he]
  exact factorMap_mem _ _ _

def tangent (i : ι) : Submodule ℝ V :=
  (L.space i ⊓ P.complement).map (P.projection hη).toLinearMap

/-- The minimum is taken on the unit tangent sphere of each factor,
using the Chern curvature of the given metric. -/
def Normalized : Prop :=
  ∀ i, IsLeast {r : ℝ | ∃ x ∈ L.tangent hη i, ‖x‖ = 1 ∧
    r = -FiberFrame.curvature η hη (canonicalFiber η hη) (P.π 1) x x} (-1)

variable {δ : Type*} [Fintype δ] (W : KillingWeights G E δ) (hm : W.Induces P hη)

local notation "A" => P.cartan hη hd hG (W.metric P hη hd hG hk hm)
local notation "C" => CartanPair.curvature (A) (P.projection_closed hη hd)

omit [Fintype ι] in
theorem tangent_iff (i : ι) (x : V) : x ∈ L.tangent hη i ↔ (A).i x ∈ L.space i := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    change (W.metric P hη hd hG hk hm).lift (p y) ∈ L.space i
    rw [P.lift_of_complement hη hd hG hk W hm hy.2]
    exact hy.1
  · exact fun h => ⟨(A).i x,⟨h,P.lift_complement hη hd hG hk W hm x⟩,(A).right x⟩

omit [Fintype ι] in
theorem op_mem (i : ι) (x y z : V) (hy : y ∈ L.tangent hη i) :
    (A).op x y z ∈ L.tangent hη i := by
  rw [L.tangent_iff hη hd hG hk W hm,(A).op_apply,
    (A).even (P.projection_closed hη hd) ((A).odd x y),bracket_apply,bracket_apply,
    commutator_swap]
  exact (L.space i).neg_mem (L.ideal i _ (L.ideal i _ ((L.tangent_iff hη hd hG hk W hm i y).mp hy)))

omit [Fintype ι] in
theorem invariant (i : ι) : (C).Invariant (L.tangent hη i) := by
  apply (A).invariant_of_op
  intro x y z hz
  rw [L.tangent_iff hη hd hG hk W hm,(A).op_apply,
    (A).even (P.projection_closed hη hd) ((A).odd x y),bracket_apply]
  exact L.ideal i _ ((L.tangent_iff hη hd hG hk W hm i z).mp hz)

omit [Fintype ι] in
theorem simple (i : ι) {S : Submodule ℝ V} (hs : (C).Invariant S)
    (h : S ⊓ L.tangent hη i ≠ ⊥) : L.tangent hη i ≤ S := by
  let T := (L.space i ⊓ P.complement) ⊓ S.comap (P.projection hη).toLinearMap
  have ht : T ≠ ⊥ := by
    obtain ⟨x,⟨hx,hy⟩,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨y,hb,rfl⟩ := hy
    intro h₀
    have h₁ : y ∈ T := ⟨hb,hx⟩
    rw [h₀] at h₁
    apply hn
    rw [show y = 0 from h₁,map_zero]
  have hi (a : E) (ha : D E Y.model P.π 1 a = 0) (x : E) (hx : x ∈ T) :
      commutator G a x ∈ T := by
    have he : (A).i (p x) = x := P.lift_of_complement hη hd hG hk W hm hx.1.2
    have hv := (P.vertical_iff hη a).mpr ha
    have hh := (A).even (P.projection_closed hη hd) hv (p x)
    rw [he,bracket_apply] at hh
    have h₁ : (A).i (p (commutator G a x)) ∈ P.complement :=
      P.lift_complement hη hd hG hk W hm _
    rw [hh] at h₁
    refine ⟨⟨L.ideal i a hx.1.1,h₁⟩,?_⟩
    have h₂ := (A).invariant_vertical (P.projection_closed hη hd) hs (a := a) (p x) hx.2
    rw [he] at h₂
    exact h₂
  have h₀ := L.irreducible i T inf_le_left hi ht
  rintro _ ⟨x,hx,rfl⟩
  exact (show x ∈ T by rw [h₀]; exact hx).2

theorem member_of_irreducible {S : Submodule ℝ V} (hs : (C).RealIrreducible S) :
    ∃ i, S = L.tangent hη i := by
  suffices he : ∃ i, S ⊓ L.tangent hη i ≠ ⊥ by
    obtain ⟨i,hi⟩ := he
    have hle := L.simple hη hd hG hk W hm i hs.2.1 hi
    have hn : L.tangent hη i ≠ ⊥ := fun h => hi (by rw [h,inf_bot_eq])
    exact ⟨i,(hs.2.2 _ hle (L.invariant hη hd hG hk W hm i) hn).symm⟩
  by_contra! ht
  obtain ⟨x,hx,h₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs.1
  have hc (i : ι) (y : V) (hy : y ∈ L.tangent hη i) :
      commutator G ((A).i x) ((A).i y) = 0 := by
    have h₁ : (A).op x y x ∈ S ⊓ L.tangent hη i :=
      ⟨hs.2.1.op_mem x y x hx,L.op_mem hη hd hG hk W hm i x y x hy⟩
    rw [ht i] at h₁
    exact (A).commute (by rw [show (A).op x y x = 0 from h₁,inner_zero_left])
  let _ := L.internal.chooseDecomposition
  let z := (A).i (Complex.I • x)
  have hz (i : ι) : factorMap L.space i z ∈ L.space i ⊓ P.complement := by
    have h₁ : z ∈ P.complement := P.lift_complement hη hd hG hk W hm _
    exact ⟨factorMap_mem _ _ _,P.centroid_horizontal hη hd hG
      (fun g => factorMap_equivariant L.space (adjoint E g) (fun j => L.stable j g) i) h₁⟩
  have hL : Semisimple.bracket G E ((A).i x) z = 0 := by
    rw [← sum_factorMap L.space z,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    have h := hc i _ ⟨_,hz i,rfl⟩
    change commutator G ((A).i x)
      ((W.metric P hη hd hG hk hm).lift (p (factorMap L.space i z))) = 0 at h
    rw [P.lift_of_complement hη hd hG hk W hm (hz i).2] at h
    rw [bracket_apply]
    exact h
  rw [bracket_apply] at hL
  have e : ⟪Complex.I • p ((A).i x),p z⟫_ℝ =
      P.functional hG hη.1 hd (commutator G ((A).i x) z) :=
    (P.projection_form hη _ _).trans (P.on_bracket hG hη.1 hd _ _).symm
  rw [hL,map_zero,show p z = Complex.I • x from (A).right _,(A).right] at e
  exact h₀ ((smul_eq_zero.mp (inner_self_eq_zero.mp e)).resolve_left Complex.I_ne_zero)

theorem normalized (hs : L.Normalized hη) : P.Normalized hη hd (A) := by
  intro S hS
  obtain ⟨i,rfl⟩ := L.member_of_irreducible hη hd hG hk W hm hS
  exact hs i

end TangentFactors
end NonlinearBKNMorphism.ChernLu.Normal.HomogeneousOrbit
