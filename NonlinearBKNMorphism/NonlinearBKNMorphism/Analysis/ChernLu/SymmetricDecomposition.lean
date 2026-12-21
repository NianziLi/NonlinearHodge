import NonlinearBKNMorphism.Analysis.ChernLu.KillingOrthogonal
import NonlinearBKNMorphism.Analysis.ChernLu.IrreducibleMetric

/-!
# The irreducible factors of a Hermitian symmetric quotient

For each factor the Killing metric is a positive multiple of the
given invariant metric. The direct sum supplies the projections.
Their symmetry for both forms gives orthogonality and determines
the metric on every horizontal direction.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Filter Bochner Coupling.Global Coupling.Associated Semisimple NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology InnerProductSpace

attribute [local instance high] InnerProductSpace.complexToReal

universe u

section Resolution

open DirectSum

variable {ι E : Type*} [DecidableEq ι] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ι → Submodule ℝ E) [Decomposition S]

def factorMap (i : ι) : E →L[ℝ] E :=
  ((S i).subtype.comp ((DirectSum.component ℝ ι (fun i => S i) i).comp
    (decomposeLinearEquiv S).toLinearMap)).toContinuousLinearMap

omit [Fintype ι] in
theorem factorMap_mem (i : ι) (x : E) : factorMap S i x ∈ S i :=
  (decompose S x i).property

omit [Fintype ι] in
theorem factorMap_id (i : ι) (x : E) (hx : x ∈ S i) : factorMap S i x = x :=
  decompose_of_mem_same S hx

omit [Fintype ι] in
theorem factorMap_ne {i j : ι} (h : i ≠ j) (x : E) (hx : x ∈ S i) :
    factorMap S j x = 0 := decompose_of_mem_ne S hx h

theorem sum_factorMap (x : E) : ∑ i, factorMap S i x = x := by
  have he : (∑ i, (factorMap S i).toLinearMap) = LinearMap.id := by
    apply decompose_lhom_ext S
    intro j
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply,LinearMap.sum_apply,Finset.sum_eq_single j]
    · exact factorMap_id S j v v.property
    · intro i _ hij
      exact factorMap_ne S (Ne.symm hij) v v.property
    · simp
  exact (LinearMap.sum_apply _ _ _).symm.trans (DFunLike.congr_fun he x)

omit [Fintype ι] in
theorem factorMap_equivariant (T : E →L[ℝ] E) (ht : ∀ i, ∀ x ∈ S i, T x ∈ S i)
    (i : ι) (x : E) : factorMap S i (T x) = T (factorMap S i x) := by
  have he : (factorMap S i).toLinearMap.comp T.toLinearMap =
      T.toLinearMap.comp (factorMap S i).toLinearMap := by
    apply decompose_lhom_ext S
    intro j
    apply LinearMap.ext
    intro v
    change factorMap S i (T v) = T (factorMap S i v)
    by_cases h : j = i
    · subst j
      rw [factorMap_id S i _ v.property,factorMap_id S i _ (ht i _ v.property)]
    · rw [factorMap_ne S h _ v.property,factorMap_ne S h _ (ht j _ v.property),map_zero]
  exact DFunLike.congr_fun he x

end Resolution

namespace HomogeneousOrbit

variable {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]
    {Y : ComplexManifold.{u}} {η : Subfibrations.TwoForm Y.model Y.carrier}
    (P : HomogeneousOrbit G E η)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)
    (hd : Subfibrations.ClosedTwo η) (hG : GroupSemisimple G E)
    (hk : IsCompact (P.isotropy : Set G)) (ho : P.Holomorphic)

def complement : Submodule ℝ E where
  carrier := {a | ∀ b : E, D E Y.model P.π 1 b = 0 → killing G E a b = 0}
  zero_mem' := by intro b _; rw [map_zero,zero_apply]
  add_mem' := by
    intro a b ha hb z hz
    rw [map_add (killing G E),add_apply,ha z hz,hb z hz,zero_add]
  smul_mem' := by
    intro t a ha z hz
    rw [map_smul (killing G E),smul_apply,ha z hz,smul_zero]

/-- Noncompact sign of the Killing form on the Cartan complement. -/
def NoncompactType : Prop :=
  ∀ x ∈ P.complement, x ≠ 0 → 0 < killing G E x x

/-- An internal direct sum by adjoint-stable ideals. Each corresponding
tangent factor is irreducible for the stabilizer. -/
structure Factors (P : HomogeneousOrbit G E η) (ι : Type*) [DecidableEq ι] where
  space : ι → Submodule ℝ E
  internal : DirectSum.IsInternal space
  stable : ∀ i (g : G), ∀ x ∈ space i, adjoint E g x ∈ space i
  irreducible : ∀ i, IrreducibleSubspace (fun g : P.isotropy => adjoint E (g:G))
    (space i ⊓ P.complement)

include hd hG hη in
theorem centroid_horizontal {A : E →L[ℝ] E}
    (he : ∀ g : G, ∀ a, A (adjoint E g a) = adjoint E g (A a)) {x : E}
    (hx : x ∈ P.complement) : A x ∈ P.complement := by
  intro b hb
  rw [centroid_killing he]
  exact hx _ ((P.vertical_iff hη _).mp (P.centroid_vertical hη hd hG he ((P.vertical_iff hη _).mpr hb)))

include hk hG in
theorem complement_metric_pos (x : E) (hx : x ∈ P.complement) (hn : x ≠ 0) :
    0 < P.originMetric hη x x := by
  rw [P.originMetric_apply,real_inner_self_eq_norm_sq]
  apply sq_pos_of_ne_zero
  rw [norm_ne_zero_iff]
  intro he
  have hv := (P.vertical_iff hη _).mp he
  exact (P.killing_negative hG hk _ hv hn).ne (hx _ hv)

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (D₀ : P.Factors ι)

omit [Fintype ι] in
include hk hG ho D₀ in
theorem proportional_factors (hn : P.NoncompactType) (i : ι) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ D₀.space i ⊓ P.complement,
      P.originMetric hη x x = r * killing G E x x :=
  proportional_metrics _ _ (D₀.irreducible i) _ _
    (fun x hx => hn x hx.2)
    (fun x hx => P.complement_metric_pos hη hG hk x hx.2)
    (fun g x => killing_invariant (g:G) x x)
    (fun g x => P.originMetric_invariant hη ho g g.property x x)

include hk hG ho hd D₀ in
theorem exists_weights (hn : P.NoncompactType) :
    ∃ W : KillingWeights G E ι, W.Induces P hη := by
  let _ := D₀.internal.chooseDecomposition
  choose r hr he using P.proportional_factors hη hG hk ho D₀ hn
  let W : KillingWeights G E ι := {
    component := factorMap D₀.space
    total := sum_factorMap D₀.space
    equivariant := fun i g => factorMap_equivariant D₀.space (adjoint E g)
      (fun j => D₀.stable j g) i
    scale := r
    positive := hr }
  have hc (i : ι) {a : E} (ha : a ∈ P.complement) : W.component i a ∈ P.complement :=
    P.centroid_horizontal hη hd hG (W.equivariant i) ha
  have hv (i : ι) {a : E} (ha : P.projection hη a = 0) :
      P.projection hη (W.component i a) = 0 := P.centroid_vertical hη hd hG (W.equivariant i) ha
  have hw (x : E) (hx : x ∈ P.complement) (y : E) (hy : P.projection hη y = 0) :
      W.form x y = 0 := by
    rw [W.formula]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero.mpr (.inr
      (hc i hx _ ((P.vertical_iff hη _).mp (hv i hy))))
  have ha (x : E) (hx : x ∈ P.complement) : W.form x x = P.originMetric hη x x := by
    rw [W.formula]
    calc
      _ = ∑ i, P.originMetric hη x (W.component i x) := by
        apply Finset.sum_congr rfl
        intro i _
        have hmem : W.component i x ∈ D₀.space i := factorMap_mem D₀.space i x
        have hi : W.component i (W.component i x) = W.component i x :=
          factorMap_id D₀.space i _ hmem
        have ht := he i _ ⟨hmem,hc i hx⟩
        rw [P.centroid_metric hη hd hG hk ho (W.equivariant i),hi] at ht
        exact ht.symm
      _ = _ := by rw [← map_sum,W.total]
  have hneg (a : E) (h : P.projection hη a = 0) (h₀ : a ≠ 0) : killing G E a a < 0 :=
    P.killing_negative hG hk a ((P.vertical_iff hη a).mp h) h₀
  refine ⟨W,?_⟩
  intro a hor
  obtain ⟨x,hx,hx'⟩ := horizontal_rep (P.projection hη) (killing G E) hneg a
  have hx₀ : x ∈ P.complement := fun b hb => hx' b ((P.vertical_iff hη b).mpr hb)
  have eq : a = x := by
    have hv₀ : P.projection hη (a-x) = 0 := by rw [map_sub,hx,sub_self]
    by_contra h
    apply (W.negative P hη hd hG hk _ hv₀ (sub_ne_zero.mpr h)).ne
    rw [map_sub W.form,sub_apply,hor _ ((P.vertical_iff hη _).mp hv₀),hw _ hx₀ _ hv₀,sub_zero]
  rw [eq,ha _ hx₀,P.originMetric_apply,real_inner_self_eq_norm_sq]
  rfl

end HomogeneousOrbit
end NonlinearBKNMorphism.ChernLu.Normal
