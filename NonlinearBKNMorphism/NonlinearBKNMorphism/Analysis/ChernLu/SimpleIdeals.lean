import NonlinearBKNMorphism.Analysis.ChernLu.FactorToledo
import Mathlib.Algebra.Lie.Semisimple.Basic

/-!
# The simple ideals of the tangent Lie algebra

The atoms of the semisimple tangent Lie algebra form a finite
internal direct sum. Conjugation by the connected Lie group
preserves each simple ideal, by continuity and noncommutativity.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.Semisimple

open Coupling.Global Coupling.Associated Filter LieAlgebra
open scoped Manifold ContDiff Topology

universe v

variable {G : Type*} {E : Type v} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]

/-- The Lie algebra condition on one simple summand. -/
structure SimpleIdeal (G : Type*) [Group G] [TopologicalSpace G]
    [ChartedSpace E G] (S : Submodule ℝ E) : Prop where
  stable : ∀ a : E, ∀ b ∈ S, commutator G a b ∈ S
  minimal : ∀ T : Submodule ℝ E, T ≤ S →
    (∀ a : E, ∀ b ∈ T, commutator G a b ∈ T) → T ≠ ⊥ → T = S
  nonabelian : ∃ a ∈ S, ∃ b ∈ S, commutator G a b ≠ 0

theorem simple_decomposition (hG : GroupSemisimple G E) :
    ∃ (ι : Type v) (_ : DecidableEq ι) (_ : Fintype ι) (S : ι → Submodule ℝ E),
      DirectSum.IsInternal S ∧ ∀ i, SimpleIdeal G (S i) := by
  classical
  let _ := tangentRing G E
  let _ := tangentAlgebra G E
  let _ : LieAlgebra.IsSemisimple ℝ E := hG
  let ι := {I : LieIdeal ℝ E | IsAtom I}
  let S : ι → Submodule ℝ E := fun i => i.val.toSubmodule
  have hi : iSupIndep S := LieSubmodule.iSupIndep_toSubmodule.mpr
    ((sSupIndep_iff _).mp (IsSemisimple.sSupIndep_isAtom (R := ℝ) (L := E)))
  have ht : ⨆ i, S i = ⊤ := by
    apply LieSubmodule.iSup_toSubmodule_eq_top.mpr
    change (⨆ i : ι, i.val) = ⊤
    rw [iSup_subtype]
    simpa only [sSup_eq_iSup] using (IsSemisimple.sSup_atoms_eq_top (R := ℝ) (L := E))
  have hf : Finite ι := WellFoundedGT.finite_of_iSupIndep hi (fun i h => i.property.1
    (LieSubmodule.toSubmodule_injective h))
  let _ := Fintype.ofFinite ι
  refine ⟨ι,inferInstance,inferInstance,S,
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi ht,?_⟩
  intro i
  have hbr (a b : E) : commutator G a b = ⁅a,b⁆ := (bracket_apply G E a b).symm
  constructor
  · intro a b hb
    rw [hbr]
    exact LieSubmodule.lie_mem i.val hb
  · intro T hT hstab hne
    let I : LieIdeal ℝ E := {
      toSubmodule := T
      lie_mem := by
        intro a b hb
        rw [← hbr]
        exact hstab a b hb }
    have hle : I ≤ i.val := hT
    exact congrArg LieSubmodule.toSubmodule
      (hle.eq_of_not_lt (fun h => hne (congrArg LieSubmodule.toSubmodule (i.property.2 I h))))
  · by_contra! h
    apply IsSemisimple.non_abelian_of_isAtom i.val i.property
    refine ⟨fun a b => Subtype.ext ?_⟩
    change ⁅(a : E),(b : E)⁆ = 0
    rw [← hbr]
    exact h _ a.property _ b.property

namespace SimpleIdeal

variable [ConnectedSpace G] {S : Submodule ℝ E} (hS : SimpleIdeal G S)

include hS in
theorem invariant (g : G) (a : E) (ha : a ∈ S) : adjoint E g a ∈ S := by
  let U := {h : G | ∀ x ∈ S, adjoint E h x ∈ S}
  have hc : IsClosed U := by
    change IsClosed {h : G | ∀ x ∈ S, adjoint E h x ∈ S}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      S.isClosed_of_finiteDimensional.preimage (smooth_adjoint_apply (K := G) x).continuous
  obtain ⟨x,hx,y,hy,hxy⟩ := hS.nonabelian
  have ho : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro b hb
    let f := fun c : G => Semisimple.bracket G E (adjoint E c x) (adjoint E b y)
    have hf : Continuous f :=
      ((Semisimple.bracket G E).continuous.comp
        (smooth_adjoint_apply (K := G) x).continuous).clm_apply continuous_const
    have hn : f b ≠ 0 := by
      unfold f
      rw [bracket_apply,← adjoint_commutator]
      intro h
      have hh := congrArg (adjoint E b⁻¹) h
      rw [← adjoint_mul_apply,inv_mul_cancel,adjoint_one_apply,map_zero] at hh
      exact hxy hh
    filter_upwards [(hf.continuousAt (x := b)).eventually
      (isOpen_ne.mem_nhds hn)] with c hh
    let T := S ⊓ S.comap (adjoint E c).toLinearMap
    have hi (u : E) (v : E) (hv : v ∈ T) : commutator G u v ∈ T := by
      refine ⟨hS.stable _ _ hv.1,?_⟩
      change adjoint E c (commutator G u v) ∈ S
      rw [adjoint_commutator]
      exact hS.stable _ _ hv.2
    have hne : T ≠ ⊥ := by
      let z := commutator G x (adjoint E c⁻¹ (adjoint E b y))
      have hz : adjoint E c z = f c := by
        unfold z f
        rw [adjoint_commutator,← adjoint_mul_apply,mul_inv_cancel,adjoint_one_apply,bracket_apply]
      have hzt : z ∈ T := by
        refine ⟨?_,?_⟩
        · unfold z
          rw [commutator_swap]
          exact S.neg_mem (hS.stable _ _ hx)
        · change adjoint E c z ∈ S
          rw [hz]
          unfold f
          rw [bracket_apply]
          exact hS.stable _ _ (hb _ hy)
      intro h₀
      rw [h₀] at hzt
      exact hh (hz.symm.trans (by rw [show z = 0 from hzt,map_zero]))
    have he := hS.minimal T inf_le_left hi hne
    exact fun u hu => (show u ∈ T by rw [he]; exact hu).2
  have hu : U = Set.univ := (show IsClopen U from ⟨hc,ho⟩).eq_univ
    ⟨1,fun x hx => by rw [adjoint_one_apply]; exact hx⟩
  exact (show g ∈ U by rw [hu]; trivial) a ha

end SimpleIdeal
end NonlinearBKNMorphism.ChernLu.Normal.Semisimple
