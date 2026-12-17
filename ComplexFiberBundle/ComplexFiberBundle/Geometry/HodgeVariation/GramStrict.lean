import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import ComplexFiberBundle.Geometry.HodgeVariation.GramProjection

noncomputable section
open Filter Complex
open scoped ComplexConjugate Topology InnerProductSpace ContDiff Matrix
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing

namespace ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open scoped Matrix.Norms.Operator
variable {n : ℕ}
local notation "𝕄" => Matrix (Fin n) (Fin n) ℂ
local notation "⟪" a ", " b "⟫" => inner ℂ a b

theorem positivity (e d : Fin n → E) (he : Orthonormal ℂ e) (P Q : E →L[ℂ] E)
    (hadj : ∀ v w, ⟪P v,w⟫ = ⟪v,Q w⟫)
    (hp : ∀ i, P (e i) ∈ Submodule.span ℂ (Set.range e)) (a : ℂ)
    (ha : a = (cross d d + (cross (Q ∘ e) (Q ∘ e) - cross (P ∘ e) (P ∘ e)) -
      cross e d * cross d e).trace) :
    0 ≤ a.re ∧ (a.re = 0 → ∀ i, d i ∈ Submodule.span ℂ (Set.range e) ∧
      Q (e i) ∈ Submodule.span ℂ (Set.range e)) := by
  have hs : a = (∑ i, ⟪residual e (d i),residual e (d i)⟫) +
      ∑ i, ⟪residual e (Q (e i)),residual e (Q (e i))⟫ := by
    rw [ha,Matrix.trace_sub,Matrix.trace_add,Matrix.trace_sub,trace_higgs he P Q hadj hp,
      ← trace_residual he d,trace_residual he (Q ∘ e)]
    simp only [Function.comp_apply]
    abel
  have h : a.re = ∑ i, (‖residual e (d i)‖ ^ 2 + ‖residual e (Q (e i))‖ ^ 2) := by
    rw [hs,add_re,re_sum,re_sum,Finset.sum_add_distrib]
    have re' (w : E) : ⟪w,w⟫.re = ‖w‖ ^ 2 :=
      (@InnerProductSpace.norm_sq_eq_re_inner ℂ E _ _ _ w).symm
    simp only [re']
  rw [h]
  refine ⟨Finset.sum_nonneg (by intros; positivity),?_⟩
  intro hz i
  have e' := (Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp hz i
    (Finset.mem_univ _)
  have h1 := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp e'
  exact ⟨(residual_eq_zero he _).mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h1.1)),
    (residual_eq_zero he _).mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h1.2))⟩

theorem normalized_positivity (e d : Fin n → E) (he : LinearIndependent ℂ e)
    (P Q : E →L[ℂ] E) (hadj : ∀ v w, ⟪P v,w⟫ = ⟪v,Q w⟫)
    (hp : ∀ i, P (e i) ∈ Submodule.span ℂ (Set.range e)) (a : ℂ)
    (ha : ∀ K : 𝕄, congruent K (cross e e) = 1 →
      a = (congruent K (cross d d + (cross (Q ∘ e) (Q ∘ e) - cross (P ∘ e) (P ∘ e))) -
        congruent K (cross e d) * congruent K (cross d e)).trace) :
    0 ≤ a.re ∧ (a.re = 0 → ∀ i, d i ∈ Submodule.span ℂ (Set.range e) ∧
      Q (e i) ∈ Submodule.span ℂ (Set.range e)) := by
  obtain ⟨K,L,h,ho⟩ := orthonormal_frame e he
  have hc (g f : Fin n → E) : congruent K (cross g f) = cross (byFrame g K) (byFrame f K) :=
    (cross_change g f K).symm
  have hn := byFrame_span e K L h
  have hp' (i : Fin n) : P (byFrame e K i) ∈ Submodule.span ℂ (Set.range (byFrame e K)) := by
    rw [hn]
    have h' := byFrame_mem (e:=P ∘ e) hp K i
    rw [byFrame_map] at h'
    exact h'
  have hv := ha K ((hc e e).trans (cross_self ho))
  simp only [map_add,map_sub,hc,byFrame_map] at hv
  have hz := positivity (byFrame e K) (byFrame d K) ho P Q hadj hp' a hv
  refine ⟨hz.1,fun ha' i => ?_⟩
  have hh := hz.2 ha'
  rw [hn] at hh
  have h₁ := byFrame_mem (e := byFrame d K) (fun j => (hh j).1) L i
  have h₂ := byFrame_mem (e := Q ∘ byFrame e K) (fun j => (hh j).2) L i
  rw [byFrame_mul,h,byFrame_one] at h₁
  rw [byFrame_map,byFrame_mul,h,byFrame_one] at h₂
  exact ⟨h₁,h₂⟩

end ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature