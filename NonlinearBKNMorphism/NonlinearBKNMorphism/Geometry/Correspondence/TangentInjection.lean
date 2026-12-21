import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexAnalytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Projection onto a tangent space detected by holomorphic functions

Adjoin vanishing holomorphic functions to the projection until the kernel
of the derivative is zero. Each step strictly decreases its dimension.
An injective derivative then yields local injectivity by a linear left
inverse and the inverse function theorem.
-/

noncomputable section
namespace NonlinearBKNMorphism.GroupAtlas

open Filter Set
open scoped Topology
open NonlinearHodge.PaperGeometry.MultiComplexRegularity

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {S : Set E} {e : E}

private theorem injOn_of_injective_derivative {F : Type u} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [FiniteDimensional ℂ F] {f : E → F} {D : E →L[ℂ] F}
    (hd : HasStrictFDerivAt f D e) (hk : LinearMap.ker D.toLinearMap = ⊥) :
    ∃ U ∈ 𝓝 e, Set.InjOn f U := by
  let _ := FiniteDimensional.completeSpace ℂ E
  obtain ⟨A,hA⟩ := LinearMap.exists_leftInverse_of_injective D.toLinearMap hk
  let L := A.toContinuousLinearMap
  have he : L.comp D = (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) := by
    ext v
    exact DFunLike.congr_fun hA v
  have hc := L.hasStrictFDerivAt.comp e hd
  rw [he] at hc
  let c := hc.toOpenPartialHomeomorph (L ∘ f)
  refine ⟨c.source,c.open_source.mem_nhds hc.mem_toOpenPartialHomeomorph_source,?_⟩
  intro y hy z hz hyz
  exact c.injOn hy hz (congrArg L hyz)

/-- As long as a derivative kills a nonzero vector, adjoin one more
holomorphic constraint separating that vector. -/
private theorem reduce_kernel {T : Submodule ℂ E} (π : E →L[ℂ] T)
    (detect : ∀ v : E, π v = 0 → v ≠ 0 → ∃ g : E → ℂ,
      HasStrictFDerivAt g (fderiv ℂ g e) e ∧
      (∀ y ∈ S, g y = g e) ∧ fderiv ℂ g e v ≠ 0) (n : ℕ) :
    ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      (f : E → F) (D : E →L[ℂ] F), HasStrictFDerivAt f D e →
      (∀ v : E, D v = 0 → π v = 0) →
      (∀ y ∈ S, ∀ z ∈ S, π y = π z → f y = f z) →
      Module.finrank ℂ (LinearMap.ker D.toLinearMap) = n →
      ∃ U ∈ 𝓝 e, Set.InjOn π (S ∩ U) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F _ _ _ f D hd hπ hf hn
    by_cases hk : LinearMap.ker D.toLinearMap = ⊥
    · obtain ⟨U,hU,hi⟩ := injOn_of_injective_derivative hd hk
      exact ⟨U,hU,fun y hy z hz he => hi hy.2 hz.2 (hf y hy.1 z hz.1 he)⟩
    obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
    obtain ⟨g,hg,hgS,hgv⟩ := detect v (hπ v hv) hv'
    let D' := D.prod (fderiv ℂ g e)
    have hs : LinearMap.ker D'.toLinearMap < LinearMap.ker D.toLinearMap := by
      refine lt_of_le_not_ge ?_ ?_
      · intro w hw
        exact congrArg Prod.fst (show D' w = 0 from hw)
      · intro h
        exact hgv (congrArg Prod.snd (show D' v = 0 from h hv))
    have hm : Module.finrank ℂ (LinearMap.ker D'.toLinearMap) < n :=
      (Submodule.finrank_lt_finrank_of_lt hs).trans_eq hn
    refine ih _ hm (F × ℂ) (fun y => (f y,g y)) D' (hd.prodMk hg) ?_ ?_ rfl
    · exact fun w hw => hπ w (congrArg Prod.fst hw)
    · intro y hy z hz he
      exact Prod.ext (hf y hy z hz he) ((hgS y hy).trans (hgS z hz).symm)

/-- A linear retraction onto the holomorphic tangent space is injective
on the original set in a neighborhood of the given point. -/
theorem exists_injOn_tangent_projection (he : e ∈ S) (T : Submodule ℂ E)
    (h : ∀ v, v ∈ T ↔ ∀ f : E → ℂ, Differentiable ℂ f → (∀ y ∈ S, f y = 0) →
      fderiv ℂ f e v = 0)
    (π : E →L[ℂ] T) (hπ : ∀ v : T, π v.val = v) :
    ∃ U ∈ 𝓝 e, Set.InjOn π (S ∩ U) := by
  let _ := NormedSpace.restrictScalars ℝ ℂ E
  let _ := IsScalarTower.restrictScalars ℝ ℂ E
  refine reduce_kernel π ?_ _ T π π π.hasStrictFDerivAt (fun _ hv => hv)
    (fun _ _ _ _ heq => heq) rfl
  intro v hv hv'
  have hn : v ∉ T := by
    intro hT
    have hz : (⟨v,hT⟩ : T) = 0 := (hπ ⟨v,hT⟩).symm.trans hv
    exact hv' (congrArg Subtype.val hz)
  rw [h] at hn
  push Not at hn
  obtain ⟨f,hf,hS,hv⟩ := hn
  have ha := differentiableOn_analyticOnNhd isOpen_univ hf.differentiableOn e (mem_univ e)
  exact ⟨f,ha.hasStrictFDerivAt,fun y hy => (hS y hy).trans (hS e he).symm,hv⟩

end NonlinearBKNMorphism.GroupAtlas
