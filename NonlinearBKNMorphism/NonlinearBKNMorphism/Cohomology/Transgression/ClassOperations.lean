import NonlinearBKNMorphism.Cohomology.Sections.ExactForms

/-!
# Linear operations on closed and exact two-forms

Subtraction and scalar multiplication preserve global primitives.
Both operations also preserve closedness, with differentiability
used for subtraction of the chart representatives.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Subfibrations
open scoped Manifold ContDiff

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {α β : TwoForm E M}

private theorem extDeriv_diff {k : ℕ} {A B : E → E [⋀^Fin k]→L[ℝ] ℝ} {x : E}
    (ha : DifferentiableAt ℝ A x) (hb : DifferentiableAt ℝ B x) :
    extDeriv (A - B) x = extDeriv A x - extDeriv B x := by
  rw [extDeriv, fderiv_sub ha hb, ContinuousAlternatingMap.alternatizeUncurryFin, map_sub]
  rfl

theorem ExactTwo.sub (ha : ExactTwo α) (hb : ExactTwo β) : ExactTwo (α - β) := by
  obtain ⟨η, hη⟩ := ha
  obtain ⟨ξ, hξ⟩ := hb
  refine ⟨η - ξ, ?_⟩
  intro n p U ho hp
  obtain ⟨sa, da⟩ := hη p U ho hp
  obtain ⟨sb, db⟩ := hξ p U ho hp
  have he : plotOne (η - ξ) p = plotOne η p - plotOne ξ p := by
    funext x
    exact ContinuousLinearMap.ext fun _ => rfl
  rw [he]
  refine ⟨sa.sub sb, fun x hx => ?_⟩
  have hf : asOne ∘ (plotOne η p - plotOne ξ p) =
      asOne ∘ plotOne η p - asOne ∘ plotOne ξ p := funext fun _ => map_sub asOne _ _
  let L := (asOne (C := Fin n → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have h₁ := L.differentiableAt.comp x ((sa.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))
  have h₂ := L.differentiableAt.comp x ((sb.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))
  rw [hf, extDeriv_diff (A := asOne ∘ plotOne η p) (B := asOne ∘ plotOne ξ p) h₁ h₂,
    da x hx, db x hx]
  exact ContinuousAlternatingMap.ext fun _ => rfl

theorem ExactTwo.smul (ha : ExactTwo α) (r : ℝ) : ExactTwo (r • α) := by
  obtain ⟨η, hη⟩ := ha
  refine ⟨r • η, ?_⟩
  intro n p U ho hp
  obtain ⟨hs, hd⟩ := hη p U ho hp
  have he : plotOne (r • η) p = r • plotOne η p := by
    funext x
    exact ContinuousLinearMap.ext fun _ => rfl
  rw [he]
  refine ⟨(contDiffOn_const (c := r)).smul hs, fun x hx => ?_⟩
  have hf : asOne ∘ (r • plotOne η p) = r • (asOne ∘ plotOne η p) :=
    funext fun x => map_smul asOne r (plotOne η p x)
  rw [hf, extDeriv_smul, hd x hx]
  exact ContinuousAlternatingMap.ext fun _ => rfl

theorem closed_sub (ha : SmoothTwo α) (ca : ClosedTwo α)
    (hb : SmoothTwo β) (cb : ClosedTwo β) : ClosedTwo (α - β) := by
  intro n p U ho hp x hx
  have he : onPlot (α - β) p = onPlot α p - onPlot β p :=
    funext fun _ => ContinuousAlternatingMap.ext fun _ => rfl
  have h₁ := ((ha p U ho hp).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have h₂ := ((hb p U ho hp).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  rw [he, extDeriv_diff h₁ h₂, ca p U ho hp x hx, cb p U ho hp x hx, sub_zero]

theorem closed_smul (ca : ClosedTwo α) (r : ℝ) : ClosedTwo (r • α) := by
  intro n p U ho hp x hx
  have he : onPlot (r • α) p = r • onPlot α p :=
    funext fun _ => ContinuousAlternatingMap.ext fun _ => rfl
  rw [he, extDeriv_smul, ca p U ho hp x hx, smul_zero]

end NonlinearBKNMorphism.Bochner

