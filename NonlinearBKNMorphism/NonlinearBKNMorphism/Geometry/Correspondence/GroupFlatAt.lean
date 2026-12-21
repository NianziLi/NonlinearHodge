import NonlinearBKNMorphism.Analysis.ComplexAnalysis.BarProduct

/-!
# Dolbeault coefficients with a specified complex Lie bracket

The bracket is kept explicit so that one can pass between a given
presentation and the tangent space of the underlying matrix group.
-/

noncomputable section
namespace NonlinearBKNMorphism.Dolbeault

open scoped ContDiff ComplexConjugate

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedSpace ℂ H]

/-- The coefficient is smooth, antilinear and satisfies the right
Maurer–Cartan equation with the indicated bracket. -/
structure GroupFlatAt (B : H → H → H) (A : E → E → H) (x : E) : Prop where
  smooth : ∀ v, ContDiffAt ℝ ∞ (fun y => A y v) x
  add : ∀ u v, A x (u+v) = A x u + A x v
  smul : ∀ (c : ℂ) v, A x (c • v) = conj c • A x v
  flat : ∀ u v, barD (fun y => A y v) x u - barD (fun y => A y u) x v =
    B (A x u) (A x v)

variable [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ H]

theorem GroupFlatAt.map {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [NormedSpace ℂ Z] [IsScalarTower ℝ ℂ Z]
    {B : H → H → H} {A : E → E → H} {x : E} (h : GroupFlatAt B A x)
    (P : H →L[ℂ] Z) (C : Z → Z → Z) (hp : ∀ a b, P (B a b) = C (P a) (P b)) :
    GroupFlatAt C (fun y v => P (A y v)) x := by
  refine ⟨fun v => (P.contDiff.restrict_scalars ℝ).contDiffAt.comp x (h.smooth v),
    fun u v => ?_,fun c v => ?_,fun u v => ?_⟩
  · rw [h.add,map_add]
  · rw [h.smul,map_smul]
  · have hd (w z : E) :
        barD (fun y => P (A y w)) x z = P (barD (fun y => A y w) x z) := by
      have h₁ := barD_holomorphic_comp (g := P) P.differentiableAt
        ((h.smooth w).differentiableAt (by simp)) z
      exact h₁.trans (DFunLike.congr_fun
        (P.hasFDerivAt (x := A x w)).fderiv (barD (fun y => A y w) x z))
    rw [hd,hd,← map_sub,h.flat,hp]

end NonlinearBKNMorphism.Dolbeault
