import Mathlib
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFamilyOrbitDerivative

noncomputable section

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

/-- The derived ideal contains every simple summand, including in the
case of the empty sum. -/
theorem perfect (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsSemisimple ℂ L] :
    ⁅(⊤ : LieIdeal ℂ L), (⊤ : LieIdeal ℂ L)⁆ = ⊤ := by
  apply top_unique
  conv_lhs => rw [← LieAlgebra.IsSemisimple.sSup_atoms_eq_top]
  apply sSup_le
  intro I hI
  change IsAtom I at hI
  have h := lie_eq_self_of_isAtom_of_nonabelian I hI
    (LieAlgebra.IsSemisimple.non_abelian_of_isAtom I hI)
  calc
    I = ⁅I, I⁆ := h.symm
    _ ≤ _ := by
      rw [LieSubmodule.lie_le_iff]
      exact fun x _ y _ => LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x)
        (LieSubmodule.mem_top y)

private theorem kills_linear {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsSemisimple ℂ L] (l : L →ₗ[ℂ] ℂ)
    (hl : ∀ x y : L, l ⁅x,y⁆ = 0) : l = 0 := by
  apply LinearMap.ext
  intro z
  have hz : z ∈ (⊤ : LieIdeal ℂ L) := LieSubmodule.mem_top z
  rw [← perfect L,← LieSubmodule.mem_toSubmodule,LieSubmodule.lieIdeal_oper_eq_linear_span] at hz
  apply LinearMap.mem_ker.mp
  refine (Submodule.span_le.mpr ?_) hz
  rintro u ⟨x,y,rfl⟩
  exact hl _ _

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- An invariant polynomial of degree one annihilates all brackets. -/
theorem invariantLinear_zero {β : Z → Z → Z} (h : SemisimpleBracket β)
    (l : Z →ₗ[ℂ] ℂ) (hl : ∀ x y, l (β x y) = 0) : l = 0 := by
  let : Bracket Z Z := ⟨β⟩
  obtain ⟨a,b,c,d,s,hs⟩ := h
  let : LieRing Z := LieRing.mk a b c d
  let : LieAlgebra ℂ Z := LieAlgebra.mk s
  let : LieAlgebra.IsSemisimple ℂ Z := hs
  exact kills_linear l hl

/-- The tangent space of a complex curve has real dimension two. -/
theorem higher_form_zero {k : ℕ} (hk : 2 ≤ k)
    (ω : AlternatingMap ℝ (Fin 2 → ℝ) ℂ (Fin (2*k))) : ω = 0 := by
  apply AlternatingMap.ext
  intro v
  apply ω.map_linearDependent
  intro h
  have h' := h.fintype_card_le_finrank
  simp only [Fintype.card_fin,Module.finrank_pi] at h'
  omega

variable {G η : Type*} [Group G] [TopologicalSpace G]
    {H : Charts G Z η} {e : η}

/-- Both possible positive-degree cases of Chern–Weil theory on a curve.
For degree one the linear invariant vanishes identically. In larger
degrees the alternating form vanishes for dimensional reasons. -/
theorem semisimpleCurveForms (h : ComplexSemisimple H e) :
    (∀ l : Z →ₗ[ℂ] ℂ, (∀ x y, l (tangentBracket H e x y) = 0) → l = 0) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ ω : AlternatingMap ℝ (Fin 2 → ℝ) ℂ (Fin (2*k)), ω = 0) :=
  ⟨invariantLinear_zero h.semisimple,fun _ hk => higher_form_zero hk⟩

/-- At degree one no restriction on the curvature is needed. -/
theorem linearCurvature_zero (h : ComplexSemisimple H e)
    (l : Z →ₗ[ℂ] ℂ) (hl : ∀ x y, l (tangentBracket H e x y) = 0)
    (Ω : AlternatingMap ℝ (Fin 2 → ℝ) Z (Fin 2)) :
    (l.restrictScalars ℝ).compAlternatingMap Ω = 0 := by
  rw [(semisimpleCurveForms h).1 l hl]
  exact AlternatingMap.ext fun _ => rfl

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
