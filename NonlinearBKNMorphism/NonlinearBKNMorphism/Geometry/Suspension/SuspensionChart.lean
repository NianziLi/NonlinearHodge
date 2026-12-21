import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Constructions

/-! # Local charts of the suspension of a representation

Over a trivialized covering, the diagonal quotient of (U × Γ) × Y is
homeomorphic to U × Y. The chart uses the inverse deck coordinate, so the
monodromy convention agrees with the inverse transport in the paper.
-/

noncomputable section

namespace NonlinearHodge.PaperGeometry.SuspensionChart

variable {U Γ Y : Type*} [Group Γ] [MulAction Γ Y]
  [TopologicalSpace U] [TopologicalSpace Γ] [DiscreteTopology Γ] [TopologicalSpace Y]
  [ContinuousConstSMul Γ Y]

abbrev CoverProduct (U Γ Y : Type*) := (U × Γ) × Y

/-- The orbit relation in an equivariant local trivialization of the cover. -/
def diagonalRelation : Setoid (CoverProduct U Γ Y) where
  r x y := ∃ g : Γ, y = ((x.1.1, g * x.1.2), g • x.2)
  iseqv := by
    constructor
    · intro x
      refine ⟨1, ?_⟩
      simp
    · intro x y h
      obtain ⟨g, rfl⟩ := h
      refine ⟨g⁻¹, ?_⟩
      simp [mul_assoc, smul_smul]
    · intro x y z h k
      obtain ⟨g, rfl⟩ := h
      obtain ⟨h, rfl⟩ := k
      exact ⟨h * g, by simp [mul_assoc, smul_smul]⟩

def localCoordinates (x : CoverProduct U Γ Y) : U × Y := (x.1.1, x.1.2⁻¹ • x.2)

omit [TopologicalSpace U] [TopologicalSpace Γ] [DiscreteTopology Γ] [TopologicalSpace Y]
    [ContinuousConstSMul Γ Y] in
theorem localCoordinates_eq (x y : CoverProduct U Γ Y) (h : diagonalRelation.r x y) :
    localCoordinates x = localCoordinates y := by
  obtain ⟨g, rfl⟩ := h
  simp [localCoordinates, smul_smul, mul_assoc]

theorem continuous_localCoordinates : Continuous (localCoordinates (U := U) (Γ := Γ) (Y := Y)) := by
  apply continuous_fst.fst.prodMk
  have hact : Continuous (fun z : Γ × Y => z.1⁻¹ • z.2) := by
    apply continuous_prod_of_discrete_left.mpr
    exact fun g => continuous_const_smul g⁻¹
  exact hact.comp (continuous_fst.snd.prodMk continuous_snd)

/-- The canonical local product chart of the suspension. -/
def chart : Quotient (diagonalRelation (U := U) (Γ := Γ) (Y := Y)) ≃ₜ U × Y where
  toFun := Quotient.lift localCoordinates localCoordinates_eq
  invFun p := Quotient.mk _ ((p.1, 1), p.2)
  left_inv p := by
    induction p using Quotient.inductionOn with
    | h x =>
      apply Quotient.sound
      exact ⟨x.1.2, by simp [localCoordinates, smul_smul]⟩
  right_inv p := by simp [localCoordinates]
  continuous_toFun := continuous_localCoordinates.quotient_lift _
  continuous_invFun := continuous_quotient_mk'.comp
    ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)

end NonlinearHodge.PaperGeometry.SuspensionChart
