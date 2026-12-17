import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Group.Constructions

noncomputable section
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

/-- The local potential, its spatial derivative, and the residual. -/
abbrev HeatJet (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := F × (E →L[ℝ] F) × F

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem heatJet_norm_le (u : HeatJet E F) (r : ℝ) :
    ‖u‖ ≤ r ↔ ‖u.1‖ ≤ r ∧ ‖u.2.1‖ ≤ r ∧ ‖u.2.2‖ ≤ r := by
  simp only [Prod.norm_def,max_le_iff]

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
