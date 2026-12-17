import ComplexFiberBundle.Geometry.HodgeVariation.FrameTwist
import ComplexFiberBundle.Geometry.HodgeVariation.RealProjection

noncomputable section
open Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "R" => (Fin k → ℝ)
local notation "H" => (R × R)
local notation "C" => Coordinates R
local notation "L" => FamilyEnd k


variable (π : E → MarkedPeriodMatrix k) (b : E)
    (S : ((Fin k → ℝ) × (Fin k → ℝ)) →L[ℝ] ((Fin k → ℝ) × (Fin k → ℝ)) →L[ℝ] ℝ)
    (Y : (FamilyEnd k)ˣ)


/-- The two reconstruction laws in flat logarithms, with the connection
independently determined by the polarized energy. -/
theorem local_period_comparison (hπ : DifferentiableAt ℂ π b)
    (hy : (periodMatrixParts (π b)).2 = Y.val)
    (hn : polarizedNear π b S) (hs : ∀ e f : H, S e f = -S f e)
    (u : E) (z : C) :
    let X := (periodMatrixParts (π b)).1
    let r := horizontalCoordinates X Y.val z
    let t := theta π b u z
    let d := difference π b u Y z
    periodCotangentTheta π (b, complexCotangentEquiv r) u = (0, complexCotangentEquiv t) ∧
    complexCotangentEquiv.symm (cotangentAntiholomorphicGM π b u z) = B (A Y t) ∧
    d = (2 * Real.sqrt 2) • (beta Y).symm t ∧
    (2 * Real.sqrt 2)⁻¹ • beta Y d = t ∧
    (∀ v, Orthogonal π b S z u v ↔ v = -(logCoord X Y d)) ∧
    (∀ v w, verticalLevi π S b z (logCoord X Y v) (logCoord X Y w) =
      metric X Y S (A Y v) w) ∧
    (∀ v w, metric X Y S (beta Y v) (beta Y w) = metric X Y S v w) ∧
    (∀ v, beta Y (A Y v) = B (beta Y v)) ∧
    ∀ v, realProj (π b) (J X Y v) = Complex.I • realProj (π b) v := by
  intro X r t d
  have h := local_twist π b u Y hπ hy z
  have hc : Compatible S X Y := by
    obtain ⟨y,he,hc⟩ := hn.self_of_nhds
    rwa [show Y = y from Units.ext (hy.symm.trans he)]
  refine ⟨?_,h.2.2.1,h.2.2.2.1,h.2.2.2.2,?_,cotangent_levi_eq π b S Y hy hc z,
    metric_beta X Y S hs hc,beta_intertwines Y,realProj_J (π b) X Y rfl hy.symm⟩
  · unfold r
    rw [← hy]
    exact h.1
  · intro v
    change Orthogonal π b S z u v ↔
      v = -(logCoord X Y (-(logCoord X Y).symm (correction π b Y u z)))
    rw [map_neg,LinearEquiv.apply_symm_apply,neg_neg,orthogonal_iff π b S Y hπ hy hn]


end NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
