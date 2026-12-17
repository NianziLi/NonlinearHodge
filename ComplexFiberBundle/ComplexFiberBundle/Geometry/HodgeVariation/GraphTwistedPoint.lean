import ComplexFiberBundle.Geometry.HodgeVariation.GraphPeriodHorizontal
import ComplexFiberBundle.Geometry.HodgeVariation.PolarizedHorizontal

/-!
The two twisted reconstruction identities on a period chart. Both the
Higgs vector and the horizontal difference have independent tests: the
former comes from the t-connection equation on a punctured parameter
line, the latter from the Levi pairing of the Hodge energy.
-/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold Matrix
open NonlinearHodge.PaperGeometry.PeriodCoordinates
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
namespace ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {k : ℕ}

open NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
abbrev RealBlock (k : ℕ) := (Fin k → ℝ) × (Fin k → ℝ)
abbrev RealForm (k : ℕ) := RealBlock k →L[ℝ] RealBlock k →L[ℝ] ℝ

local notation "C" => Coordinates (Fin k → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (π : E → MarkedPeriodMatrix k) (b : E) (S : RealForm k) (Y : (FamilyEnd k)ˣ)

def TwistedPoint (z : C) : Prop :=
  let X := (periodMatrixParts (π b)).1
  let w := complexCotangentEquiv (horizontalCoordinates X (periodMatrixParts (π b)).2 z)
  (∀ v : C, v ≠ 0 → 0 < metric X Y S v v) ∧
  (∀ v u : C, verticalLevi π S b z (logCoord X Y v) (logCoord X Y u) =
      metric X Y S (A Y v) u) ∧
  (∀ v u : C, metric X Y S (beta Y v) (beta Y u) = metric X Y S v u) ∧
  (∀ v : C, beta Y (A Y v) = B (beta Y v)) ∧
  ∀ ξ : E,
    let θ := complexCotangentEquiv.symm (residue π b ξ w)
    let Δ := difference π b ξ Y z
    (∀ t : ℂ, t ≠ 0 → ∀ v, horizontal π b ξ w t v ↔ v = complexCotangentEquiv θ) ∧
    (∀ v : C, Orthogonal π b S z ξ v ↔ v = -(logCoord X Y Δ)) ∧
    cotangentAntiholomorphicGM π b ξ z = complexCotangentEquiv (B (A Y θ)) ∧
    Δ = (2 * Real.sqrt 2) • (beta Y).symm θ ∧
    (2 * Real.sqrt 2)⁻¹ • beta Y Δ = θ

theorem twisted_point (hπ : DifferentiableAt ℂ π b) (hy : (periodMatrixParts (π b)).2 = Y.val)
    (hs : ∀ x y, S x y = -S y x) (hn : polarizedNear π b S) (z : C) :
    TwistedPoint π b S Y z := by
  unfold TwistedPoint
  intro X w
  have hc : Compatible S X Y := by
    obtain ⟨y,he,hc⟩ := hn.self_of_nhds
    rwa [show Y = y from Units.ext (hy.symm.trans he)]
  refine ⟨fun _ hv => metric_pos X Y S hc hv,cotangent_levi_eq π b S Y hy hc z,
    metric_beta X Y S hs hc,beta_intertwines Y,?_⟩
  intro ξ θ Δ
  obtain ⟨hp,hgm,_,hδ,hβ⟩ := local_twist π b ξ Y hπ hy z
  have hv : residue π b ξ w = complexCotangentEquiv (Polarized.theta π b ξ z) :=
    congrArg Prod.snd ((residue_eq π b ξ w).trans hp)
  have hθ : θ = Polarized.theta π b ξ z := by
    unfold θ
    rw [hv,LinearEquiv.symm_apply_apply]
  rw [hθ]
  refine ⟨fun _ ht v => by rw [horizontal_iff π b ξ hπ w ht,hv],?_,hgm,hδ,hβ⟩
  intro v
  have hΔ : -(logCoord X Y Δ) = correction π b Y ξ z := by
    change -(logCoord X Y (-(logCoord X Y).symm (correction π b Y ξ z))) = _
    rw [map_neg,neg_neg,LinearEquiv.apply_symm_apply]
  rw [hΔ]
  exact orthogonal_iff π b S Y hπ hy hn z ξ v

end ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
end
