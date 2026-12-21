import Mathlib.Analysis.Calculus.VectorField
import NonlinearBKNMorphism.Cohomology.Dolbeault.LocalDolbeault

/-! # Bracket formula for the mixed curvature in adapted coordinates -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.MixedBracket

open Complex VectorField

variable {B V : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

/-- Vertical holomorphic part of the bracket [w^(0,1), H^(1,0)] in a
linear coordinate chart. In the two real brackets the first field is
constant and the second has constant base component b. -/
def projected (Γ : B × V → V) (b : B) (p w : B × V) : V :=
  (2 : ℂ)⁻¹ •
    ((lieBracket ℝ (fun _ => w) (fun y => (b, Γ y)) p).2 +
      I • (lieBracket ℝ (fun _ => I • w) (fun y => (b, Γ y)) p).2)

theorem projected_eq_dbar {Γ : B × V → V} {p : B × V}
    (smooth : DifferentiableAt ℝ Γ p) (b : B) (w : B × V) :
    projected Γ b p w = LocalDolbeault.dbar Γ p w := by
  have hd := (hasFDerivAt_const (𝕜 := ℝ) b p).prodMk smooth.hasFDerivAt
  unfold projected lieBracket LocalDolbeault.dbar
  rw [hd.fderiv, (hasFDerivAt_const (𝕜 := ℝ) w p).fderiv,
    (hasFDerivAt_const (𝕜 := ℝ) (I • w) p).fderiv, LocalDolbeault.antiPart_apply]
  simp

/-- In an antiholomorphic horizontal direction, this is the coefficient of
the mixed bracket defining F_D^(1,1). The paper's (0,1)-form convention
evaluates the antiholomorphic argument first. -/
theorem projected_horizontal_component {Γ : B × V → V} {p : B × V}
    (smooth : DifferentiableAt ℝ Γ p) (b w : B) (φ : V →L[ℂ] ℂ) :
    φ (projected Γ b p (w, 0)) =
      LocalDolbeault.dbar (fun s => φ (Γ (s, p.2))) p.1 w := by
  rw [projected_eq_dbar smooth]
  change φ (LocalDolbeault.dbar Γ p (w, 0)) = LocalDolbeault.dbar
    (fun s => (φ ∘ Γ) (s, p.2)) p.1 w
  rw [LocalDolbeault.dbar_baseSlice (φ.differentiableAt.restrictScalars ℝ |>.comp p smooth)]
  rw [LocalDolbeault.dbar_holomorphic_comp φ.differentiableAt smooth, φ.fderiv]

/-- The relative holomorphicity condition kills the mixed bracket against
all vertical antiholomorphic directions. -/
theorem projected_vertical_eq_zero {Γ : B × V → V} {p : B × V}
    (smooth : DifferentiableAt ℝ Γ p)
    (hol : DifferentiableAt ℂ (fun z => Γ (p.1, z)) p.2) (b : B) (w : V) :
    projected Γ b p (0, w) = 0 := by
  rw [projected_eq_dbar smooth, ← LocalDolbeault.dbar_verticalSlice smooth,
    LocalDolbeault.dbar_eq_zero_of_differentiableAt hol]
  rfl

end NonlinearHodge.PaperGeometry.MixedBracket
