import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleGauge
import Mathlib.Analysis.Calculus.VectorField

/-! # Descent of the semisimple Higgs brackets to a smooth quotient chart -/

noncomputable section

open Filter VectorField
open scoped Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

variable {E F H K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- Only the directional derivatives of the comparisons in the two
field directions enter the Lie bracket calculation. -/
theorem lieBracket_related_of_directions {q : E → F} (x : E) (hq : ContDiffAt ℂ 2 q x)
    {a b : E → E} {u v : F → F} (ha : DifferentiableAt ℂ a x) (hb : DifferentiableAt ℂ b x)
    (hu : DifferentiableAt ℂ u (q x)) (hv : DifferentiableAt ℂ v (q x))
    (ra : fderiv ℂ q x (a x) = u (q x)) (rb : fderiv ℂ q x (b x) = v (q x))
    (da : fderiv ℂ (fun y => fderiv ℂ q y (a y)) x (b x) = fderiv ℂ (u ∘ q) x (b x))
    (db : fderiv ℂ (fun y => fderiv ℂ q y (b y)) x (a x) = fderiv ℂ (v ∘ q) x (a x)) :
    fderiv ℂ q x (lieBracket ℂ a b x) = lieBracket ℂ u v (q x) := by
  have hq' := (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hq₁ := hq.differentiableAt (by norm_num)
  have first := congrArg (fun l : E →L[ℂ] F => l (b x))
    (hq'.hasFDerivAt.clm_apply ha.hasFDerivAt).fderiv.symm
  have second := congrArg (fun l : E →L[ℂ] F => l (a x))
    (hq'.hasFDerivAt.clm_apply hb.hasFDerivAt).fderiv.symm
  have first := first.trans (da.trans (congrArg (fun l : E →L[ℂ] F => l (b x)) (fderiv_comp x hu hq₁)))
  have second := second.trans (db.trans (congrArg (fun l : E →L[ℂ] F => l (a x)) (fderiv_comp x hv hq₁)))
  change fderiv ℂ q x (fderiv ℂ a x (b x)) + fderiv ℂ (fderiv ℂ q) x (b x) (a x) =
    fderiv ℂ u (q x) (fderiv ℂ q x (b x)) at first
  change fderiv ℂ q x (fderiv ℂ b x (a x)) + fderiv ℂ (fderiv ℂ q) x (a x) (b x) =
    fderiv ℂ v (q x) (fderiv ℂ q x (a x)) at second
  rw [ra] at second
  rw [rb] at first
  rw [(hq.isSymmSndFDerivAt (by simp)).eq (a x) (b x)] at second
  simp only [lieBracket_eq, map_sub, ← first, ← second]
  abel

/-- Naturality of the genuine Lie bracket for possibly noninvertible C² maps.
The two vector fields need only be related in a neighborhood of the point. -/
theorem lieBracket_related {q : E → F} (x : E) (hq : ContDiffAt ℂ 2 q x)
    {a b : E → E} {u v : F → F} (ha : DifferentiableAt ℂ a x) (hb : DifferentiableAt ℂ b x)
    (hu : DifferentiableAt ℂ u (q x)) (hv : DifferentiableAt ℂ v (q x))
    (ra : (fun y => fderiv ℂ q y (a y)) =ᶠ[𝓝 x] (u ∘ q))
    (rb : (fun y => fderiv ℂ q y (b y)) =ᶠ[𝓝 x] (v ∘ q)) :
    fderiv ℂ q x (lieBracket ℂ a b x) = lieBracket ℂ u v (q x) := by
  exact lieBracket_related_of_directions x hq ha hb hu hv ra.eq_of_nhds rb.eq_of_nhds
    (congrArg (fun l : E →L[ℂ] F => l (b x)) ra.fderiv_eq)
    (congrArg (fun l : E →L[ℂ] F => l (a x)) rb.fderiv_eq)

/-- The representative of Θ has a β component linear in Φ and no Φ component. -/
def configurationField (T : K →L[ℂ] H) : H × K →L[ℂ] H × K :=
  (T.comp (ContinuousLinearMap.snd ℂ H K)).prod 0

/-- The configuration representatives commute because they change
only the first component and depend only on the second. -/
theorem configurationField_lieBracket (T U : K →L[ℂ] H) (x : H × K) :
    lieBracket ℂ (configurationField T) (configurationField U) x = 0 := by
  change fderiv ℂ (configurationField U) x (configurationField T x) -
    fderiv ℂ (configurationField T) x (configurationField U x) = 0
  rw [(configurationField U).fderiv, (configurationField T).fderiv]
  simp [configurationField]

/-- Bracket vanishing descends through the differential of the quotient
chart from the configuration-space representatives, without assuming
bracket preservation by the chart. -/
theorem jointHiggs_bracket_zero {q : H × K → F} (x : H × K)
    (hq : ContDiffAt ℂ 2 q x) (T U : K →L[ℂ] H)
    {a b : F → F} (ha : DifferentiableAt ℂ a (q x)) (hb : DifferentiableAt ℂ b (q x))
    (ra : (fun y => fderiv ℂ q y (configurationField T y)) =ᶠ[𝓝 x] (a ∘ q))
    (rb : (fun y => fderiv ℂ q y (configurationField U y)) =ᶠ[𝓝 x] (b ∘ q)) :
    lieBracket ℂ a b (q x) = 0 := by
  rw [← lieBracket_related x hq (configurationField T).differentiableAt
    (configurationField U).differentiableAt ha hb ra rb]
  rw [configurationField_lieBracket,map_zero]

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
