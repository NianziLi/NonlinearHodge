import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Smoothness and curvature of induced lifts in local coordinates

Li–Sheng, §6.3, `prop:subfib_as_morphism`. For an immersion the differential
need not be surjective. A fixed left inverse at the center of a chart,
followed by inversion of a variable square matrix, recovers a related field
smoothly. The same argument over ℂ treats holomorphic fields in holomorphic
coordinates. The bracket calculation is local throughout.
-/

open scoped ContDiff Topology
open Filter

namespace NonlinearBKNMorphism.Graphs.Descent

noncomputable section

open VectorField

variable {𝕜 E Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [FiniteDimensional 𝕜 Y]
  {u : E → Y} {x : E}

/-- Relation on a neighborhood of a point. The chosen extensions of the
coordinate functions away from the two charts are immaterial. -/
def Related (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 Y]
    (u : E → Y) (a : E → E) (b : Y → Y) (x : E) : Prop :=
  (fun z => fderiv 𝕜 u z (a z)) =ᶠ[𝓝 x] b ∘ u

variable {a b : E → E} {A B : Y → Y}

/-- Smooth descent of a field along an immersion. No smoothness hypothesis
on the field `a` is required. -/
theorem smooth_source (hu : ContDiffAt 𝕜 ∞ u x)
    (hi : Function.Injective (fderiv 𝕜 u x))
    (hA : ContDiffAt 𝕜 ∞ A (u x)) (ha : Related 𝕜 u a A x) : ContDiffAt 𝕜 ∞ a x := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  obtain ⟨L,hL⟩ := (fderiv 𝕜 u x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let P : Y →L[𝕜] E := L.toContinuousLinearMap
  let M := fun z => P.comp (fderiv 𝕜 u z)
  have hM : ContDiffAt 𝕜 ∞ M x :=
    contDiffAt_const.clm_comp (hu.fderiv_right (by simp))
  have inv : (M x).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl 𝕜 E, ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    exact (LinearMap.congr_fun hL v).symm
  have hN : ContDiffAt 𝕜 ∞ (fun z => (M z).inverse) x :=
    (inv.contDiffAt_map_inverse).comp x hM
  have he : ∀ᶠ z in 𝓝 x, (M z).IsInvertible :=
    hM.continuousAt.eventually inv.eventually_nhds
  refine (hN.clm_apply (P.contDiff.contDiffAt.comp x (hA.comp x hu))).congr_of_eventuallyEq ?_
  unfold Related at ha
  filter_upwards [he,ha] with z hz h
  exact (hz.inverse_apply_eq.mpr (congrArg P h.symm)).symm

private theorem derivative_related (hu : ContDiffAt 𝕜 ∞ u x)
    (hi : Function.Injective (fderiv 𝕜 u x))
    (hA : ContDiffAt 𝕜 ∞ A (u x)) (ha : Related 𝕜 u a A x) (v : E) :
    fderiv 𝕜 u x (fderiv 𝕜 a x v) + fderiv 𝕜 (fderiv 𝕜 u) x v (a x) =
      fderiv 𝕜 A (u x) (fderiv 𝕜 u x v) := by
  have hd := (smooth_source hu hi hA ha).differentiableAt (by decide)
  unfold Related at ha
  have h := ha.fderiv_eq (𝕜 := 𝕜)
  rw [fderiv_clm_apply ((hu.fderiv_right (m := 1) (by decide)).differentiableAt
    (by decide)) hd, fderiv_comp x (hA.differentiableAt (by decide))
      (hu.differentiableAt (by decide))] at h
  exact congrArg (fun L : E →L[𝕜] Y => L v) h

/-- The two Hessian terms cancel by symmetry, even in positive codimension. -/
theorem bracket_related (hu : ContDiffAt 𝕜 ∞ u x)
    (hi : Function.Injective (fderiv 𝕜 u x))
    (hA : ContDiffAt 𝕜 ∞ A (u x)) (hB : ContDiffAt 𝕜 ∞ B (u x))
    (ha : Related 𝕜 u a A x) (hb : Related 𝕜 u b B x) :
    fderiv 𝕜 u x (lieBracket 𝕜 a b x) = lieBracket 𝕜 A B (u x) := by
  have hx : fderiv 𝕜 u x (a x) = A (u x) := Filter.EventuallyEq.eq_of_nhds ha
  have hy : fderiv 𝕜 u x (b x) = B (u x) := Filter.EventuallyEq.eq_of_nhds hb
  have hs := hu.isSymmSndFDerivAt (by simp)
  rw [lieBracket, map_sub, lieBracket, ← hx, ← hy, ← derivative_related hu hi hB hb,
    ← derivative_related hu hi hA ha, hs.eq (a x) (b x), add_sub_add_right_eq_sub]

/-- For two lifted horizontal fields let `c` and `C` be the lifts of
the bracket on the base. The curvature is the bracket minus this lift. -/
theorem induced_curvature {c : E → E} {C : Y → Y} (hu : ContDiffAt 𝕜 ∞ u x)
    (hi : Function.Injective (fderiv 𝕜 u x))
    (hA : ContDiffAt 𝕜 ∞ A (u x)) (hB : ContDiffAt 𝕜 ∞ B (u x))
    (ha : Related 𝕜 u a A x) (hb : Related 𝕜 u b B x) (hc : Related 𝕜 u c C x) :
    fderiv 𝕜 u x (lieBracket 𝕜 a b x - c x) = lieBracket 𝕜 A B (u x) - C (u x) := by
  have he : fderiv 𝕜 u x (c x) = C (u x) := Filter.EventuallyEq.eq_of_nhds hc
  rw [map_sub, bracket_related hu hi hA hB ha hb, he]

/-- Flatness descends to the induced lifts. -/
theorem induced_flat {c : E → E} {C : Y → Y} (hu : ContDiffAt 𝕜 ∞ u x)
    (hi : Function.Injective (fderiv 𝕜 u x))
    (hA : ContDiffAt 𝕜 ∞ A (u x)) (hB : ContDiffAt 𝕜 ∞ B (u x))
    (ha : Related 𝕜 u a A x) (hb : Related 𝕜 u b B x) (hc : Related 𝕜 u c C x)
    (h : lieBracket 𝕜 A B (u x) - C (u x) = 0) :
    lieBracket 𝕜 a b x - c x = 0 := by
  apply hi
  rw [induced_curvature hu hi hA hB ha hb hc, h, map_zero]

/-- In holomorphic coordinates the induced Higgs vector fields are
holomorphic and inherit the vanishing bracket. -/
theorem induced_commuting (hu : ContDiffAt 𝕜 ∞ u x)
    (hi : Function.Injective (fderiv 𝕜 u x))
    (hA : ContDiffAt 𝕜 ∞ A (u x)) (hB : ContDiffAt 𝕜 ∞ B (u x))
    (ha : Related 𝕜 u a A x) (hb : Related 𝕜 u b B x)
    (h : lieBracket 𝕜 A B (u x) = 0) :
    ContDiffAt 𝕜 ∞ a x ∧ ContDiffAt 𝕜 ∞ b x ∧ lieBracket 𝕜 a b x = 0 := by
  refine ⟨smooth_source hu hi hA ha, smooth_source hu hi hB hb, hi ?_⟩
  rw [bracket_related hu hi hA hB ha hb, h, map_zero]

end
end NonlinearBKNMorphism.Graphs.Descent
