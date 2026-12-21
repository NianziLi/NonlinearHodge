import NonlinearBKNMorphism.Geometry.Correspondence.PureGaugeFlat
import NonlinearBKNMorphism.Geometry.Correspondence.GaugeAdjoint
import NonlinearBKNMorphism.Geometry.Correspondence.ComplexCommutator

/-!
# Dual flatness of a Cartan reduction

Let w be the left logarithmic derivative of a frame g, and let σ
preserve Lie brackets. Changing the connection σ(w) back to the
original frame gives Ad_g(σ(w) − w). The proof of its flatness uses
the derivative of the adjoint representation and the Maurer–Cartan
identity for w. It needs no integration of σ to a group automorphism.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Associated

open Filter Global
open scoped Manifold ContDiff Topology

variable {G E B : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G] [LieGroup 𝓘(ℂ,E) ∞ G]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {g : B → G} {s : B} {α : B → B →ₗ[ℝ] E}

local notation "JE" => 𝓘(ℝ,E)
local notation "JB" => 𝓘(ℝ,B)

set_option maxHeartbeats 800000

private theorem dual_bracket (σ : E →ₗ[ℝ] E)
    (hσ : ∀ x y, σ (commutator G x y) = commutator G (σ x) (σ y))
    (x y : E) :
    commutator G x (σ y - y) - commutator G y (σ x - x) +
      commutator G (σ x - x) (σ y - y) =
      σ (commutator G x y) - commutator G x y := by
  let C := (commutator_bilinear (G := G) (E := E)).toLinearMap
  rw [hσ]
  have he : C y (σ x) = - C (σ x) y := commutator_swap _ _
  have he' : C y x = - C x y := commutator_swap _ _
  change C x (σ y - y) - C y (σ x - x) + C (σ x - x) (σ y - y) = C (σ x) (σ y) - C x y
  simp only [map_sub,LinearMap.sub_apply,he,he']
  abel

variable (σ : E →ₗ[ℝ] E)

/-- Twice the displacement from the flat connection to its compact part. -/
def dualForm (g : B → G) (t a : B) :=
  let w := gaugeForm E g t a
  adjoint E (g t) (σ w - w)

omit [LieGroup 𝓘(ℂ,E) ∞ G] in
private theorem dual_deriv (hg : ContMDiffAt JB JE ∞ g s) (a b : B) :
    fderiv ℝ (fun t => dualForm σ g t b) s a =
      adjoint E (g s) ((σ - LinearMap.id : E →ₗ[ℝ] E) (fderiv ℝ (fun t => gaugeForm E g t b) s a) +
        commutator G (gaugeForm E g s a) (σ (gaugeForm E g s b) - gaugeForm E g s b)) := by
  let T : E →L[ℝ] E := (σ - LinearMap.id).toContinuousLinearMap
  let w := fun t => gaugeForm E g t b
  have hd : DifferentiableAt ℝ w s := (gaugeForm_smooth hg b).differentiableAt (by simp)
  have hv := T.hasFDerivAt.comp s hd.hasFDerivAt
  have he := moving_adjoint hg hv.differentiableAt a
  rw [hv.fderiv] at he
  exact he

theorem dualForm_flat (hσ : ∀ x y, σ (commutator G x y) = commutator G (σ x) (σ y))
    (hg : ContMDiffAt JB JE ∞ g s) (a b : B) :
    fderiv ℝ (fun t => dualForm σ g t b) s a -
      fderiv ℝ (fun t => dualForm σ g t a) s b +
      commutator G (dualForm σ g s a) (dualForm σ g s b) = 0 := by
  rw [dual_deriv σ hg,dual_deriv σ hg]
  simp only [dualForm,← adjoint_commutator]
  rw [← map_sub (adjoint E (g s)),← map_add (adjoint E (g s))]
  have h := gaugeForm_flat hg a b
  let T := σ - LinearMap.id
  have hb := dual_bracket σ hσ (gaugeForm E g s a) (gaugeForm E g s b)
  rw [← map_zero (adjoint E (g s))]
  apply congrArg
  refine Eq.trans ?_ ((congrArg T h).trans (map_zero T))
  rw [map_add T,map_sub T]
  have hb' : _ = T (commutator G (gaugeForm E g s a) (gaugeForm E g s b)) := hb
  rw [← hb']
  dsimp only [T]
  abel

theorem dual_flat (hσ : ∀ x y, σ (commutator G x y) = commutator G (σ x) (σ y))
    (hg : ContMDiffAt JB JE ∞ g s)
    (hd : ∀ a, DifferentiableAt ℝ (fun t => α t a) s)
    (hα : ∀ᶠ t in 𝓝 s, ∀ a, (2 : ℕ) • α t a = dualForm σ g t a)
    (a b : B) :
    fderiv ℝ (fun t => α t b) s a - fderiv ℝ (fun t => α t a) s b +
      (2 : ℕ) • commutator G (α s a) (α s b) = 0 := by
  have he (v : B) : fderiv ℝ (fun t => dualForm σ g t v) s =
      fderiv ℝ (fun t => α t v) s + fderiv ℝ (fun t => α t v) s := by
    have h : (fun t => dualForm σ g t v) =ᶠ[𝓝 s] fun t => α t v + α t v := by
      filter_upwards [hα] with t ht
      rw [← ht,two_smul]
    exact h.fderiv_eq.trans (fderiv_fun_add (hd v) (hd v))
  have h := dualForm_flat σ hσ hg a b
  have hC := commutator_bilinear (G := G) (E := E)
  rw [he,he,← hα.self_of_nhds a,← hα.self_of_nhds b] at h
  apply smul_right_injective E (two_ne_zero : (2 : ℝ) ≠ 0)
  change (2 : ℝ) • _ = (2 : ℝ) • (0 : E)
  rw [smul_zero,two_smul]
  simp only [add_apply,two_smul,hC.add_left,hC.add_right] at h
  refine Eq.trans ?_ h
  simp only [two_smul]
  abel

end NonlinearBKNMorphism.Coupling.Associated
