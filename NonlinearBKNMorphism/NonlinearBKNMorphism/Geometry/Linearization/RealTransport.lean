import NonlinearBKNMorphism.Geometry.Linearization.FrameChange
import Batteries.Tactic.OpenPrivate

/-!
Naturality of the linearized lift allowing a change of base coordinate.
At a fixed base point the two horizontal directions are related by the
derivative of this change. Only the vertical germ of the lift law is used.
-/

noncomputable section
namespace NonlinearBKNMorphism.Linearization.RealChart
open Filter
open scoped Topology ContDiff

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : B × V → V} {τ : B → B} {v w : B} {u r W Z : B → V}
    {Γ Δ : B × V → B →L[ℝ] V} {x y : B}

open private d_changeFrame from NonlinearBKNMorphism.Geometry.Linearization.FrameChange

private theorem vertical_change (hK : ContDiffAt ℝ 2 K (x,u x))
    (hrel : ∀ᶠ z in 𝓝 (u x),
      Δ (y,K (x,z)) w = fderiv ℝ K (x,z) (v,Γ (x,z) v))
    (hΓ : DifferentiableAt ℝ (lift Γ (fun _ => v)) (x,u x))
    (hΔ : DifferentiableAt ℝ (lift Δ (fun _ => w)) (y,K (x,u x))) (a : V) :
    fderiv ℝ (lift Δ (fun _ => w)) (y,K (x,u x)) (0,fderiv ℝ K (x,u x) (0,a)) =
      fderiv ℝ K (x,u x) (0,fderiv ℝ (lift Γ (fun _ => v)) (x,u x) (0,a)) +
      fderiv ℝ (fderiv ℝ K) (x,u x) (0,a) (v, Γ (x,u x) v) := by
  have h₁ := (hasFDerivAt_const (𝕜 := ℝ) x (u x)).prodMk (hasFDerivAt_id (u x))
  have e : lift Δ (fun _ => w) ∘ (fun z => (y,K (x,z))) =ᶠ[𝓝 (u x)]
      fun z => fderiv ℝ K (x,z) (v,lift Γ (fun _ => v) (x,z)) := hrel
  have dK := (hK.differentiableAt two_ne_zero).hasFDerivAt.comp (u x) h₁
  have d₁ := hΔ.hasFDerivAt.comp (u x)
    ((hasFDerivAt_const (𝕜 := ℝ) y (u x)).prodMk dK)
  have d := (hK.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have d₂ := (d.hasFDerivAt.comp (u x) h₁).clm_apply
    ((hasFDerivAt_const (𝕜 := ℝ) v (u x)).prodMk (hΓ.hasFDerivAt.comp (u x) h₁))
  exact DFunLike.congr_fun (d₁.fderiv.symm.trans (e.fderiv_eq.trans d₂.fderiv)) a

theorem pullback_transition (hK : ContDiffAt ℝ 2 K (x,u x))
    (hτ : DifferentiableAt ℝ τ x) (he : τ x = y) (hw : fderiv ℝ τ x v = w)
    (hg : K (x,u x) = r y)
    (hu : DifferentiableAt ℝ u x) (h : fderiv ℝ u x = Γ (x,u x))
    (h' : fderiv ℝ r y = Δ (y,r y))
    (hrel : ∀ᶠ z in 𝓝 (u x),
      Δ (y,K (x,z)) w = fderiv ℝ K (x,z) (v,Γ (x,z) v))
    (hΓ : DifferentiableAt ℝ (lift Γ (fun _ => v)) (x,u x))
    (hΔ : DifferentiableAt ℝ (lift Δ (fun _ => w)) (y,r y))
    (hW : DifferentiableAt ℝ W x) (hZ : DifferentiableAt ℝ Z y)
    (hWZ : Z ∘ τ =ᶠ[𝓝 x] changeFrame K u W)
    (A A' : B × V → V →L[ℝ] V →L[ℝ] V) :
    pullback Δ r A' (fun _ => w) Z y =
      fderiv ℝ K (x,u x) (0,pullback Γ u A (fun _ => v) W x) := by
  have ez : Z y = fderiv ℝ K (x,u x) (0,W x) := by
    rw [← he]
    exact hWZ.eq_of_nhds
  have hz : DifferentiableAt ℝ Z (τ x) := he.symm ▸ hZ
  have ed := hWZ.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x hz hτ,he] at ed
  have d : fderiv ℝ Z y w = fderiv ℝ (changeFrame K u W) x v := by
    rw [← hw]
    exact DFunLike.congr_fun ed v
  rw [pullback_eq_horizontal h',pullback_eq_horizontal h]
  unfold horizontal
  rw [d,d_changeFrame hK hu hW,ez]
  rw [← hg] at hΔ
  have e := vertical_change hK hrel hΓ hΔ (W x)
  rw [hg] at e
  rw [e,(hK.isSymmSndFDerivAt (by simp)).eq (0,W x),h]
  have hs (a b : V) : ((0 : B), a-b) = (0,a) - (0,b) := by simp
  rw [hs,map_sub]
  abel

end NonlinearBKNMorphism.Linearization.RealChart
