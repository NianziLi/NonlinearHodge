import NonlinearBKNMorphism.Geometry.Vertical.BracketProjection

/-!
# Projection along both horizontal types in smooth coordinates

The two real parts of a complex horizontal field may vary with the
fiber. Subtracting the horizontal lift of the bracket's base component
cancels the two derivatives of those base directions.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vertical.Native

open Filter Complex VectorField Linearization Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle
open scoped Topology ContDiff
open private NonlinearBKNMorphism.Vertical.Native.bracket_split from
  NonlinearBKNMorphism.Geometry.Vertical.BracketProjection

universe u
set_option maxHeartbeats 600000
variable {B W : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]

local notation "U" => B × W

def verticalSlot (H : B →L[ℝ] W) : (B × W) →L[ℝ] W :=
  ContinuousLinearMap.snd ℝ B W - H.comp (ContinuousLinearMap.fst ℝ B W)

variable {X Y Z Q : B × W → B × W} {F : B × W → W} {x : B × W} {H : B × W → B →L[ℝ] W}

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] in
private theorem horizontal_deriv (dX : DifferentiableAt ℝ X x)
    (dH : DifferentiableAt ℝ H x) (hX : ∀ᶠ y in 𝓝 x, (X y).2 = H y (X y).1) (v : U) :
    verticalSlot (H x) (fderiv ℝ X x v) = fderiv ℝ (fun y => H y (X x).1) x v := by
  have e : Prod.snd ∘ X =ᶠ[𝓝 x] (fun y => H y (X y).1) := hX
  have dl := hasFDerivAt_snd.comp x dX.hasFDerivAt
  have dr := dH.hasFDerivAt.clm_apply (hasFDerivAt_fst.comp x dX.hasFDerivAt)
  have eq := DFunLike.congr_fun ((dl.fderiv.symm.trans e.fderiv_eq).trans dr.fderiv) v
  have e₁ : fderiv ℝ (fun y => H y (X x).1) x v = fderiv ℝ H x v (X x).1 := by
    rw [(dH.hasFDerivAt.clm_apply (hasFDerivAt_const (X x).1 x)).fderiv]
    simp
  change (fderiv ℝ X x v).2 - H x (fderiv ℝ X x v).1 = _
  rw [e₁,sub_eq_iff_eq_add,add_comm]
  exact eq

theorem model_horizontal_bracket (dX : DifferentiableAt ℝ X x) (dY : DifferentiableAt ℝ Y x)
    (dH : DifferentiableAt ℝ H x) (hF : DifferentiableAt ℝ F x)
    (hX : ∀ᶠ y in 𝓝 x, (X y).2 = H y (X y).1)
    (hY : ∀ᶠ y in 𝓝 x, (Y y).2 = H y (Y y).1)
    (hZ : ∀ᶠ y in 𝓝 x, Z y = (0,F y)) (hQ : ∀ᶠ y in 𝓝 x, Q y = (0,-(I • F y))) :
    splitC false (verticalSlot (H x) (bracketRe X Y Z Q x))
        (verticalSlot (H x) (bracketIm X Y Z Q x)) =
      splitC false
        (fderiv ℝ F x (X x) - verticalPrime (fun y => H y (X x).1) x (F x))
        (fderiv ℝ F x (Y x) - verticalPrime (fun y => H y (Y x).1) x (F x)) := by
  let K := ContinuousLinearMap.lsmul ℝ ℂ (E := W) I
  have dz (t : U) : fderiv ℝ Z x t = (0, fderiv ℝ F x t) := by
    have e : Z =ᶠ[𝓝 x] fun y => (0,F y) := hZ
    rw [e.fderiv_eq, ((hasFDerivAt_const (0:B) x).prodMk hF.hasFDerivAt).fderiv]
    rfl
  have dq (t : U) : fderiv ℝ Q x t = (0, -(I • fderiv ℝ F x t)) := by
    have e : Q =ᶠ[𝓝 x] fun y => (0,-((K ∘ F) y)) := hQ
    exact DFunLike.congr_fun (e.fderiv_eq.trans ((hasFDerivAt_const (0:B) x).prodMk
      (K.hasFDerivAt.comp x hF.hasFDerivAt).neg).fderiv) t
  have eq : Q x = -((0:B),I • F x) := by simp [hQ.self_of_nhds]
  have hv (w : W) : verticalSlot (H x) (0,w) = w := by
    change w - H x 0 = w
    rw [map_zero,sub_zero]
  simp only [bracketRe,bracketIm,lieBracket,map_smul,map_sub,map_add,dz,dq,hv,
    hZ.self_of_nhds,eq,map_neg,horizontal_deriv dX dH hX,horizontal_deriv dY dH hY,
    sub_neg_eq_add]
  rw [NonlinearBKNMorphism.Vertical.Native.bracket_split,anti_sub]
  unfold verticalPrime
  rw [anti_interchange]

end NonlinearBKNMorphism.Vertical.Native
