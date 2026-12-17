import ComplexFiberBundle.Geometry.Energy.SemisimpleFixedPotential

/-! # Pullback of the energy two-form

Exterior differentiation commutes with pullback under a C²
parametrization. The second derivatives of the parametrization
cancel in pairs by symmetry and skew-symmetry.
-/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry

set_option maxSynthPendingDepth 5
set_option maxHeartbeats 1900000

variable {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {x : U}

namespace RelativeSymplectic

/-- The exterior derivative depends only on the germ of the bilinear form. -/
theorem exterior_congr {Ω η : U → Form U} (h : Ω =ᶠ[𝓝 x] η) (a b c : U) :
    exterior Ω x a b c = exterior η x a b c := by
  rw [exterior, exterior, h.fderiv_eq]

/-- Smooth pullbacks of smooth fields of bilinear forms are smooth. -/
theorem pullback_smooth {f : U → X} {Ω : X → Form X}
    (hf : ContDiffAt ℝ ∞ f x) (hΩ : ContDiffAt ℝ ∞ Ω (f x)) :
    ContDiffAt ℝ ∞ (fun y => (Ω (f y)).bilinearComp (fderiv ℝ f y) (fderiv ℝ f y)) x := by
  let D := fderiv ℝ f
  let L := (ContinuousLinearMap.compL ℝ U X ℝ).flip
  have hd : ContDiffAt ℝ ∞ D x := hf.fderiv_right (by simp)
  have hL : ContDiffAt ℝ ∞ (fun y => L (D y)) x := L.contDiff.contDiffAt.comp x hd
  exact hL.clm_comp ((hΩ.comp x hf).clm_comp hd)

/-- Naturality of the exterior derivative. It suffices that the form be
skew at the image point, and the parametrization need not be invertible. -/
theorem exterior_pullback {f : U → X} {Ω : X → Form X}
    (hf : ContDiffAt ℝ 2 f x) (hΩ : DifferentiableAt ℝ Ω (f x))
    (skew : ∀ a b, Ω (f x) a b = -Ω (f x) b a) (a b c : U) :
    exterior (fun y => (Ω (f y)).bilinearComp (fderiv ℝ f y) (fderiv ℝ f y)) x a b c =
      exterior Ω (f x) (fderiv ℝ f x a) (fderiv ℝ f x b) (fderiv ℝ f x c) := by
  let D := fderiv ℝ f
  let H := fderiv ℝ D x
  let L := (ContinuousLinearMap.compL ℝ U X ℝ).flip
  let pull := fun y => (Ω (f y)).bilinearComp (D y) (D y)
  have hd : HasFDerivAt D H x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hL := L.hasFDerivAt.comp x hd
  have hg := hΩ.hasFDerivAt.comp x (hf.differentiableAt (by norm_num)).hasFDerivAt
  have h : HasFDerivAt pull _ x := hL.clm_comp (hg.clm_comp hd)
  have rate (u v w : U) :
      fderiv ℝ pull x u v w =
        Ω (f x) (H u v) (D x w) + fderiv ℝ Ω (f x) (D x u) (D x v) (D x w) +
          Ω (f x) (D x v) (H u w) := by
    rw [h.fderiv]
    simp only [L, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, Function.comp_apply]
    rfl
  have symm (u v : U) : H u v = H v u := (hf.isSymmSndFDerivAt (by simp)).eq u v
  change exterior pull x a b c = exterior Ω (f x) (D x a) (D x b) (D x c)
  rw [exterior, exterior, rate, rate, rate, symm b a, symm c a, symm c b,
    skew (D x b) (H a c), skew (D x c) (H a b), skew (D x a) (H b c)]
  ring

end RelativeSymplectic

namespace SemisimpleEnergy

/-- The energy form stays closed under arbitrary smooth parametrizations
of a fixed product chart. -/
theorem energyLeviTwoForm_fixed_pullback_closed
    {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (I : B →L[ℝ] B) (J : V →L[ℝ] V) {f : U → B × V} {E : B × V → ℝ}
    (hx : ContDiffAt ℝ ∞ f x) (hE : ContDiffAt ℝ ∞ E (f x)) (a b c : U) :
    RelativeSymplectic.exterior (fun y =>
      (energyLeviTwoForm E I (fun _ => J) (f y)).bilinearComp (fderiv ℝ f y) (fderiv ℝ f y))
      x a b c = 0 := by
  rw [RelativeSymplectic.exterior_pullback (hx.of_le (WithTop.coe_le_coe.mpr le_top))
    ((energyLeviTwoForm_fixed_smooth I J hE).differentiableAt (by simp))
    (energyLeviTwoForm_skew E I (fun _ => J) (f x))]
  exact energyLeviTwoForm_fixed_closed I J hE _ _ _

end SemisimpleEnergy

end NonlinearHodge.PaperGeometry
