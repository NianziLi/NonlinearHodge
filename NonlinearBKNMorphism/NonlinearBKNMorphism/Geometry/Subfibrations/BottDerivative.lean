import NonlinearBKNMorphism.Geometry.Subfibrations.BottBracket

/-!
For a pseudo-holomorphic immersion the projected complex bracket on a
field in the tangent image is the pushforward of its ordinary Dolbeault
derivative. Terms depending on the extension of the (0,1) input cancel.
-/

noncomputable section
open Filter
open scoped ContDiff Topology
open NonlinearHodge.PaperGeometry.ComplexConnections
open VectorField

namespace NonlinearBKNMorphism.Subfibrations.Bott

universe u
variable {R L : Type u} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {U : R → L} {Y H : L → L} {A B b : R → R} {x w : R}

variable [NormedSpace ℂ R] [IsScalarTower ℝ ℂ R]
    {J : L → L →L[ℝ] L}

local notation "ii" => Complex.I

/-- The imaginary companion of a real coefficient in a (1,0) field. -/
def imag (b : R → R) (t : R) := -(ii • b t)

def mixed (b : R → R) (x w : R) : R :=
  (2 : ℝ)⁻¹ • (fderiv ℝ b x w + ii • fderiv ℝ b x (ii • w))

private theorem imag_diff (hb : DifferentiableAt ℝ b x) :
    DifferentiableAt ℝ (imag b) x :=
  (hb.const_smul ii).neg

private theorem imag_d (hb : DifferentiableAt ℝ b x) (v : R) :
    fderiv ℝ (imag b) x v = -(ii • fderiv ℝ b x v) := by
  have h := (hb.hasFDerivAt.const_smul ii).neg
  exact DFunLike.congr_fun h.fderiv v

omit [IsScalarTower ℝ ℂ R] in
theorem error_J (hu : ContDiffAt ℝ 2 U x)
    (hj : DifferentiableAt ℝ J (U x))
    (hY : DifferentiableAt ℝ Y (U x))
    (hw : fderiv ℝ U x w = Y (U x))
    (hH : ∀ᶠ z in 𝓝 (U x), H z = J z (Y z))
    (hp : ∀ᶠ y in 𝓝 x, ∀ v, fderiv ℝ U y (ii • v) = J (U y) (fderiv ℝ U y v))
    (v : R) :
    fderiv ℝ (error U H (ii • w)) x v =
      J (U x) (fderiv ℝ (error U Y w) x v) := by
  have hd := hu.differentiableAt two_ne_zero
  have he : error U H (ii • w) =ᶠ[𝓝 x] fun y => (J ∘ U) y (error U Y w y) := by
    filter_upwards [hp,hd.continuousAt.eventually hH] with y hy h
    simp only [error,Function.comp_apply,h,hy,map_sub]
  have hz : error U Y w x = 0 := by unfold error; rw [hw,sub_self]
  have h := (hj.comp x hd).hasFDerivAt.clm_apply (error_regular hu hY w).hasFDerivAt
  rw [he.fderiv_eq,h.fderiv]
  simp [hz]


/-- No complex coordinates or integrability are assumed on the target. -/
theorem projected_pushed (hu : ContDiffAt ℝ 2 U x)
    (hj : DifferentiableAt ℝ J (U x)) (hsq : ∀ a, J (U x) (J (U x) a) = -a)
    (hY : DifferentiableAt ℝ Y (U x)) (hw : fderiv ℝ U x w = Y (U x))
    (hH : ∀ᶠ z in 𝓝 (U x), H z = J z (Y z))
    (hp : ∀ᶠ y in 𝓝 x, ∀ v, fderiv ℝ U y (ii • v) = J (U y) (fderiv ℝ U y v))
    (hb : DifferentiableAt ℝ b x) :
    projected U (J (U x)) Y H (pushed U b) (pushed U (imag b)) x w (ii • w) =
      fderiv ℝ U x (mixed b x w) := by
  have hh : DifferentiableAt ℝ H (U x) := (hj.clm_apply hY).congr_of_eventuallyEq hH
  have he := error_J hu hj hY hw hH hp
  have hi := hp.self_of_nhds
  unfold projected mixed
  rw [along_pushed hu hY hb,along_pushed hu hh (imag_diff hb),
    along_pushed hu hY (imag_diff hb),along_pushed hu hh hb,he,he,imag_d hb,imag_d hb]
  simp only [map_neg,map_smul,map_add,map_sub,hi,hsq]
  module

end NonlinearBKNMorphism.Subfibrations.Bott
