import NonlinearBKNMorphism.Geometry.DolbeaultOperators.DolbeaultInvolutivity
import NonlinearBKNMorphism.Geometry.Subfibrations.RealDolbeaultFrame

/-!
Complexified brackets along an immersion in arbitrary real coordinates.
An ambient field is paired directly with a field along the immersion.
When the second field is itself a restriction this is the usual bracket.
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


/-- The derivative in the first term is on the source, in the second
term on the ambient space. -/
def along (U : R → L) (Y : L → L) (A : R → L) (x w : R) : L :=
  fderiv ℝ A x w - fderiv ℝ Y (U x) (A x)

theorem along_restriction (hu : DifferentiableAt ℝ U x)
    (h : fderiv ℝ U x w = Y (U x)) {Z : L → L} (hz : DifferentiableAt ℝ Z (U x)) :
    along U Y (Z ∘ U) x w = lieBracket ℝ Y Z (U x) := by
  unfold along
  rw [fderiv_comp _ hz hu,ContinuousLinearMap.comp_apply,h]
  rfl

/-- Project the bracket of (Y+iH)/2 and (A+iB)/2 to type (1,0).
The output is the real representative in the graph convention. -/
def projected (U : R → L) (J : L →L[ℝ] L) (Y H : L → L) (A B : R → L) (x w i : R) : L :=
  (4 : ℝ)⁻¹ • (along U Y A x w - along U H B x i +
    J (along U Y B x w + along U H A x i))

theorem projected_restriction (hu : DifferentiableAt ℝ U x)
    (h : fderiv ℝ U x w = Y (U x)) {i : R} (hi : fderiv ℝ U x i = H (U x))
    {Z W : L → L} (hz : DifferentiableAt ℝ Z (U x)) (hw : DifferentiableAt ℝ W (U x))
    (J : L →L[ℝ] L) :
    projected U J Y H (Z ∘ U) (W ∘ U) x w i =
      (4 : ℝ)⁻¹ • ((bracketPair Y H Z W (U x)).1 + J (bracketPair Y H Z W (U x)).2) := by
  unfold projected
  rw [along_restriction hu h hz,along_restriction hu hi hw,along_restriction hu h hw,
    along_restriction hu hi hz]
  rfl

def pushed (U : R → L) (b : R → R) (y : R) : L := fderiv ℝ U y (b y)

/-- Difference from the field induced by a constant source vector. -/
def error (U : R → L) (Y : L → L) (w y : R) : L := Y (U y) - fderiv ℝ U y w

theorem error_regular (hu : ContDiffAt ℝ 2 U x)
    (hY : DifferentiableAt ℝ Y (U x)) (w : R) :
    DifferentiableAt ℝ (error U Y w) x :=
  (hY.comp x (hu.differentiableAt two_ne_zero)).sub
    (((hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _))

/-- The error derivative records the ambiguity of extending a single
tangent vector to an ambient field. -/
theorem along_pushed (hu : ContDiffAt ℝ 2 U x) (hY : DifferentiableAt ℝ Y (U x))
    (hb : DifferentiableAt ℝ b x) (w : R) :
    along U Y (pushed U b) x w = fderiv ℝ U x (fderiv ℝ b x w) -
      fderiv ℝ (error U Y w) x (b x) := by
  have h := ((hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
  have hd : fderiv ℝ (pushed U b) x w =
      fderiv ℝ U x (fderiv ℝ b x w) + fderiv ℝ (fderiv ℝ U) x w (b x) :=
    DFunLike.congr_fun (h.clm_apply hb.hasFDerivAt).fderiv w
  have he (r : R) : fderiv ℝ (error U Y w) x r =
      fderiv ℝ Y (U x) (fderiv ℝ U x r) - fderiv ℝ (fderiv ℝ U) x r w := by
    have h₁ := hY.hasFDerivAt.comp x (hu.differentiableAt two_ne_zero).hasFDerivAt
    have h₂ := h.clm_apply (hasFDerivAt_const (𝕜 := ℝ) w x)
    change fderiv ℝ (Y ∘ U - fun y => fderiv ℝ U y w) x r = _
    rw [(h₁.sub h₂).fderiv]
    simp
  unfold along
  rw [hd,he,hu.isSymmSndFDerivAt (by simp) w (b x)]
  unfold pushed
  abel

end NonlinearBKNMorphism.Subfibrations.Bott
