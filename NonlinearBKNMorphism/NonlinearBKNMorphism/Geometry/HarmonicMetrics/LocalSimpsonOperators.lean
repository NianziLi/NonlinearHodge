import NonlinearBKNMorphism.Geometry.HarmonicMetrics.LocalReductionCoefficients
import NonlinearBKNMorphism.Geometry.HiggsBundles.PseudocurvatureCorrespondence
import Mathlib.Tactic.Module

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open NzLean.Algebra.RealFormDifferentialExtension
open NzLean.ComplexGeometry.AssociatedBundle NzLean.DifferentialGeometry.Lemma232
open NzLean.NonlinearHarmonicMetrics.Lemma54
open scoped Topology Manifold ContDiff

namespace ComplexFiberBundle.Geometry.HarmonicMetrics

universe u

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable (G : ComplexManifold.{u}) [Group G.carrier]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    (K : Subgroup G.carrier) (X : Submodule ℝ G.model) [ChartedSpace X K]
    (hsplit : Function.Bijective (fun z : X × X =>
      differential X G.model K.subtype z.1 + Complex.I • differential X G.model K.subtype z.2))
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℂ G.model]

/-- Minus compact conjugation. Its fixed vectors are precisely the
self-adjoint directions, the sign convention for conjugate Higgs fields. -/
def compactStar : G.model →L[ℝ] G.model :=
  imaginaryProjection G K X hsplit - compactProjection G K X hsplit

theorem compactStar_split (r s : X) :
    compactStar G K X hsplit (realSplit G K X hsplit (r,s)) =
      realSplit G K X hsplit (-r,s) := by
  change Complex.I • differential X G.model K.subtype
        ((realSplit G K X hsplit).symm (realSplit G K X hsplit (r,s))).2 -
      differential X G.model K.subtype
        ((realSplit G K X hsplit).symm (realSplit G K X hsplit (r,s))).1 = _
  rw [ContinuousLinearEquiv.symm_apply_apply, realSplit_apply, map_neg]
  abel

theorem compactStar_I (z : G.model) :
    compactStar G K X hsplit (Complex.I • z) =
      -(Complex.I • compactStar G K X hsplit z) := by
  have h (r s : X) : Complex.I • realSplit G K X hsplit (r,s) =
      realSplit G K X hsplit (-s,r) := by
    rw [realSplit_apply,realSplit_apply,smul_add,smul_smul,Complex.I_mul_I,
      neg_one_smul,map_neg,add_comm]
  obtain ⟨⟨r,s⟩,rfl⟩ := (realSplit G K X hsplit).surjective z
  rw [h,compactStar_split,compactStar_split,h,← map_neg]
  simp

theorem compactStar_imag (z : G.model) :
    compactStar G K X hsplit (imaginaryProjection G K X hsplit z) =
      imaginaryProjection G K X hsplit z := by
  let s := ((realSplit G K X hsplit).symm z).2
  have he : imaginaryProjection G K X hsplit z = realSplit G K X hsplit (0,s) := by
    rw [realSplit_apply,map_zero,zero_add]
    rfl
  rw [he,compactStar_split,neg_zero]

variable [NormedSpace ℂ E] (a : E → G.carrier)

/-- The Chern coefficient in the unitary frame is compact conjugation
of the anti-linear connection coefficient. -/
def unitaryChern10 (x v : E) : G.model :=
  -compactStar G K X hsplit (coeff01 (localA G a x v) (localA G a x (Complex.I • v)))

/-- Simpson's half-difference, before passing back to the flat frame. -/
def unitaryTheta10 (x v : E) : G.model :=
  (2:ℂ)⁻¹ • (coeff10 (localA G a x v) (localA G a x (Complex.I • v)) -
    unitaryChern10 G K X hsplit a x v)

theorem unitaryTheta10_eq (x v : E) :
    unitaryTheta10 G K X hsplit a x v = coeff10 (localPsi G K X hsplit a x v)
      (localPsi G K X hsplit a x (Complex.I • v)) := by
  let c := compactStar G K X hsplit
  have hu (w : E) : localA G a x w + c (localA G a x w) =
      localPsi G K X hsplit a x w + localPsi G K X hsplit a x w := by
    change localA G a x w + (localPsi G K X hsplit a x w - localAK G K X hsplit a x w) = _
    have he := DFunLike.congr_fun (localA_split G K X hsplit a x) w
    rw [← he,add_apply]
    abel
  unfold unitaryTheta10 unitaryChern10
  rw [sub_neg_eq_add]
  have h : ∀ (r s : G.model), coeff10 r s + c (coeff01 r s) =
      coeff10 (r + c r) (s + c s) := by
    intro r s
    exact (congrArg (splitC true r s + ·)
      (splitC_anti c (compactStar_I G K X hsplit) true r s).symm).trans
        (splitC_add true r (c r) s (c s)).symm
  change (2:ℂ)⁻¹ • (_ + c _) = _
  rw [h,hu,hu]
  change (2:ℂ)⁻¹ • splitC true (_ + _) (_ + _) = splitC true _ _
  rw [splitC_add,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem unitaryBar_eq (x v : E) :
    compactStar G K X hsplit (unitaryTheta10 G K X hsplit a x v) =
      coeff01 (localPsi G K X hsplit a x v) (localPsi G K X hsplit a x (Complex.I • v)) := by
  have e := splitC_anti (compactStar G K X hsplit) (compactStar_I G K X hsplit) false
    (localPsi G K X hsplit a x v) (localPsi G K X hsplit a x (Complex.I • v))
  have h (u : E) : compactStar G K X hsplit (localPsi G K X hsplit a x u) =
      localPsi G K X hsplit a x u := compactStar_imag G K X hsplit (localA G a x u)
  rw [h,h] at e
  rw [unitaryTheta10_eq]
  exact e.symm

theorem unitaryDbar_eq (x v : E) :
    coeff01 (localA G a x v) (localA G a x (Complex.I • v)) -
      compactStar G K X hsplit (unitaryTheta10 G K X hsplit a x v) =
      coeff01 (localAK G K X hsplit a x v) (localAK G K X hsplit a x (Complex.I • v)) := by
  rw [unitaryBar_eq,← localA_split G K X hsplit a x]
  simp only [add_apply]
  change splitC false (_ + _) (_ + _) - splitC false _ _ = splitC false _ _
  rw [splitC_add,add_sub_cancel_right]

/-- Dolbeault correction and Higgs form in the flat frame, expressed in
source coordinates centered at x for the local curvature formula. -/
def flatB (x u z : E) : G.model :=
  -coeff01 (localAlpha G K X hsplit a (x+z) u)
    (localAlpha G K X hsplit a (x+z) (Complex.I • u))

def flatT (x u z : E) : G.model :=
  coeff10 (localAlpha G K X hsplit a (x+z) u)
    (localAlpha G K X hsplit a (x+z) (Complex.I • u))

/-- The flat (0,1) potential vanishes, so subtract the induced
conjugate from zero after transporting out of the unitary frame. -/
def simpsonB (x u z : E) : G.model :=
  0 - localAd G (a (x+z)) (compactStar G K X hsplit (unitaryTheta10 G K X hsplit a (x+z) u))

def simpsonT (x u z : E) : G.model :=
  localAd G (a (x+z)) (unitaryTheta10 G K X hsplit a (x+z) u)

theorem localSimpsonIdentification (x : E) :
    simpsonB G K X hsplit a x = flatB G K X hsplit a x ∧
    simpsonT G K X hsplit a x = flatT G K X hsplit a x := by
  constructor
  · funext u z
    rw [simpsonB,unitaryBar_eq,zero_sub,flatB,localAlpha_apply,localAlpha_apply]
    exact congrArg Neg.neg (splitC_map (localAd G (a (x+z))).toLinearMap false _ _).symm
  · funext u z
    rw [simpsonT,unitaryTheta10_eq,flatT,localAlpha_apply,localAlpha_apply]
    exact (splitC_map (localAd G (a (x+z))).toLinearMap true _ _).symm

end ComplexFiberBundle.Geometry.HarmonicMetrics
end
