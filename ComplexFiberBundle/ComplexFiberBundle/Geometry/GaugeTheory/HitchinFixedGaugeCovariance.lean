import ComplexFiberBundle.Geometry.GaugeTheory.HitchinFixedGaugeAction

/-! # Gauge covariance of the fixed-curve holomorphic Higgs equation -/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry.HitchinSlice

namespace GaugeBimodule

variable {A E F Y : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- A coefficient product that is bilinear and balanced over the
gauge algebra, with values in a third coefficient space. -/
structure Product (B : GaugeBimodule A E) (C : GaugeBimodule A F) (D : GaugeBimodule A Y) where
  mul : E →L[ℂ] F →L[ℂ] Y
  left : ∀ a x y, mul (B.left a x) y = D.left a (mul x y)
  right : ∀ a x y, mul x (C.right a y) = D.right a (mul x y)
  balanced : ∀ a x y, mul (B.right a x) y = mul x (C.left a y)

variable {B : GaugeBimodule A E} {C : GaugeBimodule A F} {D : GaugeBimodule A Y}

/-- Conjugation crosses the product because the two middle factors
cancel in the balanced pairing. -/
theorem Product.mul_conjugate (p : Product B C D) (g : Aˣ) (x : E) (y : F) :
    p.mul (B.conjugate g x) (C.conjugate g y) = D.conjugate g (p.mul x y) := by
  simp only [conjugate, ContinuousLinearMap.comp_apply]
  rw [p.right, p.balanced, ← C.left_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, C.left_one,
    p.left]

theorem conjugate_eq_zero_iff (D : GaugeBimodule A Y) (g : Aˣ) (y : Y) :
    D.conjugate g y = 0 ↔ y = 0 := by
  constructor
  · intro h
    have eq := congrArg (D.conjugate g⁻¹) h
    rwa [← D.conjugate_mul, inv_mul_cancel, D.conjugate_one, map_zero] at eq
  · rintro rfl
    exact map_zero _

end GaugeBimodule

variable {A H K Y : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- The covariant Dolbeault operators on gauge and Higgs coefficients.
The products evaluate mixed forms in the order (0,1), (1,0). -/
structure DolbeaultGaugeModel (A H K Y : Type*) [NormedRing A] [NormedAlgebra ℂ A]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] where
  connection : GaugeBimodule A H
  higgs : GaugeBimodule A K
  mixed : GaugeBimodule A Y
  forward : GaugeBimodule.Product connection higgs mixed
  reverse : GaugeBimodule.Product higgs connection mixed
  dbarZero : A →L[ℂ] H
  dbar : K →L[ℂ] Y
  zeroLeibniz : ∀ a b, dbarZero (a * b) =
    connection.left a (dbarZero b) + connection.right b (dbarZero a)
  leftLeibniz : ∀ a ψ, dbar (higgs.left a ψ) =
    mixed.left a (dbar ψ) + forward.mul (dbarZero a) ψ
  rightLeibniz : ∀ a ψ, dbar (higgs.right a ψ) =
    mixed.right a (dbar ψ) + reverse.mul ψ (dbarZero a)

namespace DolbeaultGaugeModel

variable (M : DolbeaultGaugeModel A H K Y)

def bracket : K →L[ℂ] H →L[ℂ] Y :=
  (2 * Complex.I)⁻¹ • (M.forward.mul.flip - M.reverse.mul)

theorem bracket_scale (ψ : K) (β : H) :
    M.bracket ψ ((2 * Complex.I) • β) = M.forward.mul β ψ - M.reverse.mul ψ β := by
  have h : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  rw [map_smul]
  simp only [bracket, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.flip_apply, smul_smul, mul_inv_cancel₀ h, one_smul]

theorem bracket_conjugate (g : Aˣ) (ψ : K) (β : H) :
    M.bracket (M.higgs.conjugate g ψ) (M.connection.conjugate g β) =
      M.mixed.conjugate g (M.bracket ψ β) := by
  simp [bracket, M.forward.mul_conjugate, M.reverse.mul_conjugate]

theorem dbarZero_inv (g : Aˣ) :
    M.dbarZero (↑g⁻¹ : A) =
      -M.connection.left (↑g⁻¹ : A) (M.connection.right (↑g⁻¹ : A) (M.dbarZero (g : A))) := by
  have eq := M.zeroLeibniz (g : A) (↑g⁻¹ : A)
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one,
    fixedGauge_dbarZero_one M.connection M.dbarZero M.zeroLeibniz] at eq
  have h := congrArg (M.connection.left (↑g⁻¹ : A)) eq
  rw [map_zero, map_add, ← M.connection.left_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    M.connection.left_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Differentiating the conjugation of a Higgs coefficient produces
the two terms accounted for by the change of Dolbeault connection. -/
theorem dbar_conjugate (g : Aˣ) (ψ : K) :
    let shift := M.connection.right (↑g⁻¹ : A) (M.dbarZero (g : A))
    M.dbar (M.higgs.conjugate g ψ) = M.mixed.conjugate g (M.dbar ψ) +
      (M.forward.mul shift (M.higgs.conjugate g ψ) - M.reverse.mul (M.higgs.conjugate g ψ) shift) := by
  simp only [GaugeBimodule.conjugate, ContinuousLinearMap.comp_apply]
  rw [M.rightLeibniz, M.leftLeibniz, map_add, M.dbarZero_inv, map_neg, M.forward.right,
    M.forward.balanced, ← M.higgs.left_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    M.higgs.left_one, M.reverse.balanced]
  abel

/-- The holomorphic Higgs residual is equivariant for the fixed-curve
complex gauge action. -/
theorem fixedHiggsEquation_gauge (φ : K) (g : Aˣ) (p : H × K) :
    fixedHiggsEquation M.dbar M.bracket φ (fixedGaugeTransform M.connection M.higgs M.dbarZero φ g p) =
      M.mixed.conjugate g (fixedHiggsEquation M.dbar M.bracket φ p) := by
  simp only [fixedHiggsEquation, fixedGaugeTransform]
  rw [show φ + (M.higgs.conjugate g (φ + p.2) - φ) = M.higgs.conjugate g (φ + p.2) by abel,
    M.dbar_conjugate, map_sub, M.bracket_scale, M.bracket_conjugate]
  simp only [map_add]
  abel

/-- The gauge group acts on solutions of the fixed-curve equation. -/
def solutionMulAction (φ : K) :
    MulAction Aˣ (Subtype (fun p => fixedHiggsEquation M.dbar M.bracket φ p = 0)) where
  smul g p := ⟨fixedGaugeTransform M.connection M.higgs M.dbarZero φ g p.val, by
    rw [M.fixedHiggsEquation_gauge, p.property, map_zero]⟩
  one_smul p := Subtype.ext
    (fixedGaugeTransform_one M.connection M.higgs M.dbarZero φ p.val
      (fixedGauge_dbarZero_one M.connection M.dbarZero M.zeroLeibniz))
  mul_smul g h p := Subtype.ext
    (fixedGaugeTransform_mul M.connection M.higgs M.dbarZero φ M.zeroLeibniz g h p.val)

theorem fixedHiggsEquation_gauge_eq_zero_iff (φ : K) (g : Aˣ) (p : H × K) :
    fixedHiggsEquation M.dbar M.bracket φ (fixedGaugeTransform M.connection M.higgs M.dbarZero φ g p) = 0
      ↔ fixedHiggsEquation M.dbar M.bracket φ p = 0 := by
  rw [M.fixedHiggsEquation_gauge, M.mixed.conjugate_eq_zero_iff]

section Complete

variable [CompleteSpace A]

/-- The analytic gauge chart preserves the equation on a neighborhood
where the gauge parameter represents a unit. -/
theorem fixedHiggsEquation_localGauge_iff (φ : K) :
    ∀ᶠ ξ : A in 𝓝 0, ∀ p : H × K,
      fixedHiggsEquation M.dbar M.bracket φ
          (fixedGaugeLocalAction M.connection M.higgs M.dbarZero φ (ξ,p)) = 0
        ↔ fixedHiggsEquation M.dbar M.bracket φ p = 0 := by
  filter_upwards [unitGaugeParameter_eventually_val (A := A)] with ξ val p
  rw [fixedGaugeLocalAction_eq_transform M.connection M.higgs M.dbarZero φ _ val]
  exact M.fixedHiggsEquation_gauge_eq_zero_iff φ _ p

/-- The composition of the two fixed-curve deformation operators is
zero by differentiation of gauge invariance at a solution. -/
theorem fixedHiggsLinearization_comp_gauge (φ : K) (holomorphic : M.dbar φ = 0) :
    (fixedHiggsLinearization M.dbar M.bracket φ).comp
      (fixedGaugeLinearization M.higgs M.dbarZero φ) = 0 := by
  let incl := ContinuousLinearMap.inl ℂ A (H × K)
  let orbit := fixedGaugeLocalAction M.connection M.higgs M.dbarZero φ ∘ incl
  have atOne := fixedGauge_dbarZero_one M.connection M.dbarZero M.zeroLeibniz
  have ho : HasFDerivAt orbit (fixedGaugeLinearization M.higgs M.dbarZero φ) 0 := by
    have outer : HasFDerivAt (fixedGaugeLocalAction M.connection M.higgs M.dbarZero φ)
        ((fixedGaugeLinearization M.higgs M.dbarZero φ).coprod (ContinuousLinearMap.id ℂ (H × K)))
        (incl 0) := by
      rw [map_zero]
      exact fixedGaugeLocalAction_hasFDerivAt M.connection M.higgs M.dbarZero φ atOne
    refine (outer.comp (0 : A) incl.hasFDerivAt).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro u
    change fixedGaugeLinearization M.higgs M.dbarZero φ u + 0 = _
    rw [add_zero]
  have center : orbit 0 = 0 := by
    change fixedGaugeLocalAction M.connection M.higgs M.dbarZero φ (incl 0) = 0
    rw [map_zero]
    exact fixedGaugeLocalAction_zero M.connection M.higgs M.dbarZero φ 0 atOne
  have hres : HasFDerivAt (fixedHiggsEquation M.dbar M.bracket φ)
      (fixedHiggsLinearization M.dbar M.bracket φ) (orbit 0) := by
    rw [center]
    exact fixedHiggsEquation_hasFDerivAt M.dbar M.bracket φ
  have zero : fixedHiggsEquation M.dbar M.bracket φ ∘ orbit =ᶠ[𝓝 (0 : A)] fun _ => 0 := by
    filter_upwards [M.fixedHiggsEquation_localGauge_iff φ] with ξ hξ
    exact (hξ 0).2 (by simp [fixedHiggsEquation, holomorphic])
  exact (hres.comp (0 : A) ho).unique ((hasFDerivAt_const (0 : A) (c := (0 : Y))).congr_of_eventuallyEq zero)

end Complete

end DolbeaultGaugeModel

end NonlinearHodge.PaperGeometry.HitchinSlice
