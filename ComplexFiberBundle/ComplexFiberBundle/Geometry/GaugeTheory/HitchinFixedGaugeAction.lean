import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinFixedDolbeault
import Mathlib.Analysis.Normed.Ring.Units

/-! # Complex gauge action in fixed-curve Dolbeault coordinates -/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry.HitchinSlice

/-- The bounded left and right multiplications of gauge coefficients
on a Sobolev space of forms. Their orders may differ. -/
structure GaugeBimodule (A E : Type*) [NormedRing A] [NormedAlgebra ℂ A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] where
  left : A →L[ℂ] E →L[ℂ] E
  right : A →L[ℂ] E →L[ℂ] E
  left_one : ∀ x, left 1 x = x
  right_one : ∀ x, right 1 x = x
  left_mul : ∀ a b x, left (a * b) x = left a (left b x)
  right_mul : ∀ a b x, right (a * b) x = right b (right a x)
  commute : ∀ a b x, right b (left a x) = left a (right b x)

namespace GaugeBimodule

variable {A E : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] (B : GaugeBimodule A E)

/-- Conjugation of form coefficients by a unit. -/
def conjugate (g : Aˣ) : E →L[ℂ] E :=
  (B.right (↑g⁻¹ : A)).comp (B.left (g : A))

@[simp] theorem conjugate_one (x : E) : B.conjugate 1 x = x := by
  simp [conjugate, B.left_one, B.right_one]

theorem conjugate_mul (g h : Aˣ) (x : E) :
    B.conjugate (g * h) x = B.conjugate g (B.conjugate h x) := by
  simp only [conjugate, ContinuousLinearMap.comp_apply, mul_inv_rev, Units.val_mul,
    B.left_mul, B.right_mul, B.commute]

/-- The derivative of conjugation in the gauge parameter 1 - ξ. -/
def conjugateLinearization (φ : E) : A →L[ℂ] E :=
  (B.right.flip φ) - (B.left.flip φ)

end GaugeBimodule

variable {A H K : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
  (B : GaugeBimodule A H) (C : GaugeBimodule A K)
  (dbarZero : A →L[ℂ] H) (φ : K)

/-- CTW's connection coordinate is scaled by 2i. All fields here
are centered at the reference Dolbeault operator and Higgs field. -/
def fixedGaugeTransform (g : Aˣ) (p : H × K) : H × K :=
  (B.conjugate g p.1 - (2 * Complex.I) • B.right (↑g⁻¹ : A) (dbarZero (g : A)),
    C.conjugate g (φ + p.2) - φ)

theorem fixedGauge_dbarZero_one
    (leibniz : ∀ a b, dbarZero (a * b) = B.left a (dbarZero b) + B.right b (dbarZero a)) :
    dbarZero 1 = 0 := by
  have eq := leibniz 1 1
  rw [one_mul, B.left_one, B.right_one] at eq
  exact left_eq_add.mp eq

@[simp] theorem fixedGaugeTransform_one (p : H × K) (atOne : dbarZero 1 = 0) :
    fixedGaugeTransform B C dbarZero φ 1 p = p := by
  ext <;> simp [fixedGaugeTransform, atOne, add_comm]

/-- The affine term in the action is a cocycle by the Leibniz rule. -/
theorem fixedGaugeTransform_mul
    (leibniz : ∀ a b, dbarZero (a * b) = B.left a (dbarZero b) + B.right b (dbarZero a))
    (g h : Aˣ) (p : H × K) :
    fixedGaugeTransform B C dbarZero φ (g * h) p =
      fixedGaugeTransform B C dbarZero φ g (fixedGaugeTransform B C dbarZero φ h p) := by
  have affine (g h : Aˣ) :
      B.right (↑(g * h)⁻¹ : A) (dbarZero ((g * h : Aˣ) : A)) =
      B.conjugate g (B.right (↑h⁻¹ : A) (dbarZero (h : A))) +
        B.right (↑g⁻¹ : A) (dbarZero (g : A)) := by
    have cancel (x : H) : B.right (↑h⁻¹ : A) (B.right (h : A) x) = x := by
      rw [← B.right_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, B.right_one]
    simp only [GaugeBimodule.conjugate, ContinuousLinearMap.comp_apply, mul_inv_rev, Units.val_mul,
      leibniz, B.right_mul, map_add, B.commute, cancel]
  refine Prod.ext ?_ ?_
  · simp only [fixedGaugeTransform, B.conjugate_mul, affine, smul_add, map_sub, map_smul]
    abel
  · simp only [fixedGaugeTransform, C.conjugate_mul]
    rw [show φ + (C.conjugate h (φ + p.2) - φ) = C.conjugate h (φ + p.2) by abel]

/-- Left action of the complex gauge units on the fixed-curve
configuration space. -/
def fixedGaugeMulAction
    (leibniz : ∀ a b, dbarZero (a * b) = B.left a (dbarZero b) + B.right b (dbarZero a)) :
    MulAction Aˣ (H × K) where
  smul := fixedGaugeTransform B C dbarZero φ
  one_smul p := fixedGaugeTransform_one B C dbarZero φ p (fixedGauge_dbarZero_one B dbarZero leibniz)
  mul_smul g h p := fixedGaugeTransform_mul B C dbarZero φ leibniz g h p

/-- Extension of the gauge action in the identity chart g = 1 - ξ.
The value agrees with the unit action whenever 1 - ξ is invertible. -/
def fixedGaugeLocalAction (p : A × (H × K)) : H × K :=
  let g := 1 - p.1
  let k := Ring.inverse g
  (B.right k (B.left g p.2.1) - (2 * Complex.I) • B.right k (dbarZero g),
    C.right k (C.left g (φ + p.2.2)) - φ)

theorem fixedGaugeLocalAction_eq_transform (g : Aˣ) {ξ : A} (val : (g : A) = 1 - ξ) (p : H × K) :
    fixedGaugeLocalAction B C dbarZero φ (ξ,p) = fixedGaugeTransform B C dbarZero φ g p := by
  simp [fixedGaugeLocalAction, fixedGaugeTransform, ← val, GaugeBimodule.conjugate, Ring.inverse_unit]

@[simp] theorem fixedGaugeLocalAction_zero (p : H × K) (atOne : dbarZero 1 = 0) :
    fixedGaugeLocalAction B C dbarZero φ (0,p) = p := by
  rw [fixedGaugeLocalAction_eq_transform B C dbarZero φ 1 (by simp),
    fixedGaugeTransform_one B C dbarZero φ _ atOne]

/-- The fixed-curve part of the infinitesimal complex gauge action, in
CTW's coordinates ((2iη, 0), (β, ψ)). -/
def fixedGaugeLinearization : A →L[ℂ] H × K :=
  ((2 * Complex.I) • dbarZero).prod (C.conjugateLinearization φ)

section Derivative

variable [CompleteSpace A]

theorem fixedGaugeLocalAction_contDiffAt {n : WithTop ℕ∞} (p : H × K) :
    ContDiffAt ℂ n (fixedGaugeLocalAction B C dbarZero φ) (0,p) := by
  let g : A × (H × K) → A := fun p => 1 - p.1
  have hg : ContDiff ℂ n g := contDiff_const.sub contDiff_fst
  have hinv : ContDiffAt ℂ n Ring.inverse (g (0,p)) := by
    simpa [g] using (contDiffAt_ringInverse (𝕜 := ℂ) (n := n) (1 : Aˣ))
  have hk := hinv.comp (0,p) hg.contDiffAt
  have hβ : ContDiff ℂ n (fun p : A × (H × K) => p.2.1) := contDiff_fst.comp contDiff_snd
  have hψ : ContDiff ℂ n (fun p : A × (H × K) => φ + p.2.2) :=
    contDiff_const.add (contDiff_snd.comp contDiff_snd)
  have hB := (B.right.contDiff.contDiffAt.comp (0,p) hk).clm_apply
    (((B.left.contDiff.comp hg).clm_apply hβ).contDiffAt)
  have hC := (C.right.contDiff.contDiffAt.comp (0,p) hk).clm_apply
    (((C.left.contDiff.comp hg).clm_apply hψ).contDiffAt)
  have hD := (B.right.contDiff.contDiffAt.comp (0,p) hk).clm_apply
    (dbarZero.contDiff.comp hg).contDiffAt
  exact (hB.sub (hD.const_smul (2 * Complex.I))).prodMk (hC.sub contDiffAt_const)

/-- The action derivative is the bounded complex gauge operator plus
the identity in the configuration variable. -/
theorem fixedGaugeLocalAction_hasFDerivAt (atOne : dbarZero 1 = 0) :
    HasFDerivAt (fixedGaugeLocalAction B C dbarZero φ)
      ((fixedGaugeLinearization C dbarZero φ).coprod (ContinuousLinearMap.id ℂ (H × K))) 0 := by
  let G := ContinuousLinearMap.fst ℂ A (H × K)
  let P := ContinuousLinearMap.snd ℂ A (H × K)
  let g : A × (H × K) → A := fun p => 1 - G p
  let k := Ring.inverse ∘ g
  have hg : HasFDerivAt g (-G) 0 := G.hasFDerivAt.const_sub 1
  have hInv : HasFDerivAt Ring.inverse (-(ContinuousLinearMap.id ℂ A)) (g 0) := by
    have atId : HasFDerivAt Ring.inverse (-(ContinuousLinearMap.id ℂ A)) (1 : A) := by
      convert hasFDerivAt_ringInverse (𝕜 := ℂ) (1 : Aˣ) using 1
      ext a
      simp [ContinuousLinearMap.mulLeftRight]
    simpa [g, G] using atId
  have hk : HasFDerivAt k G 0 := by
    simpa [k] using hInv.comp (0 : A × (H × K)) hg
  have hβ := ((ContinuousLinearMap.fst ℂ H K).comp P).hasFDerivAt (x := 0)
  have hψ := (((ContinuousLinearMap.snd ℂ H K).comp P).hasFDerivAt (x := 0)).const_add φ
  have hB := (B.right.hasFDerivAt.comp (0 : A × (H × K)) hk).clm_apply
    ((B.left.hasFDerivAt.comp (0 : A × (H × K)) hg).clm_apply hβ)
  have hC := (C.right.hasFDerivAt.comp (0 : A × (H × K)) hk).clm_apply
    ((C.left.hasFDerivAt.comp (0 : A × (H × K)) hg).clm_apply hψ)
  have hD := (B.right.hasFDerivAt.comp (0 : A × (H × K)) hk).clm_apply
    (dbarZero.hasFDerivAt.comp (0 : A × (H × K)) hg)
  refine ((hB.sub (hD.const_smul (2 * Complex.I))).prodMk (hC.sub_const φ)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro p
  apply Prod.ext
  · simp [fixedGaugeLinearization, g, k, G, P, atOne, B.left_one, B.right_one,
      ContinuousLinearMap.mul_apply', sub_eq_add_neg, add_comm]
  · simp [fixedGaugeLinearization, GaugeBimodule.conjugateLinearization, g, k, G, P,
      C.left_one, C.right_one, ContinuousLinearMap.mul_apply', sub_eq_add_neg, add_comm, add_left_comm]

/-- The gauge chart obtained by restricting the affine chart of the
Banach algebra to its open unit group. -/
def unitGaugeParameter (ξ : A) : Aˣ := by
  classical
  exact if h : IsUnit (1 - ξ) then h.unit else 1

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
@[simp] theorem unitGaugeParameter_zero : unitGaugeParameter (0 : A) = 1 := by
  unfold unitGaugeParameter
  have h : IsUnit (1 - (0 : A)) := by simp
  rw [dif_pos h]
  exact Units.ext (by rw [h.unit_spec, sub_zero, Units.val_one])

omit [NormedAlgebra ℂ A] in
theorem unitGaugeParameter_eventually_val :
    ∀ᶠ ξ in 𝓝 (0 : A), (unitGaugeParameter ξ : A) = 1 - ξ := by
  classical
  have h : ∀ᶠ ξ : A in 𝓝 0, IsUnit (1 - ξ) := by
    have hcont : ContinuousAt (fun ξ : A => 1 - ξ) 0 :=
      continuousAt_const.sub continuousAt_id
    exact hcont.eventually (Units.isOpen.mem_nhds (by simp : IsUnit (1 - (0 : A))))
  filter_upwards [h] with ξ hξ
  rw [unitGaugeParameter, dif_pos hξ, hξ.unit_spec]

/-- A gauge chart in a represented subgroup is smooth through its
algebra-valued chart. -/
theorem fixedGaugeTransform_contDiffAt_parameter
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℂ L] {n : WithTop ℕ∞}
    (group : L → Aˣ) (start : group 0 = 1)
    (chartSmooth : ContDiffAt ℂ n (fun u => (group u : A)) 0) (x : H × K) :
    ContDiffAt ℂ n (fun p : L × (H × K) => fixedGaugeTransform B C dbarZero φ (group p.1) p.2)
      (0,x) := by
  let chart : L → A := fun u => 1 - (group u : A)
  let args : L × (H × K) → A × (H × K) := fun p => (chart p.1,p.2)
  have hchart : ContDiffAt ℂ n chart 0 := contDiffAt_const.sub chartSmooth
  have hargs : ContDiffAt ℂ n args (0,x) :=
    (hchart.comp (f := Prod.fst) (0,x) contDiffAt_fst).prodMk contDiffAt_snd
  have center : args (0,x) = (0,x) := by simp [args, chart, start]
  have h := (center.symm ▸ fixedGaugeLocalAction_contDiffAt B C dbarZero φ x :
    ContDiffAt ℂ n (fixedGaugeLocalAction B C dbarZero φ) (args (0,x))).comp (0,x) hargs
  have eq : fixedGaugeLocalAction B C dbarZero φ ∘ args =
      fun p : L × (H × K) => fixedGaugeTransform B C dbarZero φ (group p.1) p.2 := by
    funext p
    exact fixedGaugeLocalAction_eq_transform B C dbarZero φ _ (by simp [chart]) _
  exact eq ▸ h

/-- The derivative formula applies in charts of represented gauge
groups as well. Their chart derivative in the algebra, in the
coordinate g = 1 - ξ, supplies the infinitesimal representation. -/
theorem fixedGaugeTransform_hasFDerivAt_parameter
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℂ L]
    (group : L → Aˣ) (start : group 0 = 1) (infinitesimal : L →L[ℂ] A)
    (chartDerivative : HasFDerivAt (fun u => (group u : A)) (-infinitesimal) 0)
    (atOne : dbarZero 1 = 0) :
    HasFDerivAt (fun p : L × (H × K) => fixedGaugeTransform B C dbarZero φ (group p.1) p.2)
      (((fixedGaugeLinearization C dbarZero φ).comp infinitesimal).coprod
        (ContinuousLinearMap.id ℂ (H × K))) 0 := by
  let chart : L → A := fun u => 1 - (group u : A)
  let args : L × (H × K) → A × (H × K) := fun p => (chart p.1,p.2)
  have hchart : HasFDerivAt chart infinitesimal 0 := by
    simpa only [neg_neg] using chartDerivative.const_sub (1 : A)
  have hargs : HasFDerivAt args (infinitesimal.prodMap (ContinuousLinearMap.id ℂ (H × K))) 0 :=
    (hchart.comp (f := Prod.fst) (0 : L × (H × K)) hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hZero : args 0 = 0 := by simp [args, chart, start]
  have hact := fixedGaugeLocalAction_hasFDerivAt B C dbarZero φ atOne
  have hAct : HasFDerivAt (fixedGaugeLocalAction B C dbarZero φ) _ (args 0) :=
    hZero.symm ▸ hact
  have hcomp := hAct.comp (0 : L × (H × K)) hargs
  have eq : fixedGaugeLocalAction B C dbarZero φ ∘ args =
      fun p : L × (H × K) => fixedGaugeTransform B C dbarZero φ (group p.1) p.2 := by
    funext p
    exact fixedGaugeLocalAction_eq_transform B C dbarZero φ _ (by simp [chart]) _
  rw [eq] at hcomp
  refine hcomp.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro p
  rfl

end Derivative

end NonlinearHodge.PaperGeometry.HitchinSlice
