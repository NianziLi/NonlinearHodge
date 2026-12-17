import ComplexFiberBundle.Geometry.PeriodMaps.PeriodPotential
import Mathlib.Tactic.Module

/-! # The period Hessian and symplectic horizontal lift -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "L" => W →L[ℝ] W

/-- Half of the vertical gradient in the imaginary period coordinates (ξ_y,η_y).
On a period fiber h = -p_y and s = ξ_y = -p_x. -/
def gradientBlock (X Y : L) (s t : W) : W × W :=
  let h := Ring.inverse Y (t + X s)
  (Y s + X h, h)

theorem gradientBlock_unit (X : L) (Y : W ≃L[ℝ] W) (s t : W) :
    gradientBlock X ((ContinuousLinearEquiv.unitsEquiv ℝ W).symm Y : (W →L[ℝ] W)ˣ) s t =
      (Y s + X (Y.symm (t + X s)), Y.symm (t + X s)) := by
  simp [gradientBlock, ContinuousLinearEquiv.unitsEquiv]
  exact ⟨rfl, rfl⟩

/-- Half the vertical Hessian of φ, also the fiber metric multiplied by two. -/
def fiberMetricBlock (X : L) (Y : W ≃L[ℝ] W) (v : W × W) : W × W :=
  (Y v.1 + X (Y.symm (v.2 + X v.1)), Y.symm (v.2 + X v.1))

/-- Vertical differentiation of the squared Hodge norm in the logarithmic
period variables produces the gradient block occurring in the mixed derivatives. -/
theorem fderiv_flatPotential [FiniteDimensional ℝ W] (pair : W →L[ℝ] W →L[ℝ] ℝ)
    (X : L) (Y : W ≃L[ℝ] W) (symm : ∀ a b, pair a b = pair b a)
    (Yadj : ∀ a b, pair (Y a) b = pair a (Y b))
    (Xadj : ∀ a b, pair (X a) b = pair a (X b)) (z v : Coordinates W) :
    fderiv ℝ (fun u => fiberPotential pair Y (ofPeriod Y.toLinearEquiv X.toLinearMap u)) z v =
      2 * (pair (fiberMetricBlock X Y (z.1.2, z.2.2)).1 v.1.2 +
           pair (fiberMetricBlock X Y (z.1.2, z.2.2)).2 v.2.2) := by
  let P := (periodLinearEquiv Y.toLinearEquiv X.toLinearMap).symm.toLinearMap.toContinuousLinearMap
  let px := (ContinuousLinearMap.fst ℝ W W).comp ((ContinuousLinearMap.snd ℝ (W × W) (W × W)).comp P)
  let py := (ContinuousLinearMap.snd ℝ W W).comp ((ContinuousLinearMap.snd ℝ (W × W) (W × W)).comp P)
  let A := pair.comp (Y.toContinuousLinearMap.comp px)
  let B := pair.comp (Y.toContinuousLinearMap.comp py)
  have hx := (A.hasFDerivAt (x := z)).clm_apply (px.hasFDerivAt (x := z))
  have hy := (B.hasFDerivAt (x := z)).clm_apply (py.hasFDerivAt (x := z))
  change fderiv ℝ ((fun u => A u (px u)) + (fun u => B u (py u))) z v = _
  rw [(hx.add hy).fderiv]
  change (pair (Y (-z.1.2)) (-v.1.2) + pair (Y (-v.1.2)) (-z.1.2)) +
      (pair (Y (Y.symm (-X z.1.2 - z.2.2))) (Y.symm (-X v.1.2 - v.2.2)) +
       pair (Y (Y.symm (-X v.1.2 - v.2.2))) (Y.symm (-X z.1.2 - z.2.2))) = _
  simp only [neg_sub, Y.apply_symm_apply, map_neg, ContinuousLinearMap.neg_apply, neg_neg]
  simp only [← neg_add', add_comm (X _), map_neg, ContinuousLinearMap.neg_apply, neg_neg]
  have invAdj (a b : W) : pair a (Y.symm b) = pair (Y.symm a) b := by
    simpa using Yadj (Y.symm a) (Y.symm b)
  rw [Yadj v.1.2 z.1.2, symm v.1.2, invAdj (z.2.2 + X z.1.2), symm (v.2.2 + X v.1.2)]
  simp only [fiberMetricBlock, map_add, ContinuousLinearMap.add_apply, Xadj]
  ring

/-- The (0,1)-derivative of a real function, evaluated on a real coordinate
direction in the holomorphic period chart. -/
def antiPeriodDerivative (f : Coordinates W → ℝ) (z : Coordinates W) (e : W × W) : ℂ :=
  ((fderiv ℝ f z ((e.1,0),(e.2,0)) : ℝ) +
    Complex.I * (fderiv ℝ f z ((0,e.1),(0,e.2)) : ℝ)) / 2

/-- The antiholomorphic fiber derivative of the actual potential is i times
its normalized imaginary gradient. This identifies the quantity subsequently
differentiated in the base with a Dolbeault coefficient of φ. -/
theorem antiPeriodDerivative_flatPotential [FiniteDimensional ℝ W] (pair : W →L[ℝ] W →L[ℝ] ℝ)
    (X : L) (Y : W ≃L[ℝ] W) (symm : ∀ a b, pair a b = pair b a)
    (Yadj : ∀ a b, pair (Y a) b = pair a (Y b))
    (Xadj : ∀ a b, pair (X a) b = pair a (X b)) (z : Coordinates W) (e : W × W) :
    antiPeriodDerivative (fun u => fiberPotential pair Y (ofPeriod Y.toLinearEquiv X.toLinearMap u)) z e =
      Complex.I * ((pair (fiberMetricBlock X Y (z.1.2,z.2.2)).1 e.1 +
        pair (fiberMetricBlock X Y (z.1.2,z.2.2)).2 e.2 : ℝ) : ℂ) := by
  unfold antiPeriodDerivative
  rw [fderiv_flatPotential pair X Y symm Yadj Xadj,
      fderiv_flatPotential pair X Y symm Yadj Xadj]
  simp
  ring

/-- The two real components of ∂(i G), where G is real. -/
theorem mixed_wirtinger_components (rx iy : ℝ) :
    holVariation (Complex.I * rx) (Complex.I * iy) = (iy + Complex.I * rx) / 2 := by
  simp [holVariation, ← mul_assoc, add_comm]

section Mixed

variable [CompleteSpace W]

/-- The derivative of the vertical gradient with respect to the period
matrix. Its holomorphic combination is the mixed block of ∂∂̄φ. -/
theorem gradientBlock_directional (X A B : L) (Y : W ≃L[ℝ] W) (s t : W) :
    let h := Y.symm (t + X s)
    let dh := Y.symm (A s - B h)
    deriv (fun r : ℝ => gradientBlock (X + r • A) (Y.toContinuousLinearMap + r • B) s t) 0 =
      (B s + (A h + X dh), dh) := by
  dsimp only
  let Xt (r : ℝ) := X + r • A
  let Yt (r : ℝ) := Y.toContinuousLinearMap + r • B
  have line (P Q : L) : HasDerivAt (fun r : ℝ => P + r • Q) Q 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Q).const_add P
  have hx : HasDerivAt Xt A 0 := line _ _
  have hy : HasDerivAt Yt B 0 := line _ _
  let y := Y.toUnit
  have hy0 : Yt 0 = (y : L) := by simp [Yt, y]; rfl
  have hv := hasFDerivAt_ringInverse (𝕜 := ℝ) y
  rw [← hy0] at hv
  have hi := hv.comp_hasDerivAt 0 hy
  have dh := hi.clm_apply ((hx.clm_apply (hasDerivAt_const 0 s)).const_add t)
  have dg := (hy.clm_apply (hasDerivAt_const 0 s)).add (hx.clm_apply dh)
  change deriv (fun r : ℝ => ((Yt r) s + (Xt r) (Ring.inverse (Yt r) (t + Xt r s)),
    Ring.inverse (Yt r) (t + Xt r s))) 0 = _
  convert (dg.prodMk dh).deriv using 1
  · rfl
  simp [hy0, Xt, y, ContinuousLinearMap.mulLeftRight_apply, sub_eq_add_neg, add_comm,
    ContinuousLinearEquiv.toUnit]

/-- A correction in logarithmic period coordinates is symplectically
horizontal in direction V when it solves both real components of the
Kähler metric equation g Γ = -g_mixed. In these coordinates the imaginary
vertical gradient is twice gradientBlock, so the common factor 1/2
cancels from the two sides. -/
def SolvesSymplecticLift (X V : L) (Y : W ≃L[ℝ] W) (s t : W)
    (γ : Coordinates W) : Prop :=
  fiberMetricBlock X Y (γ.1.1, γ.2.1) =
    -deriv (fun r : ℝ => gradientBlock (X + r • (0 : L)) (Y.toContinuousLinearMap + r • V) s t) 0 ∧
  fiberMetricBlock X Y (γ.1.2, γ.2.2) =
    -deriv (fun r : ℝ => gradientBlock (X + r • V) (Y.toContinuousLinearMap + r • (0 : L)) s t) 0

end Mixed

/-- Differentiating the imaginary period gradient vertically gives the
fiber matrix appearing in the horizontal equation. -/
theorem fderiv_metricBlock (X : L) (Y : W ≃L[ℝ] W)
    (z v : W × W) : fderiv ℝ (fiberMetricBlock X Y) z v = fiberMetricBlock X Y v := by
  let P := ContinuousLinearMap.fst ℝ W W
  let Q := ContinuousLinearMap.snd ℝ W W
  let H := Y.symm.toContinuousLinearMap.comp (Q + X.comp P)
  let G := (Y.toContinuousLinearMap.comp P + X.comp H).prod H
  change fderiv ℝ G z v = G v
  rw [G.fderiv]

/-- The candidate is a complex vertical vector in period coordinates,
stored as ((Re Γξ, Im Γξ),(Re Γη, Im Γη)). -/
def symplecticPeriodCorrection (X V : L) (Y : W ≃L[ℝ] W) (p : W × W) : Coordinates W :=
  let a := Y.symm (V p.1)
  let b := Y.symm (V p.2)
  ((a, b), (-X a - V p.2, -X b + V p.1))

/-- The two real linear systems defining the symplectic lift have a
unique solution, computed by differentiating the Hodge potential. -/
theorem symplecticPeriodCorrection_unique [CompleteSpace W] (X V : L) (Y : W ≃L[ℝ] W) (s t : W) :
    let p := (-s, -Y.symm (t + X s))
    ∀ γ, SolvesSymplecticLift X V Y s t γ ↔ γ = symplecticPeriodCorrection X V Y p := by
  dsimp only
  let C := symplecticPeriodCorrection X V Y (-s, -Y.symm (t + X s))
  have solution : SolvesSymplecticLift X V Y s t C := by
    unfold SolvesSymplecticLift
    rw [gradientBlock_directional, gradientBlock_directional]
    let h := Y.symm (t + X s)
    have block (a b : W) : fiberMetricBlock X Y (a, -X a + b) =
        (Y a + X (Y.symm b), Y.symm b) := by
      unfold fiberMetricBlock
      dsimp only
      rw [show -(X a) + b + X a = b by abel]
    have block' (a b : W) : fiberMetricBlock X Y (-a, X a + b) =
        (-Y a + X (Y.symm b), Y.symm b) := by simpa using block (-a) b
    simp only [C, symplecticPeriodCorrection, map_neg, sub_eq_add_neg, neg_neg,
      zero_apply, zero_add, block',
      Prod.neg_mk, ContinuousLinearEquiv.apply_symm_apply, neg_add_rev, Prod.mk.injEq]
    (repeat' constructor) <;> abel
  have injective : Function.Injective (fiberMetricBlock X Y) := by
    intro a b h
    have e := congrArg Prod.snd h
    have f := congrArg Prod.fst h
    change Y.symm (a.2 + X a.1) = Y.symm (b.2 + X b.1) at e
    change Y a.1 + X (Y.symm (a.2 + X a.1)) = Y b.1 + X (Y.symm (b.2 + X b.1)) at f
    rw [e] at f
    have h₁ := Y.injective (add_right_cancel f)
    apply Prod.ext h₁
    apply add_right_cancel (b := X b.1)
    simpa only [h₁] using Y.symm.injective e
  intro γ
  constructor
  · intro h
    have r := injective (h.1.trans solution.1.symm)
    have i := injective (h.2.trans solution.2.symm)
    change γ = C
    rcases Prod.mk.inj r with ⟨r₁, r₂⟩
    rcases Prod.mk.inj i with ⟨i₁, i₂⟩
    exact Prod.ext (Prod.ext r₁ i₁) (Prod.ext r₂ i₂)
  · rintro rfl
    exact solution

/-- Expressing the correction in the original cotangent coordinates
gives the vertical component of the symplectic lift minus the flat lift. -/
theorem ofPeriod_symplecticCorrection (X V : L) (Y : W ≃L[ℝ] W) (p : W × W) :
    ofPeriod Y.toLinearEquiv X.toLinearMap (symplecticPeriodCorrection X V Y p) =
      ((-V p.2, V p.1), (-Y.symm (V p.2), -Y.symm (V p.1))) := by
  simp [symplecticPeriodCorrection, ofPeriod, sub_eq_add_neg, add_comm, add_left_comm,
    add_assoc]

/-- The real form of -(i/2) V p in the q directions. -/
def realHiggs (V : L) (p : W × W) : Coordinates W :=
  (((2 : ℝ)⁻¹ • V p.2, -(2 : ℝ)⁻¹ • V p.1), (0, 0))

/-- The real endomorphism β⁻¹ = (id - J_A J_B)/√2. -/
def inversePeriodTwist (Y : W ≃L[ℝ] W) (v : Coordinates W) : Coordinates W :=
  (Real.sqrt 2)⁻¹ • (v - structureA Y.toLinearEquiv (structureB v))

/-- The difference of the almost connections is 2√2 β⁻¹ θ after
transport of the symplectic lift from the period chart. -/
theorem periodTwist_reconstruction (X V : L) (Y : W ≃L[ℝ] W) (p : W × W) :
    -ofPeriod Y.toLinearEquiv X.toLinearMap (symplecticPeriodCorrection X V Y p) =
      (2 * Real.sqrt 2) • inversePeriodTwist Y (realHiggs V p) := by
  rw [ofPeriod_symplecticCorrection]
  simp only [inversePeriodTwist, smul_smul, mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 (by norm_num : 0 < (2 : ℝ))), mul_one]
  simp [realHiggs, structureA, structureB, Prod.smul_mk, ← smul_neg,
    smul_smul]

/-- The real cotangent expression used in the reconstruction is precisely
the complex coefficient -(i/2)Vp of the original Higgs field. -/
theorem component_realHiggs (V : L) (p : W × W) (l : W →ₗ[ℝ] ℝ) :
    component l (realHiggs V p).1 = -(Complex.I / 2) * component l (V p.1,V p.2) := by
  apply Complex.ext <;> simp [component, realHiggs, Complex.div_ofNat_im, Complex.div_ofNat_re,
    smul_eq_mul]

/-- The conjugate Higgs field agrees with the (0,1) correction of the
Gauss–Manin connection in the B chart. The right-hand side is the
complex conjugate of the previously computed ∂/∂p̄ coefficient. -/
theorem conjugateHiggs_eq_gaussManin (V : L) (Y : W ≃L[ℝ] W) (p : W × W)
    (l : W →ₗ[ℝ] ℝ) :
    component l (structureB (structureA Y.toLinearEquiv (realHiggs V p))).2 =
      star (-(Complex.I / 2 * component l (Y.symm (V p.1), Y.symm (V p.2)))) := by
  apply Complex.ext <;> simp [component, realHiggs, structureA, structureB,
    Complex.div_ofNat_im, Complex.div_ofNat_re, smul_eq_mul] <;> ring_nf

/-- Reconstruction for every solution of the differentiated horizontal equations. -/
theorem reconstruction_of_symplecticLift [CompleteSpace W] (X V : L) (Y : W ≃L[ℝ] W)
    (s t : W) (γ : Coordinates W) (h : SolvesSymplecticLift X V Y s t γ) :
    -ofPeriod Y.toLinearEquiv X.toLinearMap γ =
      (2 * Real.sqrt 2) • inversePeriodTwist Y (realHiggs V (-s, -Y.symm (t + X s))) := by
  rw [(symplecticPeriodCorrection_unique X V Y s t γ).1 h]
  exact periodTwist_reconstruction X V Y _

end NonlinearHodge.PaperGeometry.PeriodCoordinates
