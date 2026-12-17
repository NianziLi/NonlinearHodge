import ComplexFiberBundle.Geometry.PeriodMaps.PeriodSymplectic

/-! # Pullback of the rank-one reconstruction by a period map -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
local notation "L" => W →L[ℝ] W

private theorem gradient_differentiable (X : L) (Y : W ≃L[ℝ] W) (s t : W) :
    DifferentiableAt ℝ (fun u : L × L => gradientBlock u.1 u.2 s t)
      (X,Y.toContinuousLinearMap) := by
  let z := (X,Y.toContinuousLinearMap)
  have hx : DifferentiableAt ℝ (Prod.fst : L × L → L) z := differentiableAt_fst
  have hy : DifferentiableAt ℝ (Prod.snd : L × L → L) z := differentiableAt_snd
  have hi : DifferentiableAt ℝ (fun u : L × L => Ring.inverse u.2) z := by
    have h : DifferentiableAt ℝ (Ring.inverse : L → L) (Prod.snd z) :=
      (hasFDerivAt_ringInverse (𝕜 := ℝ) Y.toUnit).differentiableAt
    exact h.comp z hy
  have h := hi.clm_apply ((hx.clm_apply (differentiableAt_const s)).const_add t)
  exact ((hy.clm_apply (differentiableAt_const s)).add (hx.clm_apply h)).prodMk h

private theorem gradient_line (X A B : L) (Y : W ≃L[ℝ] W) (s t : W) :
    let G := fun u : L × L => gradientBlock u.1 u.2 s t
    deriv (fun r : ℝ => gradientBlock (X + r • A) (Y.toContinuousLinearMap + r • B) s t) 0 =
      fderiv ℝ G (X,Y.toContinuousLinearMap) (A,B) := by
  have line (P Q : L) : HasDerivAt (fun r : ℝ => P + r • Q) Q 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Q).const_add P
  have h := gradient_differentiable X Y s t
  have atZero : (X,Y.toContinuousLinearMap) =
      ((X + (0 : ℝ) • A),Y.toContinuousLinearMap + (0 : ℝ) • B) := by simp
  rw [atZero] at h
  simpa using! (h.hasFDerivAt.comp_hasDerivAt 0 ((line X A).prodMk (line Y.toContinuousLinearMap B))).deriv

private def metricLinear (X : L) (Y : W ≃L[ℝ] W) : W × W →L[ℝ] W × W :=
  let P := ContinuousLinearMap.fst ℝ W W
  let Q := ContinuousLinearMap.snd ℝ W W
  let H := Y.symm.toContinuousLinearMap.comp (Q + X.comp P)
  (Y.toContinuousLinearMap.comp P + X.comp H).prod H

omit [CompleteSpace W] in
private theorem metric_injective (X : L) (Y : W ≃L[ℝ] W) : Function.Injective (metricLinear X Y) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change (Y a + X (Y.symm (b + X a)), Y.symm (b + X a)) =
    (Y c + X (Y.symm (d + X c)), Y.symm (d + X c)) at h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  rw [h₂] at h₁
  have e := Y.injective (add_right_cancel h₁)
  subst c
  exact Prod.ext rfl (add_right_cancel (Y.symm.injective h₂))

omit [CompleteSpace W] in
private theorem twist_add_rotate (Y : W ≃L[ℝ] W) (h k : Coordinates W) :
    inversePeriodTwist Y (h + structureB k) =
      inversePeriodTwist Y h + structureA Y.toLinearEquiv (inversePeriodTwist Y k) := by
  rcases h with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rcases k with ⟨⟨e,f⟩,⟨g,j⟩⟩
  ext <;> simp [inversePeriodTwist, structureB, structureA, smul_sub, smul_add] <;> abel

omit [CompleteSpace W] in
private theorem ofPeriod_rotate (X : L) (Y : W ≃L[ℝ] W) (h k : Coordinates W) :
    ofPeriod Y.toLinearEquiv X.toLinearMap (h + structureB k) =
      ofPeriod Y.toLinearEquiv X.toLinearMap h +
      structureA Y.toLinearEquiv (ofPeriod Y.toLinearEquiv X.toLinearMap k) := by
  let P := periodLinearEquiv Y.toLinearEquiv X.toLinearMap
  change P.symm (h + structureB k) = P.symm h + structureA Y.toLinearEquiv (P.symm k)
  rw [map_add]
  congr 1
  apply P.injective
  change P (P.symm (structureB k)) =
    period Y.toLinearEquiv X.toLinearMap (structureA Y.toLinearEquiv (P.symm k))
  rw [P.apply_symm_apply, period_complex]
  exact congrArg structureB (P.apply_symm_apply k).symm

/-- Both real components of the holomorphic period direction A+iB contribute
to the Higgs field. -/
def pulledHiggs (A B : L) (p : W × W) : Coordinates W :=
  realHiggs A p + structureB (realHiggs B p)

omit [CompleteSpace W] in
private theorem complex_reconstruction (X A B : L) (Y : W ≃L[ℝ] W) (p : W × W) :
    -ofPeriod Y.toLinearEquiv X.toLinearMap
      (symplecticPeriodCorrection X A Y p + structureB (symplecticPeriodCorrection X B Y p)) =
    (2 * Real.sqrt 2) • inversePeriodTwist Y (pulledHiggs A B p) := by
  have negA (v : Coordinates W) :
      structureA Y.toLinearEquiv (-v) = -structureA Y.toLinearEquiv v := by
    rcases v with ⟨⟨a,b⟩,⟨c,d⟩⟩
    simp [structureA]
  have smulA (r : ℝ) (v : Coordinates W) :
      structureA Y.toLinearEquiv (r • v) = r • structureA Y.toLinearEquiv v := by
    rcases v with ⟨⟨a,b⟩,⟨c,d⟩⟩
    simp [structureA, smul_neg]
  rw [ofPeriod_rotate, neg_add, ← negA, periodTwist_reconstruction, periodTwist_reconstruction,
    smulA, pulledHiggs, twist_add_rotate, smul_add]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- For a holomorphic period map in real and imaginary matrix coordinates,
the horizontal equations are actual derivatives on the base of its
pulled-back vertical gradient. Evaluating the differential on u and i·u
recovers the full twisted connection identity for that base direction. -/
theorem reconstruction_along_periodMap (π : E → L × L) (b u : E)
    (dπ : E →L[ℝ] L × L) (hπ : HasFDerivAt π dπ b)
    (hCR : dπ (Complex.I • u) = (-(dπ u).2,(dπ u).1))
    (Y : W ≃L[ℝ] W) (hY : (π b).2 = Y.toContinuousLinearMap)
    (s t : W) (γ : Coordinates W)
    (hRe : fiberMetricBlock (π b).1 Y (γ.1.1,γ.2.1) =
      -fderiv ℝ (fun a => gradientBlock (π a).1 (π a).2 s t) b (Complex.I • u))
    (hIm : fiberMetricBlock (π b).1 Y (γ.1.2,γ.2.2) =
      -fderiv ℝ (fun a => gradientBlock (π a).1 (π a).2 s t) b u) :
    -ofPeriod Y.toLinearEquiv (π b).1.toLinearMap γ = (2 * Real.sqrt 2) •
      inversePeriodTwist Y (pulledHiggs (dπ u).1 (dπ u).2 (-s, -Y.symm (t + (π b).1 s))) := by
  let X := (π b).1
  let A := (dπ u).1
  let B := (dπ u).2
  let p := (-s, -Y.symm (t + X s))
  let Γ := fun V => symplecticPeriodCorrection X V Y p
  let G := fun xy : L × L => gradientBlock xy.1 xy.2 s t
  let D := fderiv ℝ G (X,Y.toContinuousLinearMap)
  let M := metricLinear X Y
  have hb : π b = (X,Y.toContinuousLinearMap) := Prod.ext rfl hY
  have hG := (gradient_differentiable X Y s t).hasFDerivAt
  change HasFDerivAt G D (X,Y.toContinuousLinearMap) at hG
  rw [← hb] at hG
  have chain := (hG.comp b hπ).fderiv
  change M (γ.1.1,γ.2.1) = -fderiv ℝ (G ∘ π) b (Complex.I • u) at hRe
  change M (γ.1.2,γ.2.2) = -fderiv ℝ (G ∘ π) b u at hIm
  rw [chain, ContinuousLinearMap.comp_apply, hCR] at hRe
  rw [chain, ContinuousLinearMap.comp_apply] at hIm
  have coeff (V : L) : M ((Γ V).1.1,(Γ V).2.1) = -D (0,V) ∧
      M ((Γ V).1.2,(Γ V).2.2) = -D (V,0) := by
    have h := (symplecticPeriodCorrection_unique X V Y s t (Γ V)).2 rfl
    simpa only [SolvesSymplecticLift, gradient_line] using! h
  have a := coeff A
  have b' := coeff B
  have re : (γ.1.1,γ.2.1) = ((Γ A).1.1,(Γ A).2.1) - ((Γ B).1.2,(Γ B).2.2) := by
    apply metric_injective X Y
    change M _ = M (_ - _)
    rw [map_sub, a.1, b'.2, hRe]
    rw [show (-(dπ u).2,(dπ u).1) = ((0,A) : L × L) - (B,0) by simp [A,B]]
    rw [map_sub]
    abel
  have im : (γ.1.2,γ.2.2) = ((Γ A).1.2,(Γ A).2.2) + ((Γ B).1.1,(Γ B).2.1) := by
    apply metric_injective X Y
    change M _ = M (_ + _)
    rw [map_add, a.2, b'.1, hIm]
    rw [show dπ u = ((A,0) : L × L) + (0,B) by simp [A,B]]
    rw [map_add]
    abel
  have eq : γ = Γ A + structureB (Γ B) := by
    apply Prod.ext
    · apply Prod.ext
      · simpa [structureB, sub_eq_add_neg] using congrArg Prod.fst re
      · simpa [structureB] using congrArg Prod.fst im
    · apply Prod.ext
      · simpa [structureB, sub_eq_add_neg] using congrArg Prod.snd re
      · simpa [structureB] using congrArg Prod.snd im
  rw [eq]
  exact complex_reconstruction X A B Y p

end NonlinearHodge.PaperGeometry.PeriodCoordinates
