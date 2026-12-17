import ComplexFiberBundle.Geometry.Hitchin.TraceCoordinates.HitchinTraceReconstruction

/-! # A rank-one idempotent under deformation of matrix multiplication -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

private theorem exists_parametric_graph
    {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
    (f : E × N → N) (atZero : f (0,0) = 0)
    (smooth : ContDiffAt ℂ ω f (0,0))
    (e : N ≃L[ℂ] N) (vertical : HasFDerivAt (fun v : N => f (0,v)) e.toContinuousLinearMap 0) :
    ∃ q : E → N, q 0 = 0 ∧ ContDiffAt ℂ ω q 0 ∧
      ∀ᶠ a in 𝓝 (0 : E), f (a,q a) = 0 := by
  let B := fderiv ℂ f (0,0)
  have dF : HasFDerivAt f B (0,0) := (smooth.differentiableAt (by simp)).hasFDerivAt
  let inr := ContinuousLinearMap.inr ℂ E N
  have bV : B.comp inr = e.toContinuousLinearMap := by
    have d := dF.comp (0 : N) inr.hasFDerivAt
    exact d.unique vertical
  let shift := e.symm.toContinuousLinearMap.comp (B.comp (ContinuousLinearMap.inl ℂ E N))
  let f₁ := ContinuousLinearMap.fst ℂ E N
  let f₂ := ContinuousLinearMap.snd ℂ E N
  let T := f₁.prod (f₂ - shift.comp f₁)
  have atT : T (0,0) = (0,0) := T.map_zero
  have db : B.comp T = e.toContinuousLinearMap.comp f₂ := by
    apply ContinuousLinearMap.ext
    rintro ⟨x,y⟩
    change B (x,y - shift x) = e y
    rw [show (x,y - shift x) = (x,0) + inr (y-shift x) by simp [inr], map_add]
    have key (z : N) : B (inr z) = e z := DFunLike.congr_fun bV z
    rw [key,map_sub]
    have cancel : e (shift x) = B (x,0) := e.apply_symm_apply _
    rw [cancel]
    abel
  have sm : ContDiffAt ℂ ω (f ∘ T) (0,0) := (atT.symm ▸ smooth).comp _ T.contDiff.contDiffAt
  have df : HasFDerivAt (f ∘ T) (e.toContinuousLinearMap.comp f₂) (0,0) := by
    have h : HasFDerivAt f B (T (0,0)) := by rw [atT]; exact dF
    rw [← db]
    exact h.comp _ T.hasFDerivAt
  have zero : (f ∘ T) (0,0) = 0 := by
    change f (T (0,0)) = 0
    rw [atT,atZero]
  obtain ⟨q,hq,qs,_,solved,_⟩ := HitchinSlice.exists_implicit_graph (by simp) (f ∘ T) e zero sm df
  refine ⟨fun a => q a - shift a,?_,qs.sub shift.contDiff.contDiffAt, solved⟩
  change q 0 - shift 0 = 0
  rw [hq,map_zero,sub_zero]

section Matrix

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

local notation "Mat" => Matrix ι ι ℂ
local notation "Bilin" => Mat →L[ℂ] (Mat →L[ℂ] Mat)

private def blockDiag (p : ι) : Mat →L[ℂ] Mat :=
  (show Mat →ₗ[ℂ] Mat from
    { toFun := fun a => Matrix.of fun i j => if (i = p ↔ j = p) then a i j else 0
      map_add' := by intro a b; ext i j; by_cases h : i = p ↔ j = p <;> simp [h]
      map_smul' := by intro c a; ext i j; by_cases h : i = p ↔ j = p <;> simp [h] }).toContinuousLinearMap

omit [Nonempty ι] in
private theorem blockDiag_apply (p : ι) (a : Mat) (i j : ι) :
    blockDiag p a i j = (if (i = p ↔ j = p) then a i j else 0) := rfl

omit [Nonempty ι] in
private theorem blockDiag_idempotent (p : ι) (a : Mat) :
    blockDiag p (blockDiag p a) = blockDiag p a := by
  ext i j
  by_cases h : i = p ↔ j = p <;> simp [blockDiag_apply,h]

/-- Exchange the arguments of a continuous matrix multiplication. -/
def matrixBilinearFlip : Bilin →L[ℂ] Bilin := by
  let f : Bilin →ₗ[ℂ] Bilin :=
    { toFun := ContinuousLinearMap.flip
      map_add' := by intro a b; ext x y; rfl
      map_smul' := by intro c a; ext x y; rfl }
  exact f.mkContinuous 1 fun m => by simpa only [one_mul] using! le_of_eq (ContinuousLinearMap.opNorm_flip m)

omit [Nonempty ι] in
set_option maxHeartbeats 1400000 in
/-- A rank-one matrix unit admits an analytic idempotent deformation
under nearby associative multiplications on the matrix vector space. -/
theorem exists_matrix_idempotent_deformation (p : ι) :
    let base : Bilin := ContinuousLinearMap.mul ℂ Mat
    let unit : Mat := Matrix.single p p 1
    ∃ e : Bilin → Mat, e 0 = unit ∧ ContDiffAt ℂ ω e 0 ∧
      ∀ᶠ d in 𝓝 (0 : Bilin), (∀ x y z, (base + d) ((base + d) x y) z =
        (base + d) x ((base + d) y z)) → (base + d) (e d) (e d) = e d := by
  let base : Bilin := ContinuousLinearMap.mul ℂ Mat
  let e : Mat := Matrix.single p p 1
  let P := blockDiag p
  let one := ContinuousLinearMap.id ℂ Mat
  let B := base e + base.flip e - one
  let D := P.comp B + (one - P)
  let C := P + base e - base.flip e
  have left (a : Mat) (i j : ι) : (e * a) i j = if i = p then a i j else 0 := by
    by_cases hi : i = p
    · subst i
      simp [e,Matrix.mul_apply,Matrix.single]
    · simp [e,Matrix.mul_apply,Matrix.single,hi,Ne.symm hi]
  have right (a : Mat) (i j : ι) : (a * e) i j = if j = p then a i j else 0 := by
    by_cases hj : j = p
    · subst j
      simp [e,Matrix.mul_apply,Matrix.single]
    · simp [e,Matrix.mul_apply,Matrix.single,hj,Ne.symm hj]
  have eSq : e * e = e := by
    ext i j
    rw [left]
    by_cases hi : i = p
    · simp [hi]
    · simp [e,Matrix.single,hi,Ne.symm hi]
  have dEntry (a : Mat) (i j : ι) : D a i j = if i ≠ p ∧ j ≠ p then -a i j else a i j := by
    change (P (e * a + a * e - a) + (a - P a)) i j = _
    by_cases hi : i = p <;> by_cases hj : j = p <;>
      simp [Matrix.add_apply,Matrix.sub_apply,P,blockDiag_apply,left,right,hi,hj]
  have cEntry (a : Mat) (i j : ι) : C a i j = if i ≠ p ∧ j = p then -a i j else a i j := by
    change ((P a + e * a) - a * e) i j = _
    by_cases hi : i = p <;> by_cases hj : j = p <;>
      simp [Matrix.add_apply,Matrix.sub_apply,P,blockDiag_apply,left,right,hi,hj]
  have invol (a : Mat) : D (D a) = a := by
    ext i j
    by_cases h : i ≠ p ∧ j ≠ p <;> simp [dEntry,h]
  have cSq : C * C = 1 := by
    apply ContinuousLinearMap.ext
    intro a
    change C (C a) = a
    ext i j
    by_cases h : i ≠ p ∧ j = p <;> simp [cEntry,h]
  let E := (LinearEquiv.ofInvolutive D.toLinearMap invol).toContinuousLinearEquiv
  let f : Bilin × Mat → Mat := fun q => P ((base + q.1) (e+q.2) (e+q.2) - (e+q.2)) + (one - P) q.2
  have smooth : ContDiff ℂ ω f := by
    have mult : ContDiff ℂ ω (fun q : Bilin × Mat => base + q.1) := contDiff_const.add contDiff_fst
    have z : ContDiff ℂ ω (fun q : Bilin × Mat => e + q.2) := contDiff_const.add contDiff_snd
    have inside := ((mult.clm_apply z).clm_apply z).sub z
    exact (P.contDiff.comp inside).add ((one-P).contDiff.comp contDiff_snd)
  have fZero : f (0,0) = 0 := by
    change P ((base + 0) (e+0) (e+0) - (e+0)) + (one - P) 0 = 0
    simp [eSq,base]
  have vertical : HasFDerivAt (fun a : Mat => f (0,a)) E.toContinuousLinearMap 0 := by
    have dShift : HasFDerivAt (fun a : Mat => e+a) one 0 :=
      ((hasFDerivAt_const e (0 : Mat)).add (hasFDerivAt_id (𝕜 := ℂ) (0 : Mat))).congr_fderiv (zero_add _)
    have inside : HasFDerivAt (fun a : Mat => (e+a)*(e+a)-(e+a)) B 0 := by
      apply ((dShift.mul' dShift).sub dShift).congr_fderiv
      ext a
      simp [B,base,one]
    have d := (P.hasFDerivAt.comp 0 inside).add (one-P).hasFDerivAt
    simpa only [f,add_zero] using! d
  obtain ⟨q,q0,qSmooth,solved⟩ := exists_parametric_graph f fZero smooth.contDiffAt E vertical
  let x : Bilin → Mat := fun z => e + q z
  have xAt : x 0 = e := by simp [x,q0]
  have xSmooth : ContDiffAt ℂ ω x 0 := contDiffAt_const.add qSmooth
  let K (d : Bilin) : Mat →L[ℂ] Mat := P + (base+d) (x d) - matrixBilinearFlip (base+d) (x d)
  have KAt : K 0 = C := by
    change P + (base+0) (x 0) - matrixBilinearFlip (base+0) (x 0) = C
    rw [add_zero,xAt]
    rfl
  have kCont : ContinuousAt K 0 := by
    have coeff : ContinuousAt (fun d : Bilin => base + d) 0 :=
      continuousAt_const.add continuousAt_id
    have flipped : ContinuousAt (fun d : Bilin => matrixBilinearFlip (base + d)) 0 :=
      matrixBilinearFlip.continuous.continuousAt.comp coeff
    have leftEval : ContinuousAt (fun d => (base + d) (x d)) 0 :=
      coeff.clm_apply xSmooth.continuousAt
    have rightEval : ContinuousAt (fun d => matrixBilinearFlip (base + d) (x d)) 0 :=
      flipped.clm_apply xSmooth.continuousAt
    exact ((continuousAt_const (y := P)).add leftEval).sub rightEval
  have unitC : IsUnit C := ⟨⟨C,C,cSq,cSq⟩,rfl⟩
  have units : ∀ᶠ d in 𝓝 (0 : Bilin), IsUnit (K d) :=
    kCont.eventually (Units.isOpen.eventually_mem (x := K 0) (by
      change IsUnit (K 0)
      rw [KAt]
      exact unitC))
  refine ⟨x,xAt,xSmooth,?_⟩
  filter_upwards [solved,units] with d hd hu assoc
  let m := base+d
  let r := m (x d) (x d) - x d
  have equation : P r + (q d - P (q d)) = 0 := hd
  have diagZero : P r = 0 := by
    have h := congrArg P equation
    simpa only [map_add,map_sub,map_zero,blockDiag_idempotent,P,sub_self,add_zero] using h
  have commute : m (x d) r - m r (x d) = 0 := by
    change m (x d) (m (x d) (x d) - x d) - (m.flip (x d)) (m (x d) (x d) - x d) = 0
    rw [map_sub,map_sub]
    simp only [ContinuousLinearMap.flip_apply]
    rw [assoc,sub_self]
  have kr : K d r = 0 := by
    change P r + m (x d) r - m r (x d) = 0
    rw [diagZero,zero_add,commute]
  obtain ⟨w,hw⟩ := hu
  have aux := congrArg (fun v : Mat => (↑w⁻¹ : Mat →L[ℂ] Mat) v) kr
  change (↑w⁻¹ : Mat →L[ℂ] Mat) (K d r) = (↑w⁻¹ : Mat →L[ℂ] Mat) 0 at aux
  rw [← hw,map_zero] at aux
  change ((↑w⁻¹ : Mat →L[ℂ] Mat) * ↑w) r = 0 at aux
  rw [← Units.val_mul,inv_mul_cancel,Units.val_one] at aux
  exact sub_eq_zero.mp aux

end Matrix

end NonlinearHodge.PaperGeometry.RelativeHolonomy
