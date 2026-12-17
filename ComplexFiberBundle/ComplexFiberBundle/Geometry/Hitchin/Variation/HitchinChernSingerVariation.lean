import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinHiggsTypeVariation

/-! # The Chern–Singer connection in a varying complex structure chart -/

noncomputable section

open Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.HitchinSlice

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

/-- The compact connection coefficient in the reference horizontal
splitting. The adjoint acts on the form's value. -/
def chernSingerOffset (adjoint : F →L[ℝ] F) :
    (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
  (1 / (2 * Complex.I)) •
    (ContinuousLinearMap.id ℝ (E →L[ℝ] F) + ContinuousLinearMap.compL ℝ E F F adjoint)

@[simp] theorem chernSingerOffset_apply (adjoint : F →L[ℝ] F) (α : E →L[ℝ] F) :
    chernSingerOffset adjoint α = (1 / (2 * Complex.I)) • (α + adjoint.comp α) :=
  rfl

private theorem formAdjoint_smul (adjoint : F →L[ℝ] F)
    (anti : ∀ (c : ℂ) (x : F), adjoint (c • x) = star c • adjoint x)
    (c : ℂ) (α : E →L[ℝ] F) :
    adjoint.comp (c • α) = star c • adjoint.comp α := by
  apply ContinuousLinearMap.ext
  intro w
  exact anti c (α w)

/-- The defining condition of the Chern–Singer connection determines
its affine coefficient in the block decomposition of J. -/
theorem chernSingerOffset_eq_of_compatible (adjoint : F →L[ℝ] F)
    (anti : ∀ (c : ℂ) (x : F), adjoint (c • x) = star c • adjoint x)
    {j : E →L[ℝ] E} {α η : E →L[ℝ] F}
    (compact : adjoint.comp η = -η)
    (compatible : α + η.comp j = Complex.I • η) :
    chernSingerOffset adjoint α = η := by
  have a : α = Complex.I • η - η.comp j := eq_sub_of_add_eq compatible
  have aStar : adjoint.comp α = Complex.I • η + η.comp j := by
    rw [a, ContinuousLinearMap.comp_sub, formAdjoint_smul adjoint anti, Complex.star_def,
      Complex.conj_I, compact, neg_smul, smul_neg, neg_neg]
    change Complex.I • η - (adjoint.comp η).comp j = _
    rw [compact, ContinuousLinearMap.neg_comp, sub_neg_eq_add]
  rw [chernSingerOffset_apply, aStar, a, sub_add_add_cancel]
  have nonzero : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  rw [← two_smul ℂ (Complex.I • η), smul_smul, smul_smul, mul_assoc, div_mul_cancel₀ _ nonzero, one_smul]

/-- Conversely the affine Chern–Singer coefficient satisfies both
real-form and connection compatibility equations. -/
theorem chernSingerOffset_compatible (adjoint : F →L[ℝ] F)
    (anti : ∀ (c : ℂ) (x : F), adjoint (c • x) = star c • adjoint x)
    (involution : ∀ x, adjoint (adjoint x) = x)
    {j : E →L[ℝ] E} {α : E →L[ℝ] F}
    (offDiagonal : α.comp j = -(Complex.I • α)) :
    adjoint.comp (chernSingerOffset adjoint α) = -chernSingerOffset adjoint α ∧
      α + (chernSingerOffset adjoint α).comp j = Complex.I • chernSingerOffset adjoint α := by
  let c : ℂ := 1 / (2 * Complex.I)
  have nonzero : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hc : star c = -c := by
    simp only [c, map_div₀, map_one, map_mul, map_ofNat, Complex.star_def, Complex.conj_I, mul_neg,
      div_neg]
  have invol : adjoint.comp (adjoint.comp α) = α := by
    apply ContinuousLinearMap.ext
    intro w
    exact involution (α w)
  have typed : (adjoint.comp α).comp j = Complex.I • adjoint.comp α := by
    rw [ContinuousLinearMap.comp_assoc, offDiagonal, ContinuousLinearMap.comp_neg,
      formAdjoint_smul adjoint anti, Complex.star_def, Complex.conj_I, neg_smul, neg_neg]
  constructor
  · exact calc
      _ = star c • (adjoint.comp α + adjoint.comp (adjoint.comp α)) := by
        rw [chernSingerOffset_apply, formAdjoint_smul adjoint anti, ContinuousLinearMap.comp_add]
      _ = _ := by rw [hc, invol, neg_smul, add_comm]; rfl
  · rw [chernSingerOffset_apply, ContinuousLinearMap.smul_comp, ContinuousLinearMap.add_comp,
      offDiagonal, typed, smul_add, smul_neg, smul_smul, smul_smul]
    have hscale : (2 * Complex.I) * c = 1 := mul_one_div_cancel nonzero
    have diff : 2 • ((c * Complex.I) • α) = α := by
      rw [two_smul, ← add_smul, ← two_mul, show 2 * (c * Complex.I) = (2 * Complex.I) * c by ring,
        hscale, one_smul]
    have hα : α + -((c * Complex.I) • α) = (c * Complex.I) • α := by
      calc
        _ = 2 • ((c * Complex.I) • α) + -((c * Complex.I) • α) :=
          congrArg (fun u => u + -((c * Complex.I) • α)) diff.symm
        _ = _ := by rw [two_smul, add_neg_cancel_right]
    rw [← add_assoc, hα]
    change (c * Complex.I) • α + (c * Complex.I) • adjoint.comp α =
      Complex.I • c • (α + adjoint.comp α)
    simp only [smul_add, smul_smul, mul_comm Complex.I c]

/-- Differentiating in a fixed reference splitting gives the
Chern–Singer first variation in CTW Lemma 3.7. -/
theorem chernSingerOffset_hasDerivAt (adjoint : F →L[ℝ] F)
    (anti : ∀ (c : ℂ) (x : F), adjoint (c • x) = star c • adjoint x)
    {jt : ℝ → E →L[ℝ] E} {αt ηt : ℝ → E →L[ℝ] F} {β : E →L[ℝ] F} {x : ℝ}
    (derivative : HasDerivAt αt β x)
    (compatible : ∀ᶠ t in 𝓝 x,
      adjoint.comp (ηt t) = -(ηt t) ∧ αt t + (ηt t).comp (jt t) = Complex.I • ηt t) :
    HasDerivAt ηt ((1 / (2 * Complex.I)) • (β + adjoint.comp β)) x := by
  have germ : ηt =ᶠ[𝓝 x] chernSingerOffset adjoint ∘ αt :=
    compatible.mono fun _ h => (chernSingerOffset_eq_of_compatible adjoint anti h.1 h.2).symm
  exact ((chernSingerOffset adjoint).hasFDerivAt.comp_hasDerivAt x derivative).congr_of_eventuallyEq germ

/-- The upper-right block in the almost-complex chart, CTW Lemma 3.16. -/
def beltramiVerticalChart (J m : E →L[ℝ] E) (β : E →L[ℝ] F) : E →L[ℝ] F :=
  β.comp (Ring.inverse (1 + beltramiShift J m))

theorem beltramiVerticalChart_anti {J m : E →L[ℝ] E} {β : E →L[ℝ] F}
    (hβ : β.comp J = -(Complex.I • β)) (unit : IsUnit (1 + beltramiShift J m)) :
    (beltramiVerticalChart J m β).comp (beltramiComplexStructure J m) =
      -(Complex.I • beltramiVerticalChart J m β) := by
  let g := 1 + beltramiShift J m
  change (β.comp (Ring.inverse g)).comp (g * J * Ring.inverse g) = -(Complex.I • β.comp (Ring.inverse g))
  rw [ContinuousLinearMap.comp_assoc]
  have h : Ring.inverse g * (g * J * Ring.inverse g) = J * Ring.inverse g := by
    calc
      _ = (Ring.inverse g * g) * J * Ring.inverse g := by noncomm_ring
      _ = _ := by rw [Ring.inverse_mul_cancel _ unit, one_mul]
  change β.comp (Ring.inverse g * (g * J * Ring.inverse g)) = _
  rw [h]
  change β.comp (J.comp (Ring.inverse g)) = _
  rw [← ContinuousLinearMap.comp_assoc, hβ, ContinuousLinearMap.neg_comp, ContinuousLinearMap.smul_comp]

section Complete

variable [CompleteSpace E]

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
/-- In the full chart the derivative of the upper-right block is the
projection to its affine parameter. -/
theorem beltramiVerticalChart_hasFDerivAt (J : E →L[ℝ] E) :
    HasFDerivAt (fun p : (E →L[ℝ] E) × (E →L[ℝ] F) => beltramiVerticalChart J p.1 p.2)
      (ContinuousLinearMap.snd ℝ (E →L[ℝ] E) (E →L[ℝ] F)) 0 := by
  let s := (beltramiShiftMap J).comp (ContinuousLinearMap.fst ℝ (E →L[ℝ] E) (E →L[ℝ] F))
  let β := ContinuousLinearMap.snd ℝ (E →L[ℝ] E) (E →L[ℝ] F)
  let g : (E →L[ℝ] E) × (E →L[ℝ] F) → (E →L[ℝ] E) := fun p => 1 + s p
  have hg : HasFDerivAt g s 0 := (s.hasFDerivAt (x := 0)).const_add 1
  have hInv : HasFDerivAt Ring.inverse
      (-(ContinuousLinearMap.id ℝ (E →L[ℝ] E))) (1 : E →L[ℝ] E) :=
    hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (E →L[ℝ] E)ˣ)
  have hInv' : HasFDerivAt Ring.inverse (-(ContinuousLinearMap.id ℝ (E →L[ℝ] E))) (g 0) := by
    simpa [g] using hInv
  have di := hInv'.comp (0 : (E →L[ℝ] E) × (E →L[ℝ] F)) hg
  refine ((β.hasFDerivAt (x := 0)).clm_comp di).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro p
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    ContinuousLinearMap.flip_apply, map_zero, add_zero, Ring.inverse_one, g]
  change (0 : E →L[ℝ] F).comp (-(s p)) + (β p).comp (1 : E →L[ℝ] E) = β p
  rw [ContinuousLinearMap.zero_comp, zero_add]
  rfl

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem beltramiVerticalChart_hasDerivAt (J m : E →L[ℝ] E) (β : E →L[ℝ] F) :
    HasDerivAt (fun t : ℝ => beltramiVerticalChart J (t • m) (t • β)) β 0 := by
  have line : HasDerivAt (fun t : ℝ => t • (m,β)) (m,β) 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const (m,β)
  exact (beltramiVerticalChart_hasFDerivAt (F := F) J).comp_hasDerivAt_of_eq
    (0 : ℝ) line (zero_smul ℝ (m,β)).symm

/-- The derivative from the explicit chart agrees with the uniqueness
calculation from the compatibility equation. -/
theorem chernSingerOffset_chart_hasDerivAt (adjoint : F →L[ℝ] F)
    (J m : E →L[ℝ] E) (β : E →L[ℝ] F) :
    HasDerivAt (fun t : ℝ =>
      chernSingerOffset adjoint (beltramiVerticalChart J (t • m) (t • β)))
      ((1 / (2 * Complex.I)) • (β + adjoint.comp β)) 0 :=
  (chernSingerOffset adjoint).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (beltramiVerticalChart_hasDerivAt J m β)

/-- The chart offset is the unique coefficient compatible with the
moving complex structure and the fixed compact reduction for all
sufficiently small parameters. -/
theorem eventually_chernSingerOffset_chart_compatible (adjoint : F →L[ℝ] F)
    (anti : ∀ (c : ℂ) (x : F), adjoint (c • x) = star c • adjoint x)
    (involution : ∀ x, adjoint (adjoint x) = x)
    {J m : E →L[ℝ] E} {β : E →L[ℝ] F} (hβ : β.comp J = -(Complex.I • β)) :
    ∀ᶠ t : ℝ in 𝓝 0,
      let α := beltramiVerticalChart J (t • m) (t • β)
      let η := chernSingerOffset adjoint α
      adjoint.comp η = -η ∧
        α + η.comp (beltramiComplexStructure J (t • m)) = Complex.I • η := by
  let g : ℝ → E →L[ℝ] E := fun t => 1 + t • beltramiShift J m
  have ct : ContinuousAt g 0 := continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have units : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (g t) :=
    ct.eventually (Units.isOpen.mem_nhds (by simp [g] : IsUnit (g 0)))
  filter_upwards [units] with t ht
  rw [show g t = 1 + beltramiShift J (t • m) by rw [beltramiShift_smul]] at ht
  have h : (t • β).comp J = -(Complex.I • (t • β)) := by
    rw [ContinuousLinearMap.smul_comp, hβ, smul_neg, smul_comm t Complex.I]
  exact chernSingerOffset_compatible adjoint anti involution (beltramiVerticalChart_anti h ht)

end Complete

end NonlinearHodge.PaperGeometry.HitchinSlice
