import NonlinearBKNMorphism.Analysis.ChernLu.NormalFrames

/-!
# Complex conjugation in unitary coordinates

Conjugating the source and target simultaneously preserves holomorphic
frame changes. For the real Gram operator we also conjugate its two
vector arguments, so that its real second derivatives compute the same
bisectional curvature.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.Anti

open Complex Filter NonlinearHodge.PaperGeometry
open scoped Topology ComplexConjugate

section Calculus
variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem dir_linear (C : V →L[ℝ] V) (A : F →L[ℝ] F) {f : V → F} {x : V}
    (hf : DifferentiableAt ℝ f (C x)) (u : V) :
    dir (A ∘ f ∘ C) u x = A (dir f (C u) (C x)) := by
  rw [dir, fderiv_comp _ A.differentiableAt (hf.comp x C.differentiableAt),
    fderiv_comp _ hf C.differentiableAt, A.fderiv, C.fderiv]
  rfl

private theorem second_linear (C : V →L[ℝ] V) (A : F →L[ℝ] F) {f : V → F} {x : V}
    (hf : ContDiffAt ℝ 2 f (C x)) (u : V) :
    second (A ∘ f ∘ C) x u = A (second f (C x) (C u)) := by
  have he : dir (A ∘ f ∘ C) u =ᶠ[𝓝 x] A ∘ dir f (C u) ∘ C := by
    filter_upwards [C.continuous.continuousAt.eventually (hf.eventually (by simp))] with y hy
    exact dir_linear C A (hy.differentiableAt (by norm_num)) u
  have hd : DifferentiableAt ℝ (dir f (C u)) (C x) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  rw [second, dir, he.fderiv_eq]
  exact dir_linear C A hd u

private theorem second_neg (f : V → F) (x u : V) :
    second f x (-u) = second f x u := by
  have he : dir f (-u) = -(dir f u) := funext fun z => map_neg (fderiv ℝ f z) u
  rw [second, he, dir, fderiv_neg, map_neg, _root_.neg_apply, neg_neg]
  rfl

end Calculus

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

local notation "W" => Model E
local notation "EndR" => W →L[ℝ] W
local notation "EndC" => W →L[ℂ] W

/-- Real-linear conjugation in the fixed unitary model. -/
def mirror : W ≃ₗ[ℝ] W where
  toFun v := WithLp.toLp 2 fun i => conj (v i)
  invFun v := WithLp.toLp 2 fun i => conj (v i)
  left_inv v := by ext i; exact conj_conj _
  right_inv v := by ext i; exact conj_conj _
  map_add' v w := by ext i; exact map_add (conj : ℂ →+* ℂ) _ _
  map_smul' z v := by
    ext i
    change conj (z • v i) = z • conj (v i)
    rw [real_smul, real_smul, map_mul, conj_ofReal]

theorem mirror_apply (v : W) (i : Index E) : mirror E v i = conj (v i) := rfl

theorem mirror_mirror (v : W) : mirror E (mirror E v) = v := (mirror E).left_inv v

theorem mirror_smul (z : ℂ) (v : W) : mirror E (z • v) = conj z • mirror E v := by
  ext i
  exact map_mul (conj : ℂ →+* ℂ) z (v i)

theorem mirror_inner (v w : W) :
    inner ℂ (mirror E v) (mirror E w) = conj (inner ℂ v w) := by
  simp [PiLp.inner_apply, mirror_apply]

theorem mirror_norm (v : W) : ‖mirror E v‖ = ‖v‖ := by
  simp [PiLp.norm_eq_of_L2, mirror_apply]

/-- Conjugation as a continuous real-linear map. -/
def mirrorL : W →L[ℝ] W := (mirror E).toLinearMap.toContinuousLinearMap

theorem mirrorL_apply (v : W) : mirrorL E v = mirror E v := rfl

private def realAction : EndR →L[ℝ] EndR :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A : EndR => (mirrorL E).comp (A.comp (mirrorL E))
      map_add' := by intro A B; ext v : 1; exact map_add (mirror E) _ _
      map_smul' := by intro z A; ext v : 1; exact map_smul (mirror E) z _ }

/-- The metric of the conjugate frame. -/
def mirrorG (G : W → EndR) : W → EndR := realAction E ∘ G ∘ mirrorL E

theorem mirrorG_apply (G : W → EndR) (z v : W) :
    mirrorG E G z v = mirror E (G (mirror E z) (mirror E v)) := rfl

theorem mirror_normal {G : W → EndR} {y : W} (h : NormalAt G y) :
    NormalAt (mirrorG E G) (mirror E y) := by
  have hy : mirrorL E (mirror E y) = y := mirror_mirror E y
  have hg : ContDiffAt ℝ 2 G (mirrorL E (mirror E y)) := hy.symm ▸ h.smooth
  refine ⟨(realAction E).contDiff.contDiffAt.comp _ (hg.comp _ (mirrorL E).contDiff.contDiffAt),
    ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    rw [mirrorG_apply, mirror_mirror, h.value, ContinuousLinearMap.id_apply, mirror_mirror]
    rfl
  · have hd := hg.differentiableAt (by norm_num)
    unfold mirrorG
    rw [fderiv_comp _ (realAction E).differentiableAt (hd.comp _ (mirrorL E).differentiableAt),
      fderiv_comp _ hd (mirrorL E).differentiableAt, hy, h.flat,
      ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

theorem mirror_fiberTerm (G : W → EndR) (y r v : W) (h : NormalAt G y) :
    fiberTerm (mirrorG E G) (mirror E y) (mirror E r) (mirror E v) = fiberTerm G y r v := by
  have hy : mirrorL E (mirror E y) = y := mirror_mirror E y
  have hg : ContDiffAt ℝ 2 G (mirrorL E (mirror E y)) := hy.symm ▸ h.smooth
  have hs (u : W) :
      second (mirrorG E G) (mirror E y) u (mirror E v) =
        mirror E (second G y (mirror E u) v) := by
    rw [mirrorG, second_linear (mirrorL E) (realAction E) hg, hy]
    change mirror E (second G y (mirror E u) (mirror E (mirror E v))) = _
    rw [mirror_mirror]
  rw [fiberTerm, hs, hs, mirror_inner, mirror_inner, conj_re, conj_re, mirror_mirror,
    mirror_smul, mirror_mirror, conj_I, neg_smul, second_neg]
  rfl

/-- Conjugation of a complex-linear endomorphism on both sides. -/
def mirrorEnd (A : EndC) : EndC :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => mirror E (A (mirror E v))
      map_add' := by intro v w; rw [map_add, map_add, map_add]
      map_smul' := by
        intro z v
        rw [mirror_smul, map_smul, mirror_smul, conj_conj]
        rfl }

theorem mirrorEnd_apply (A : EndC) (v : W) :
    mirrorEnd E A v = mirror E (A (mirror E v)) := rfl

private def complexAction : EndC →L[ℝ] EndC :=
  LinearMap.toContinuousLinearMap
    { toFun := mirrorEnd E
      map_add' := by intro A B; ext v : 1; exact map_add (mirror E) _ _
      map_smul' := by intro z A; ext v : 1; exact map_smul (mirror E) z _ }

private theorem complexAction_smul (z : ℂ) (A : EndC) :
    complexAction E (z • A) = conj z • complexAction E A := by
  apply ContinuousLinearMap.ext
  intro v
  exact mirror_smul E z (A (mirror E v))

/-- Conjugation of both the coordinates and the holomorphic gauge. -/
def mirrorQ (Q : W → EndC) : W → EndC := complexAction E ∘ Q ∘ mirrorL E

theorem mirrorQ_apply (Q : W → EndC) (z v : W) :
    mirrorQ E Q z v = mirror E (Q (mirror E z) (mirror E v)) := rfl

private theorem mirrorQ_diff {Q : W → EndC} {x : W} (h : DifferentiableAt ℂ Q (mirror E x)) :
    DifferentiableAt ℂ (mirrorQ E Q) x := by
  let A := fderiv ℂ Q (mirror E x)
  let D : W →L[ℂ] EndC := LinearMap.toContinuousLinearMap
    { toFun := fun v => complexAction E (A (mirror E v))
      map_add' := by intro v w; rw [map_add, map_add, map_add]
      map_smul' := by
        intro z v
        rw [mirror_smul, map_smul, complexAction_smul, conj_conj]
        rfl }
  have hd : HasFDerivAt (mirrorQ E Q) D x := by
    have hr := (complexAction E).hasFDerivAt.comp x
      ((h.hasFDerivAt.restrictScalars ℝ).comp x (mirrorL E).hasFDerivAt)
    exact hasFDerivAt_of_restrictScalars ℝ hr rfl
  exact hd.differentiableAt

theorem mirrorQ_hol {Q : W → EndC} {y : W} (h : ContDiffAt ℂ 2 Q y) :
    ContDiffAt ℂ 2 (mirrorQ E Q) (mirror E y) := by
  have ht : Tendsto (mirrorL E) (𝓝 (mirror E y)) (𝓝 y) := by
    simpa only [mirrorL_apply, mirror_mirror] using
      ((mirrorL E).continuous.tendsto (mirror E y))
  have hd : ∀ᶠ x in 𝓝 (mirror E y), DifferentiableAt ℂ (mirrorQ E Q) x := by
    filter_upwards [ht.eventually (h.eventually (by simp))] with x hx
    exact mirrorQ_diff E (hx.differentiableAt (by norm_num))
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp hd
  let : CompleteSpace (EndC) := FiniteDimensional.completeSpace ℂ _
  have ha := MultiComplexRegularity.differentiableOn_analyticOnNhd ho
    (show DifferentiableOn ℂ (mirrorQ E Q) U from
      fun x h' => (show DifferentiableAt ℂ _ _ from hU h').differentiableWithinAt)
  exact (ha _ hx).contDiffAt

end NonlinearBKNMorphism.ChernLu.Normal.Anti
