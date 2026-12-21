import NonlinearBKNMorphism.Geometry.HiggsBundles.PrincipalFormCalculus
import NonlinearBKNMorphism.Geometry.HiggsBundles.VerticalBracketCurvatureSign
import Mathlib.Tactic.NormNum

/-!
Li–Sheng, Definition 5.3. The project's groupBracket is dAd at the
identity. Differentiation of the conjugation identity identifies it with
the bracket of left invariant fields and fixes the factor one half in
the graded self-bracket of the principal Higgs field.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.NonlinearHarmonicMetrics.AdjointCovariantVariationType

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.HiggsBundles.PrincipalForms

variable {L : Type} [NormedAddCommGroup L] [NormedSpace ℂ L]

private def second (M : L × L → L) (a x : L) : L →L[ℂ] L :=
  fderiv ℂ (fun y => M (x,y)) a

private def firstSlot (M : L × L → L) (a x : L) : L →L[ℂ] L :=
  fderiv ℂ (fun y => M (y,x)) a

private theorem bracket_calculus {M : L × L → L} {a : L}
    (h : ContDiffAt ℂ ∞ M (a,a)) (l : (fun y => M (y,a)) =ᶠ[𝓝 a] id)
    (r : (fun y => M (a,y)) =ᶠ[𝓝 a] id)
    {A : L → L →L[ℂ] L} (ha : DifferentiableAt ℂ A a)
    (eq : (fun x => (firstSlot M a x).comp (A x)) =ᶠ[𝓝 a] second M a)
    (u v : L) :
    fderiv ℂ A a u v = VectorField.lieBracket ℂ (fun x => second M a x u)
      (fun x => second M a x v) a := by
  let I := ContinuousLinearMap.inl ℂ L L
  let J := ContinuousLinearMap.inr ℂ L L
  let K := fderiv ℂ M
  let D := fderiv ℂ K (a,a)
  have ins (x : L) : HasFDerivAt (fun y => (y,x)) I a :=
    (hasFDerivAt_id a).prodMk (hasFDerivAt_const (𝕜 := ℂ) x a)
  have ins' (x : L) : HasFDerivAt (fun y => (x,y)) J a :=
    (hasFDerivAt_const (𝕜 := ℂ) x a).prodMk (hasFDerivAt_id a)
  have hk : HasFDerivAt K D (a,a) :=
    ((h.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have near := (h.of_le (m := 1) (by simp)).eventually (by simp)
  have he₁ : firstSlot M a =ᶠ[𝓝 a] fun x => (K (a,x)).comp I := by
    filter_upwards [(ins' a).continuousAt.eventually near] with x hx
    exact ((hx.differentiableAt one_ne_zero).hasFDerivAt.comp a (ins x)).fderiv
  have he₂ : second M a =ᶠ[𝓝 a] fun x => (K (x,a)).comp J := by
    filter_upwards [(ins a).continuousAt.eventually near] with x hx
    exact ((hx.differentiableAt one_ne_zero).hasFDerivAt.comp a (ins' x)).fderiv
  let C (B : L →L[ℂ] L × L) := (ContinuousLinearMap.compL ℂ L (L × L) L).flip B
  have h₁ : HasFDerivAt (firstSlot M a) ((C I).comp (D.comp J)) a :=
    ((C I).hasFDerivAt.comp a (hk.comp a (ins' a))).congr_of_eventuallyEq he₁
  have h₂ : HasFDerivAt (second M a) ((C J).comp (D.comp I)) a :=
    ((C J).hasFDerivAt.comp a (hk.comp (f := fun y => (y,a)) a (ins a))).congr_of_eventuallyEq he₂
  have i₁ : firstSlot M a a = ContinuousLinearMap.id ℂ L :=
    l.fderiv_eq.trans (hasFDerivAt_id a).fderiv
  have i₂ : second M a a = ContinuousLinearMap.id ℂ L :=
    r.fderiv_eq.trans (hasFDerivAt_id a).fderiv
  have ai : A a = ContinuousLinearMap.id ℂ L := by
    have t : (firstSlot M a a).comp (A a) = second M a a := eq.self_of_nhds
    rw [i₁,i₂] at t
    exact t
  have q := ((h₁.clm_comp ha.hasFDerivAt).congr_of_eventuallyEq eq.symm).unique h₂
  rw [i₁,ai] at q
  have s : fderiv ℂ A a u v + D (J u) (I v) = D (I u) (J v) :=
    congrArg (fun B : L →L[ℂ] L →L[ℂ] L => B u v) q
  have aux (w z : L) :
      fderiv ℂ (fun x => second M a x w) a z = D (I z) (J w) :=
    congrArg (fun B : L →L[ℂ] L => B z)
      ((ContinuousLinearMap.apply ℂ L w).hasFDerivAt.comp a h₂).fderiv
  dsimp only [VectorField.lieBracket]
  rw [i₂, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, aux, aux]
  exact eq_sub_of_add_eq (by
    rw [← show D (J u) (I v) = D (I v) (J u) from
      h.isSymmSndFDerivAt (by simp) _ _]
    exact s)

variable {H : Type} [Group H] [TopologicalSpace H] [ChartedSpace L H]

/-- The left invariant field with initial value u, in the identity chart. -/
def leftField (H : Type) [Group H] [TopologicalSpace H] [ChartedSpace L H]
    (u x : L) : L :=
  let e := chartAt L (1 : H)
  fderiv ℂ (fun y => e (e.symm x * e.symm y)) (e 1) u

variable [LieGroup 𝓘(ℂ,L) ∞ H]

private lemma inner_smooth (g : H) :
    ContMDiffAt 𝓘(ℂ,L) 𝓘(ℂ,L) ∞ (fun h : H => g * h * g⁻¹) 1 := by
  have hc (k : H) : ContMDiffAt 𝓘(ℂ,L) 𝓘(ℂ,L) ∞ (fun _ : H => k) 1 :=
    contMDiffAt_const
  have hi : ContMDiffAt 𝓘(ℂ,L) 𝓘(ℂ,L) ∞ (id : H → H) 1 := contMDiffAt_id
  exact ((hc g).mul hi).mul (hc g⁻¹)

private lemma inner_chart (g : H) :
    HasFDerivAt (fun y => chartAt L (1 : H)
      (g * (chartAt L (1 : H)).symm y * g⁻¹)) (adjointAt (L := L) g)
      (chartAt L (1 : H) 1) := by
  have h := chart_derivative (inner_smooth (L := L) g)
  change HasFDerivAt (fun y => chartAt L (g * 1 * g⁻¹)
    (g * (chartAt L (1 : H)).symm y * g⁻¹)) (adjointAt (L := L) g)
      (chartAt L (1 : H) 1) at h
  rw [mul_one, mul_inv_cancel] at h
  exact h

private lemma adjoint_smooth {r : L → H} {b : L}
    (hr : ContMDiffAt 𝓘(ℂ,L) 𝓘(ℂ,L) ∞ r b) :
    DifferentiableAt ℂ (fun z => adjointAt (L := L) (r z)) b := by
  let e := chartAt L (1 : H)
  let a := e 1
  let m : L × L → L := fun z => e (r z.1 * e.symm z.2 * (r z.1)⁻¹)
  have he : e.symm a = 1 := e.left_inv (mem_chart_source L (1 : H))
  have hb := back_smooth ℂ (p := (1 : H)) (e.map_source (mem_chart_source L (1 : H)))
  have h₁ : ContMDiffAt 𝓘(ℂ,L × L) 𝓘(ℂ,L) ∞
      (fun z : L × L => z.1) (b,a) := model_smooth contDiff_fst.contDiffAt
  have h₂ : ContMDiffAt 𝓘(ℂ,L × L) 𝓘(ℂ,L) ∞
      (fun z : L × L => z.2) (b,a) := model_smooth contDiff_snd.contDiffAt
  have hq : r b * e.symm a * (r b)⁻¹ ∈ e.source := by
    rw [he, mul_one, mul_inv_cancel]
    exact mem_chart_source L _
  have ht := manifold_after h₁ hr
  have hy := manifold_after h₂ hb
  have hm : ContDiffAt ℂ ∞ m (b,a) :=
    chart_smooth (manifold_after ((ht.mul hy).mul ht.inv)
      (forward_smooth ℂ (E := L) (p := (1 : H)) hq))
  have d := smooth_second (m := m) (a := b) (b := a) hm
  have eq : (fun x => fderiv ℂ (fun y => m (x,y)) a) =
      fun x => adjointAt (L := L) (r x) :=
    funext fun x => (inner_chart (L := L) (r x)).fderiv
  rw [eq] at d
  exact d.differentiableAt (by simp)

/-- The derivative of the actual adjoint representation is the bracket
of left invariant fields in the chart at the identity. -/
theorem bracket_as_left (u v : L) :
    groupBracket (H := H) u v = VectorField.lieBracket ℂ (leftField H u) (leftField H v)
      (chartAt L (1 : H) 1) := by
  let e := chartAt L (1 : H)
  let a := e 1
  let M : L × L → L := fun z => e (e.symm z.1 * e.symm z.2)
  let A : L → L →L[ℂ] L := fun x => adjointAt (L := L) (e.symm x)
  have he : e.symm a = 1 := e.left_inv (mem_chart_source L (1 : H))
  have ht : a ∈ e.target := e.map_source (mem_chart_source L (1 : H))
  have hb := back_smooth ℂ (p := (1 : H)) ht
  have h₁ : ContMDiffAt 𝓘(ℂ,L × L) 𝓘(ℂ,L) ∞
      (fun z : L × L => z.1) (a,a) := model_smooth contDiff_fst.contDiffAt
  have h₂ : ContMDiffAt 𝓘(ℂ,L × L) 𝓘(ℂ,L) ∞
      (fun z : L × L => z.2) (a,a) := model_smooth contDiff_snd.contDiffAt
  have hq : e.symm a * e.symm a ∈ e.source := by
    rw [he, one_mul]
    exact mem_chart_source L _
  have hm : ContDiffAt ℂ ∞ M (a,a) :=
    chart_smooth (manifold_after ((manifold_after h₁ hb).mul (manifold_after h₂ hb))
      (forward_smooth ℂ (E := L) (p := (1 : H)) hq))
  have hl : (fun y => M (y,a)) =ᶠ[𝓝 a] id := by
    filter_upwards [e.open_target.mem_nhds ht] with y hy
    change e (e.symm y * e.symm a) = y
    rw [he, mul_one, e.right_inv hy]
  have hr : (fun y => M (a,y)) =ᶠ[𝓝 a] id := by
    filter_upwards [e.open_target.mem_nhds ht] with y hy
    change e (e.symm a * e.symm y) = y
    rw [he, one_mul, e.right_inv hy]
  have ha : DifferentiableAt ℂ A a := adjoint_smooth hb
  have near := (hm.of_le (m := 1) (by simp)).eventually (by simp)
  have hc : ContinuousAt (fun x : L => (a,x)) a :=
    ((hasFDerivAt_const (𝕜 := ℂ) a a).prodMk (hasFDerivAt_id a)).continuousAt
  have eq : (fun x => (firstSlot M a x).comp (A x)) =ᶠ[𝓝 a] second M a := by
    filter_upwards [hc.eventually near] with x hx
    let g := e.symm x
    let c : L → H := fun y => g * e.symm y * g⁻¹
    let C : L → L := fun y => e (c y)
    have hca : c a = 1 := by
      change g * e.symm a * g⁻¹ = 1
      rw [he, mul_one, mul_inv_cancel]
    have hC : HasFDerivAt C (A x) a := inner_chart g
    have cs (k : H) : ContMDiffAt 𝓘(ℂ,L) 𝓘(ℂ,L) ∞ (fun _ : L => k) a :=
      contMDiffAt_const
    have hc₀ : ContinuousAt c a := (((cs g).mul hb).mul (cs g⁻¹)).continuousAt
    have hs : c a ∈ e.source := by
      rw [hca]
      exact mem_chart_source L _
    have hn : ∀ᶠ y in 𝓝 a, c y ∈ e.source :=
      hc₀.eventually (e.open_source.mem_nhds hs)
    have hi : HasFDerivAt (fun y => (y,x)) (ContinuousLinearMap.inl ℂ L L) a :=
      (hasFDerivAt_id a).prodMk (hasFDerivAt_const (𝕜 := ℂ) x a)
    have hM : HasFDerivAt (fun y => M (y,x)) (firstSlot M a x) (C a) := by
      rw [show C a = a from congrArg e hca]
      exact ((hx.differentiableAt one_ne_zero).hasFDerivAt.comp
        (f := fun y => (y,x)) a hi).differentiableAt.hasFDerivAt
    have hEq : (fun y => M (x,y)) =ᶠ[𝓝 a] fun y => M (C y,x) := by
      filter_upwards [hn] with y hy
      change e (g * e.symm y) = e (e.symm (e (c y)) * g)
      rw [e.left_inv hy]
      simp only [c, mul_assoc, inv_mul_cancel, mul_one]
    exact ((hM.comp a hC).congr_of_eventuallyEq hEq).fderiv.symm
  exact bracket_calculus hm hl hr ha eq u v

lemma bracket_skew (u v : L) :
    groupBracket (H := H) u v = -groupBracket (H := H) v u := by
  rw [bracket_as_left, bracket_as_left]
  dsimp only [VectorField.lieBracket]
  rw [neg_sub]

private lemma adjoint_one : adjointAt (L := L) (1 : H) =
    ContinuousLinearMap.id ℂ L := by
  let e := chartAt L (1 : H)
  have ht := e.map_source (mem_chart_source L (1 : H))
  apply (inner_chart (L := L) (1 : H)).unique
  apply (hasFDerivAt_id (𝕜 := ℂ) (e 1)).congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds ht] with x hx
  change e (1 * e.symm x * (1 : H)⁻¹) = x
  rw [one_mul, inv_one, mul_one]
  exact e.right_inv hx

private lemma adjoint_inverse (g : H) :
    (adjointAt (L := L) g).comp (adjointAt (L := L) g⁻¹) =
      ContinuousLinearMap.id ℂ L := by
  let c : H → H → H := fun k y => k * y * k⁻¹
  let e := chartAt L (1 : H)
  have hc (k : H) : HasMFDerivAt 𝓘(ℂ,L) 𝓘(ℂ,L) (c k) 1
      (adjointAt (L := L) k) :=
    tangent_has ((inner_smooth (L := L) k).mdifferentiableAt (by simp))
  have h₁ : HasMFDerivAt 𝓘(ℂ,L) 𝓘(ℂ,L) (c g) (c g⁻¹ 1)
      (adjointAt (L := L) g) := by
    rw [show c g⁻¹ 1 = 1 by simp [c]]
    exact hc g
  have d := preferred (tangent_after (hc g⁻¹) h₁)
  have eq (y : H) : c g (c g⁻¹ y) = y := by simp [c, mul_assoc]
  apply d.unique
  apply (hasFDerivAt_id (𝕜 := ℂ) (e 1)).congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source L (1 : H)))]
    with x hx
  change chartAt L (c g (c g⁻¹ 1)) (c g (c g⁻¹ (e.symm x))) = x
  rw [eq, eq]
  exact e.right_inv hx

private lemma derivative_inverse :
    HasFDerivAt (fun z => adjointAt (L := L) (((chartAt L (1 : H)).symm z)⁻¹))
      (-groupBracket (H := H)) (chartAt L (1 : H) 1) := by
  let e := chartAt L (1 : H)
  let a := e 1
  let A : L → L →L[ℂ] L := fun z => adjointAt (L := L) (e.symm z)
  let R : L → L →L[ℂ] L := fun z => adjointAt (L := L) ((e.symm z)⁻¹)
  have ht : a ∈ e.target := e.map_source (mem_chart_source L (1 : H))
  have hb := back_smooth ℂ (p := (1 : H)) ht
  have ha : DifferentiableAt ℂ A a := adjoint_smooth hb
  have hr : DifferentiableAt ℂ R a := adjoint_smooth hb.inv
  have he : e.symm a = 1 := e.left_inv (mem_chart_source L (1 : H))
  have ai : A a = ContinuousLinearMap.id ℂ L := by
    unfold A
    rw [he, adjoint_one]
  have ri : R a = ContinuousLinearMap.id ℂ L := by
    unfold R
    rw [he, inv_one, adjoint_one]
  have eq : (fun _ : L => ContinuousLinearMap.id ℂ L) =ᶠ[𝓝 a]
      fun z => (A z).comp (R z) :=
    Eventually.of_forall fun z => (adjoint_inverse (L := L) (e.symm z)).symm
  have q := ((ha.hasFDerivAt.clm_comp hr.hasFDerivAt).congr_of_eventuallyEq eq).unique
    (hasFDerivAt_const (𝕜 := ℂ) (ContinuousLinearMap.id ℂ L) a)
  rw [ai, ri] at q
  have hd : fderiv ℂ R a = -groupBracket (H := H) := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have hv : fderiv ℂ R a u v + groupBracket (H := H) u v = 0 :=
      congrArg (fun D : L →L[ℂ] L →L[ℂ] L => D u v) q
    exact eq_neg_iff_add_eq_zero.mpr hv
  rw [← hd]
  exact hr.hasFDerivAt

variable [NormedSpace ℝ L] [IsScalarTower ℝ ℂ L]

abbrev inverseAd (g : H) : L →L[ℝ] L :=
  tangentD ℝ L L (fun y : H => g⁻¹ * y * g) 1

lemma inverseAd_derivative (v : L) :
    HasFDerivAt (fun z => inverseAd ((chartAt L (1 : H)).symm z) v)
      ((-((groupBracket (H := H)).flip v)).restrictScalars ℝ)
      (chartAt L (1 : H) 1) := by
  let e := chartAt L (1 : H)
  have h := (ContinuousLinearMap.apply ℂ L v).hasFDerivAt.comp (e 1)
    (derivative_inverse (L := L) (H := H))
  have hd : HasFDerivAt (fun z => adjointAt (L := L) ((e.symm z)⁻¹) v)
      ((-((groupBracket (H := H)).flip v)).restrictScalars ℝ) (e 1) :=
    h.restrictScalars ℝ
  apply hd.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro z
  let g := e.symm z
  have hr := real_derivative (inner_smooth (L := L) (g⁻¹))
  change HasMFDerivAt 𝓘(ℝ,L) 𝓘(ℝ,L) (fun y : H => g⁻¹ * y * (g⁻¹)⁻¹) 1
    ((adjointAt (L := L) g⁻¹).restrictScalars ℝ) at hr
  rw [inv_inv] at hr
  exact congrArg (fun D : L →L[ℝ] L => D v) hr.mfderiv

/-- Restrict both inputs of a continuous complex bilinear map to ℝ. -/
def realBilinear (b : L →L[ℂ] L →L[ℂ] L) : L →L[ℝ] L →L[ℝ] L :=
  let f : L →ₗ[ℝ] L →L[ℝ] L :=
    { toFun := fun x => (b x).restrictScalars ℝ
      map_add' := by
        intro x y
        apply ContinuousLinearMap.ext
        intro z
        exact (b.flip z).map_add x y
      map_smul' := by
        intro r x
        apply ContinuousLinearMap.ext
        intro z
        exact ((b.flip z).restrictScalars ℝ).map_smul r x }
  f.mkContinuous ‖b‖ (by
    intro x
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro y
    exact ((b x).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (b.le_opNorm x) (norm_nonneg y)))

variable {P T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The half in the graded self-bracket leaves one ordinary Lie bracket. -/
lemma half_self_wedge (θ : P → T →L[ℝ] L) (p : P) (u v : T) :
    (2 : ℝ)⁻¹ • bracketWedge (H := H) θ θ p u v =
      VectorField.lieBracket ℂ (leftField H (θ p u)) (leftField H (θ p v))
        (chartAt L (1 : H) 1) := by
  unfold bracketWedge
  rw [bracket_skew (H := H) (θ p v) (θ p u), sub_neg_eq_add,
    ← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  exact bracket_as_left (H := H) _ _

variable [TopologicalSpace P] [ChartedSpace T P] [IsManifold 𝓘(ℝ,T) ∞ P]

lemma wedge_tensor {a θ : P → T →L[ℝ] L} {p : P}
    (ha : Regular a p) (ht : Regular θ p) :
    TensorAt (bracketWedge (H := H) a θ) p := by
  let b := realBilinear (groupBracket (L := L) (H := H))
  let c := ((b.comp (a p)).flip.comp (θ p)).flip
  refine ⟨?_, c - c.flip, fun u v => rfl⟩
  intro u v
  let x := chartAt T p p
  have h₁ : ContDiffAt ℝ ∞ (fun z : T × T × T => z.1) (x,u,v) :=
    contDiff_fst.contDiffAt
  have h₂ : ContDiffAt ℝ ∞ (fun z : T × T × T => z.2) (x,u,v) :=
    contDiff_snd.contDiffAt
  have hu : ContDiffAt ℝ ∞ (fun z : T × T × T => z.2.1) (x,u,v) :=
    contDiff_fst.contDiffAt.comp _ h₂
  have hv : ContDiffAt ℝ ∞ (fun z : T × T × T => z.2.2) (x,u,v) :=
    contDiff_snd.contDiffAt.comp _ h₂
  have hs : ContDiffAt ℝ ∞ (coeff a p) x := ha
  have hk : ContDiffAt ℝ ∞ (coeff θ p) x := ht
  have hb : ContDiff ℝ ∞ b := b.contDiff
  have f := smooth_after h₁ hs
  have g := smooth_after h₁ hk
  exact ((smooth_after (f.clm_apply hu) hb.contDiffAt).clm_apply (g.clm_apply hv)).sub
    ((smooth_after (f.clm_apply hv) hb.contDiffAt).clm_apply (g.clm_apply hu))

end ComplexFiberBundle.Geometry.HiggsBundles.PrincipalForms

end