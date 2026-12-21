import NonlinearBKNMorphism.Geometry.Linearization.FlatSection
import NonlinearBKNMorphism.Geometry.Linearization.SecondDerivative

/-!
# Examples for the curvature sign and the first jet

On the real trivial bundle ℝ² × ℝ take the horizontal fields
∂₁ and ∂₂ + s₁ z ∂z. The zero section is horizontal, yet the induced
connection has curvature −1 on the constant vertical field 1.
On the complex line use the field (z − s)∂z and the diagonal section.
-/

noncomputable section
open Filter
open scoped Topology
open NzLean.DifferentialGeometry.Lemma232

namespace NonlinearBKNMorphism.Linearization.Examples
open RealChart

def realLift (p : (ℝ × ℝ) × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (p.1.1 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ

def first (_ : ℝ × ℝ) := ((1 : ℝ), (0 : ℝ))
def second (_ : ℝ × ℝ) := ((0 : ℝ), (1 : ℝ))

theorem real_curvature (p : (ℝ × ℝ) × ℝ) : curvature realLift first second p = p.2 := by
  have h₁ : lift realLift first = fun _ => 0 := by
    ext t
    simp [lift, realLift, first]
  have h₂ : lift realLift second = fun y => y.1.1 * y.2 := by
    ext t
    simp [lift, realLift, second]
  have hd := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt).mul
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt
  have de : fderiv ℝ (fun y : (ℝ × ℝ) × ℝ => y.1.1 * y.2) p ((1,0),0) = p.2 := by
    refine (DFunLike.congr_fun hd.fderiv ((1,0),0)).trans ?_
    simp
  rw [curvature, h₁, h₂]
  change fderiv ℝ (fun y : (ℝ × ℝ) × ℝ => y.1.1 * y.2) p ((1,0),0) - _ - _ = _
  rw [de]
  unfold first second
  simp [lift, realLift, VectorField.lieBracket]

/-- Remark `rmk:pullback_bott`. A flat section does not imply flatness
of the induced connection if the ambient connection is curved. -/
theorem curved_pullback (x : ℝ × ℝ) (A : (ℝ × ℝ) × ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ) :
    (∀ y, fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℝ)) y = realLift (y,0)) ∧
    curvature realLift first second (x,0) = 0 ∧
    pullbackCurvature realLift (fun _ => 0) A first second (fun _ => 1) x = -1 := by
  have h (y : ℝ × ℝ) : fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℝ)) y = realLift (y,0) := by
    simp [realLift]
  have d : ContDiffAt ℝ 2 realLift (x,0) := by
    unfold realLift
    fun_prop
  refine ⟨h, real_curvature _, ?_⟩
  have e := curvature_linearization (Eventually.of_forall h)
    contDiffAt_const d (show ContDiffAt ℝ 2 first x from contDiffAt_const)
    (show ContDiffAt ℝ 2 second x from contDiffAt_const)
    (show ContDiffAt ℝ 2 (fun _ : ℝ × ℝ => (1 : ℝ)) x from contDiffAt_const) A
  rw [e, linearize]
  simp [real_curvature]

def lineField (p : ℂ × ℂ) : ℂ →L[ℂ] ℂ :=
  (p.2 - p.1) • ContinuousLinearMap.id ℂ ℂ

private theorem fiberJet (s b z : ℂ) :
    fderiv ℂ (fun y => lineField (s,y) b) z = b • ContinuousLinearMap.id ℂ ℂ := by
  have e : (fun y => lineField (s,y) b) = fun y => b • (y-s) := by
    ext y
    simp [lineField, mul_comm]
  rw [e]
  have d := (((hasFDerivAt_id (𝕜 := ℂ) z).fun_sub (hasFDerivAt_const s z)).const_smul b)
  simpa only [sub_zero] using! d.fderiv

theorem line_higgs (s : ℂ) (A : ℂ × ℂ → ℂ →L[ℂ] ℂ →L[ℂ] ℂ) :
    let T := fun b : ℂ => linearHiggs A (fun p => lineField p b) id
    (∀ b, DifferentiableAt ℂ (T b) s) ∧
    (∀ b c, (T b s).comp (T c s) = (T c s).comp (T b s)) ∧
    T 1 s 1 = 1 := by
  have d : ContDiffAt ℂ 2 lineField (s,id s) := by
    unfold lineField
    fun_prop
  have hz : ∀ᶠ t in 𝓝 s, lineField (t,id t) = 0 := by
    apply Eventually.of_forall
    intro t
    apply ContinuousLinearMap.ext
    intro a
    simp [lineField]
  have hb (b c : ℂ) : ∀ᶠ z in 𝓝 (id s),
      fieldBracket (fun y => lineField (s,y) b) (fun y => lineField (s,y) c) z = 0 := by
    apply Eventually.of_forall
    intro z
    rw [fieldBracket, fiberJet, fiberJet]
    simp [lineField]
    ring
  have h := higgs_section lineField d differentiableAt_id hz hb A 0
  refine ⟨h.2.1, h.2.2.1, ?_⟩
  dsimp only
  rw [linearHiggs_at_zero (by simp [lineField]), verticalD, fiberJet]
  simp

/-- For Γ₁ = 0, Γ̄₁ = z − s and u(s) = s, the mixed component of F is
−1. The mixed exterior second derivative is +1 for any symmetric auxiliary
Christoffel tensor. -/
theorem line_second (s : ℂ) (A : ℂ × ℂ → ℂ →L[ℂ] ℂ →L[ℂ] ℂ)
    (hA : ∀ a b, A (s,s) a b = A (s,s) b a) :
    let Δ := fun p : ℂ × ℂ => lineField p 1
    chartCurvature true false (fun _ => 0) Δ (s,s) 1 1 = -1 ∧
      exteriorSecond true false A (fun _ => 0) Δ id 1 1 s = 1 := by
  let Δ := fun p : ℂ × ℂ => lineField p 1
  have d : DifferentiableAt ℂ (fun t => Δ (t,s)) s := by
    unfold Δ lineField
    fun_prop
  have hδ : delta true (fun t => Δ (t,s)) s 1 = -1 := by
    rw [(delta_holomorphic d 1).1]
    have e : (fun t => Δ (t,s)) = fun t => s-id t := by
      ext t
      simp [Δ, lineField]
    rw [e, ((hasFDerivAt_const (𝕜 := ℂ) s s).fun_sub (hasFDerivAt_id s)).fderiv]
    simp
  have e : chartCurvature true false (fun _ => 0) Δ (s,s) 1 1 = -1 := by
    rw [chartCurvature, hδ, delta_const]
    simp [fieldBracket]
  have hΔ : DifferentiableAt ℝ Δ (s,id s) := by unfold Δ lineField; fun_prop
  have rΔ : DifferentiableAt ℂ (fun z => Δ (s,z)) (id s) := by unfold Δ lineField; fun_prop
  refine ⟨e, ?_⟩
  change exteriorSecond true false A (fun _ => 0) Δ id 1 1 s = 1
  rw [curvature_second_derivative (x := s) (u := id) contDiffAt_id
    (differentiableAt_const _) hΔ (differentiableAt_const _) rΔ hA, id_eq, e, neg_neg]

end NonlinearBKNMorphism.Linearization.Examples
