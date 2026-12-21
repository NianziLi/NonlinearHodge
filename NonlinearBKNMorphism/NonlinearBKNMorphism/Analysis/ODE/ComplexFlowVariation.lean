import NonlinearBKNMorphism.Analysis.ODE.ComplexODEUniqueness
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # The variational equation for a holomorphic local flow -/

noncomputable section

open Set Filter Metric
open scoped Topology

namespace NonlinearHodge.PaperGeometry.ComplexODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- A jointly holomorphic flow of an autonomous vector field, defined for
initial points in `U` and taking values in `W`. -/
structure AutonomousFlow (X : E → E) (U W : Set E) where
  radius : ℝ
  radius_pos : 0 < radius
  value : ℂ × E → E
  holomorphic : DifferentiableOn ℂ value (ball 0 radius ×ˢ U)
  initial (x) : x ∈ U → value (0, x) = x
  inside (t) (x) : t ∈ ball 0 radius → x ∈ U → value (t, x) ∈ W
  equation (t) (x) : t ∈ ball 0 radius → x ∈ U →
    HasDerivAt (fun s => value (s, x)) (X (value (t, x))) t

/-- A holomorphic vector field on an open neighborhood has a local
autonomous flow, from the parametric complex Picard theorem. -/
theorem exists_autonomousFlow_near {X : E → E} {W : Set E} (oW : IsOpen W)
    (hol : DifferentiableOn ℂ X W) {x₀ : E} (hx₀ : x₀ ∈ W) :
    ∃ ε > 0, Nonempty (AutonomousFlow X (ball x₀ (ε / 4)) W) := by
  obtain ⟨ε, hε, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (oW.mem_nhds hx₀)
  have hX : ContDiffOn ℂ 1 X W :=
    (MultiComplexRegularity.differentiableOn_contDiffOn_complex oW hol).of_le
      (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  let F : ℂ × E → E := X ∘ Prod.snd
  have smooth : ContDiffOn ℂ 1 F (ball ((0 : ℂ), x₀) ε) := by
    refine hX.comp contDiff_snd.contDiffOn ?_
    intro p hp
    apply sub
    apply mem_closedBall.mpr
    have hh := mem_ball.mp hp
    rw [Prod.dist_eq, max_lt_iff] at hh
    exact hh.2.le
  obtain ⟨r, hr, _, f, hf, sol⟩ := exists_parametric_solution_near F 0 x₀ hε smooth
  refine ⟨ε, hε, ⟨⟨r, hr, f, hf,
    fun x hx => (sol x hx).1, ?_, fun t x ht hx => ((sol x hx).2 t ht).2⟩⟩⟩
  intro t x ht hx
  apply sub
  exact closedBall_subset_closedBall (by linarith : ε / 2 ≤ ε) ((sol x hx).2 t ht).1

omit [FiniteDimensional ℂ E] in
/-- The time derivative of the flow, as a component of its joint Fréchet derivative. -/
theorem AutonomousFlow.time_derivative {X : E → E} {U W : Set E}
    (H : AutonomousFlow X U W) (oU : IsOpen U)
    {t : ℂ} {x : E} (ht : t ∈ ball 0 H.radius) (hx : x ∈ U) :
    fderiv ℂ H.value (t, x) (1, 0) = X (H.value (t, x)) := by
  have oD : IsOpen (ball (0 : ℂ) H.radius ×ˢ U) := isOpen_ball.prod oU
  have hp : (t, x) ∈ ball (0 : ℂ) H.radius ×ˢ U := ⟨ht,hx⟩
  have df := (H.holomorphic.differentiableAt (oD.mem_nhds hp)).hasFDerivAt
  have line : HasDerivAt (fun t : ℂ => (t, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have d : HasDerivAt (fun t => H.value (t, x)) (fderiv ℂ H.value (t, x) (1, 0)) t :=
    df.comp_hasDerivAt t line
  exact d.deriv.symm.trans (H.equation t x ht hx).deriv

omit [FiniteDimensional ℂ E] in
/-- The initial-point derivative at time zero is the identity. -/
theorem AutonomousFlow.initial_derivative {X : E → E} {U W : Set E}
    (H : AutonomousFlow X U W) (oU : IsOpen U) {x : E} (hx : x ∈ U) (v : E) :
    fderiv ℂ H.value (0, x) (0, v) = v := by
  let inc := ContinuousLinearMap.inr ℂ ℂ E
  have hp : ((0 : ℂ), x) ∈ ball (0 : ℂ) H.radius ×ˢ U := ⟨mem_ball_self H.radius_pos,hx⟩
  have df := (H.holomorphic.differentiableAt ((isOpen_ball.prod oU).mem_nhds hp)).hasFDerivAt
  have germ : H.value ∘ (fun y : E => ((0 : ℂ), y)) =ᶠ[𝓝 x] id :=
    (show ∀ᶠ y in 𝓝 x, y ∈ U from oU.mem_nhds hx).mono H.initial
  have di : HasFDerivAt (fun y : E => ((0 : ℂ), y)) inc x := inc.hasFDerivAt
  have eq := ((df.comp x di).fderiv).symm.trans (germ.fderiv_eq.trans fderiv_id)
  exact congrArg (fun D : E →L[ℂ] E => D v) eq

/-- The spatial derivative of a holomorphic flow solves the linear
variational equation. The symmetry of the second derivative interchanges
the time and initial-point derivatives. -/
theorem AutonomousFlow.variational {X : E → E} {U W : Set E}
    (H : AutonomousFlow X U W) (oU : IsOpen U) (oW : IsOpen W)
    (holX : DifferentiableOn ℂ X W) {t : ℂ} {x : E}
    (ht : t ∈ ball 0 H.radius) (hx : x ∈ U) (v : E) :
    HasDerivAt (fun s => fderiv ℂ H.value (s, x) (0, v))
      (fderiv ℂ X (H.value (t, x)) (fderiv ℂ H.value (t, x) (0, v))) t := by
  let D := ball (0 : ℂ) H.radius ×ˢ U
  have oD : IsOpen D := isOpen_ball.prod oU
  have hp : (t, x) ∈ D := ⟨ht, hx⟩
  let a : ℂ × E := (1, 0)
  let b : ℂ × E := (0, v)
  let J (q : ℂ × E) := fderiv ℂ H.value q
  have jac : DifferentiableAt ℂ J (t, x) :=
    (MultiComplexRegularity.differentiableOn_jacobian oD H.holomorphic).differentiableAt (oD.mem_nhds hp)
  have sym : IsSymmSndFDerivAt ℂ H.value (t, x) := by
    have hs : ContDiffAt ℂ 2 H.value (t, x) :=
      ((MultiComplexRegularity.differentiableOn_contDiffOn_complex oD H.holomorphic).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffAt (oD.mem_nhds hp)
    exact hs.isSymmSndFDerivAt (by simp)
  have germ : (fun q => J q a) =ᶠ[𝓝 (t, x)] X ∘ H.value := by
    filter_upwards [oD.mem_nhds hp] with q hq
    exact H.time_derivative oU hq.1 hq.2
  have f_a : HasFDerivAt (fun q => J q a)
      ((ContinuousLinearMap.apply ℂ E a).comp (fderiv ℂ J (t, x))) (t, x) :=
    (ContinuousLinearMap.apply ℂ E a).hasFDerivAt.comp (t, x) jac.hasFDerivAt
  have dX := (holX.differentiableAt (oW.mem_nhds (H.inside _ _ ht hx))).hasFDerivAt
  have dH := (H.holomorphic.differentiableAt (oD.mem_nhds hp)).hasFDerivAt
  have deq := f_a.fderiv.symm.trans (germ.fderiv_eq.trans (dX.comp (t,x) dH).fderiv)
  have at_b := congrArg (fun M : (ℂ × E) →L[ℂ] E => M b) deq
  have f_b : HasFDerivAt (fun q => J q b)
      ((ContinuousLinearMap.apply ℂ E b).comp (fderiv ℂ J (t, x))) (t, x) :=
    (ContinuousLinearMap.apply ℂ E b).hasFDerivAt.comp (t, x) jac.hasFDerivAt
  have line : HasDerivAt (fun t : ℂ => (t, x)) a t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have dh := f_b.comp_hasDerivAt t line
  have same : fderiv ℂ J (t, x) a b =
      fderiv ℂ X (H.value (t, x)) (fderiv ℂ H.value (t, x) (0, v)) :=
    (sym.eq a b).trans at_b
  change HasDerivAt (fun s => J (s, x) b) (fderiv ℂ J (t, x) a b) t at dh
  rwa [same] at dh

/-- The differential of the flow transports every holomorphic vector
field whose Lie bracket with the generator vanishes. -/
theorem AutonomousFlow.preserves_bracketZero {X Y : E → E} {U W : Set E}
    (H : AutonomousFlow X U W) (oU : IsOpen U) (oW : IsOpen W)
    (holX : DifferentiableOn ℂ X W) (holY : DifferentiableOn ℂ Y W)
    (bracket : ∀ x ∈ W, fderiv ℂ Y x (X x) = fderiv ℂ X x (Y x))
    {x : E} (hx : x ∈ U) {t : ℂ} (ht : t ∈ ball 0 H.radius) :
    fderiv ℂ H.value (t, x) (0, Y x) = Y (H.value (t, x)) := by
  let A (z : ℂ) := fderiv ℂ X (H.value (z,x))
  have hX : ContDiffOn ℂ 1 X W :=
    (MultiComplexRegularity.differentiableOn_contDiffOn_complex oW holX).of_le
      (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have cA : ContinuousOn A (ball 0 H.radius) :=
    (hX.continuousOn_fderiv_of_isOpen oW le_rfl).comp
      (H.holomorphic.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun z hz => ⟨hz,hx⟩))
      (fun z hz => H.inside _ _ hz hx)
  have hy (z : ℂ) (hz : z ∈ ball 0 H.radius) :
      HasDerivAt (fun s => Y (H.value (s,x))) (A z (Y (H.value (z,x)))) z := by
    have mem := H.inside z x hz hx
    have dh := (holY.differentiableAt (oW.mem_nhds mem)).hasFDerivAt.comp_hasDerivAt z (H.equation z x hz hx)
    change HasDerivAt (fun s => Y (H.value (s,x)))
      (fderiv ℂ Y (H.value (z,x)) (X (H.value (z,x)))) z at dh
    rwa [bracket _ mem] at dh
  have init : fderiv ℂ H.value (0, x) (0, Y x) = Y (H.value (0,x)) :=
    (H.initial_derivative oU hx (Y x)).trans (congrArg Y (H.initial x hx)).symm
  exact linear_unique_on_disk cA (fun _ hz => H.variational oU oW holX hz hx _) hy init ht

end NonlinearHodge.PaperGeometry.ComplexODE
