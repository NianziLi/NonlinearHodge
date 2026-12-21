import NonlinearBKNMorphism.Cohomology.Dolbeault.SecondDolbeault
import NonlinearBKNMorphism.Analysis.ODE.SmoothParameterIntegral
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # The local Cauchy–Green operator in polar coordinates -/

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Interval Topology

namespace NonlinearHodge.PaperGeometry.CauchyGreen

private def direction (θ : ℝ) : ℂ := exp (θ * I)

/-- Unnormalized circular mean about the given point. -/
def circularMean (g : ℂ → ℂ) (z : ℂ) (r : ℝ) : ℂ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap z r θ)

private theorem smooth_direction : ContDiff ℝ ∞ direction := by
  unfold direction
  exact ((Complex.contDiff_exp : ContDiff ℂ ∞ exp).restrict_scalars ℝ).comp
    (Complex.ofRealCLM.contDiff.mul contDiff_const)

private theorem smooth_circle (z : ℂ) : ContDiff ℝ ∞ (fun p : ℝ × ℝ => circleMap z p.1 p.2) := by
  have dir : ContDiff ℝ ∞ (fun p : ℝ × ℝ => direction p.2) :=
    smooth_direction.comp contDiff_snd
  exact contDiff_const.add ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul dir)

private theorem radius_derivative (z : ℂ) (r θ : ℝ) :
    HasDerivAt (fun s : ℝ => circleMap z s θ) (direction θ) r := by
  unfold circleMap direction
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
    ((Complex.ofRealCLM.hasFDerivAt (x := r)).hasDerivAt.mul_const (exp (θ * I))).const_add z

private theorem circularMean_derivative (g : ℂ → ℂ) (smooth : ContDiff ℝ ∞ g)
    (z : ℂ) (r : ℝ) :
    HasDerivAt (circularMean g z)
      (∫ θ in (0 : ℝ)..(2 * Real.pi), fderiv ℝ g (circleMap z r θ) (direction θ)) r := by
  let F (p : ℝ × ℝ) := g (circleMap z p.1 p.2)
  have hF : ContDiff ℝ ∞ F := smooth.comp (smooth_circle z)
  let D (θ : ℝ) := (fderiv ℝ F (r,θ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
  have dc := hasFDerivAt_parameterIntervalIntegral F (hF.of_le (by simp)) 0 (2 * Real.pi) r
  have derivative : HasDerivAt (circularMean g z) ((∫ θ in (0 : ℝ)..(2 * Real.pi), D θ) 1) r :=
    dc.hasDerivAt
  have related (θ : ℝ) : D θ 1 = fderiv ℝ g (circleMap z r θ) (direction θ) := by
    have radial := ((smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
      (radius_derivative z r θ))
    have path : HasFDerivAt (fun s : ℝ => (s,θ)) (ContinuousLinearMap.inl ℝ ℝ ℝ) r :=
      (hasFDerivAt_id r).prodMk (hasFDerivAt_const θ r)
    have fromF := ((hF.differentiable (by simp) (r,θ)).hasFDerivAt.comp r path).hasDerivAt
    exact fromF.unique radial
  refine derivative.congr_deriv ?_
  have hi : IntervalIntegrable D volume 0 (2 * Real.pi) :=
    (((hF.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const).intervalIntegrable _ _
  rw [ContinuousLinearMap.intervalIntegral_apply hi 1]
  exact intervalIntegral.integral_congr fun θ _ => related θ

/-- The weighted circular mean of the antiholomorphic derivative is
half the radial derivative of the unweighted circular mean. The
angular derivative cancels over one period. -/
theorem circularMean_derivative_dbar (g : ℂ → ℂ) (smooth : ContDiff ℝ ∞ g)
    (z : ℂ) (r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (circularMean g z)
      (2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        LocalDolbeault.dbar g (circleMap z r θ) (direction θ)) r := by
  let radial θ := fderiv ℝ g (circleMap z r θ) (direction θ)
  let angular θ := fderiv ℝ g (circleMap z r θ) (circleMap 0 r θ * I)
  have cr : Continuous radial := (smooth.continuous_fderiv (by simp)).comp
    (continuous_circleMap z r) |>.clm_apply smooth_direction.continuous
  have ca : Continuous angular := (smooth.continuous_fderiv (by simp)).comp
    (continuous_circleMap z r) |>.clm_apply ((continuous_circleMap 0 r).mul continuous_const)
  have angularZero : (∫ θ in (0 : ℝ)..(2 * Real.pi), angular θ) = 0 := by
    have d (θ : ℝ) : HasDerivAt (fun t => g (circleMap z r t)) (angular θ) θ :=
      (smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circleMap z r θ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => d θ) (ca.intervalIntegrable _ _)]
    rw [show circleMap z r (2 * Real.pi) = circleMap z r 0 by
      simpa only [zero_add] using periodic_circleMap z r 0]
    exact sub_self _
  have eval (θ : ℝ) :
      LocalDolbeault.dbar g (circleMap z r θ) (direction θ) =
        (2 : ℂ)⁻¹ * (radial θ + (I / (r : ℂ)) * angular θ) := by
    rw [LocalDolbeault.dbar, LocalDolbeault.antiPart_apply]
    change (2 : ℂ)⁻¹ * (radial θ + I * fderiv ℝ g (circleMap z r θ) (I * direction θ)) = _
    have inside : circleMap 0 r θ * I = r • (I * direction θ) := by
      rw [circleMap_zero]
      simp [direction, Complex.real_smul]
      ring
    have eq := (fderiv ℝ g (circleMap z r θ)).map_smul r (I * direction θ)
    have rr : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
    rw [show angular θ = (r : ℂ) * fderiv ℝ g (circleMap z r θ) (I * direction θ) by
      dsimp [angular]
      rw [inside, eq, Complex.real_smul] ]
    rw [← mul_assoc (I / (r : ℂ)), div_mul_cancel₀ _ rr]
  refine (circularMean_derivative g smooth z r).congr_deriv ?_
  have intEq := intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
    (fun θ _ => eval θ)
  have scaled : IntervalIntegrable (fun θ => I / (r : ℂ) * angular θ) volume 0 (2 * Real.pi) :=
    (continuous_const.mul ca).intervalIntegrable _ _
  rw [intEq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (cr.intervalIntegrable _ _) scaled,
    intervalIntegral.integral_const_mul, angularZero, mul_zero, add_zero]
  ring

private theorem dbar_parameterIntervalIntegral {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [ProperSpace E]
    (F : E × ℝ → ℂ) (hF : ContDiff ℝ 1 F) (a b : ℝ) (z v : E) :
    LocalDolbeault.dbar (fun y => ∫ t in a..b, F (y,t)) z v =
      ∫ t in a..b, LocalDolbeault.dbar (fun y => F (y,t)) z v := by
  let D (t : ℝ) := (fderiv ℝ F (z,t)).comp (ContinuousLinearMap.inl ℝ E ℝ)
  have cD : Continuous D :=
    ((hF.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  have slice (t : ℝ) : fderiv ℝ (fun y => F (y,t)) z = D t := by
    have path : HasFDerivAt (fun y : E => (y,t)) (ContinuousLinearMap.inl ℝ E ℝ) z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const t z)
    exact ((hF.differentiable one_ne_zero (z,t)).hasFDerivAt.comp z path).fderiv
  simp only [LocalDolbeault.dbar, LocalDolbeault.antiPart_apply, smul_eq_mul, slice]
  rw [(hasFDerivAt_parameterIntervalIntegral F hF a b z).fderiv]
  change (2 : ℂ)⁻¹ * ((∫ t in a..b, D t) v + I * (∫ t in a..b, D t) (I • v)) = _
  rw [ContinuousLinearMap.intervalIntegral_apply (cD.intervalIntegrable _ _) v,
    ContinuousLinearMap.intervalIntegral_apply (cD.intervalIntegrable _ _) (I • v),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul]
  · exact (cD.clm_apply continuous_const).intervalIntegrable _ _
  · exact (continuous_const.mul (cD.clm_apply continuous_const)).intervalIntegrable _ _

private def weighted (g : ℂ → ℂ) (q : (ℂ × ℝ) × ℝ) : ℂ :=
  conj (direction q.2) * g (circleMap q.1.1 q.1.2 q.2)

private theorem smooth_weighted {g : ℂ → ℂ} (smooth : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (weighted g) := by
  have d : ContDiff ℝ ∞ (fun q : (ℂ × ℝ) × ℝ => direction q.2) :=
    smooth_direction.comp contDiff_snd
  have amount : ContDiff ℝ ∞ (fun q : (ℂ × ℝ) × ℝ => (q.1.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)
  exact (Complex.conjCLE.contDiff.comp d).mul
    (smooth.comp ((contDiff_fst.comp contDiff_fst).add (amount.mul d)))

private def angularPrimitive (g : ℂ → ℂ) (q : ℂ × ℝ) : ℂ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), weighted g (q,θ)

private theorem smooth_angularPrimitive {g : ℂ → ℂ} (smooth : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (angularPrimitive g) :=
  contDiff_parameterIntervalIntegral _ (smooth_weighted smooth) _ _

private theorem dbar_angularPrimitive {g : ℂ → ℂ} (smooth : ContDiff ℝ ∞ g)
    (z : ℂ) (r : ℝ) :
    LocalDolbeault.dbar (fun y => angularPrimitive g (y,r)) z 1 =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), LocalDolbeault.dbar g (circleMap z r θ) (direction θ) := by
  let withRadius := fun p : ℂ × ℝ => weighted g ((p.1,r),p.2)
  have hRadius : ContDiff ℝ ∞ withRadius :=
    (smooth_weighted smooth).comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
  change LocalDolbeault.dbar (fun y => ∫ θ in (0 : ℝ)..(2 * Real.pi), withRadius (y,θ)) z 1 = _
  rw [dbar_parameterIntervalIntegral withRadius (hRadius.of_le (by simp))]
  apply intervalIntegral.integral_congr
  intro θ _
  let shift := fun x : ℂ => x + (r : ℂ) * direction θ
  let weight := fun x : ℂ => conj (direction θ) * x
  have hs : HasFDerivAt shift (ContinuousLinearMap.id ℂ ℂ) z :=
    (hasFDerivAt_id z).add_const _
  have hw : HasFDerivAt weight ((conj (direction θ)) • ContinuousLinearMap.id ℂ ℂ)
      (g (shift z)) := by
    simpa only [weight, id_eq, smul_eq_mul] using!
      (hasFDerivAt_id (𝕜 := ℂ) (g (shift z))).const_smul (conj (direction θ))
  have hg : DifferentiableAt ℝ g (shift z) := smooth.differentiable (by simp) _
  change LocalDolbeault.dbar (weight ∘ (g ∘ shift)) z 1 = _
  rw [LocalDolbeault.dbar_holomorphic_comp (f := g ∘ shift) (g := weight) hw.differentiableAt
    (hg.comp z (hs.differentiableAt.restrictScalars ℝ)),
    LocalDolbeault.dbar_comp_holomorphic (f := g) (g := shift) hg hs.differentiableAt,
    Function.comp_apply, hw.fderiv, hs.fderiv]
  change conj (direction θ) * LocalDolbeault.dbar g (circleMap z r θ) 1 = _
  have eq := LocalDolbeault.antiPart_smul (fderiv ℝ g (circleMap z r θ)) (direction θ) (1 : ℂ)
  simpa [LocalDolbeault.dbar, smul_eq_mul] using eq.symm

/-- The Cauchy–Green primitive with integration on a disk of fixed
radius about the evaluation point. Polar coordinates cancel the
radial denominator. The negative sign corresponds to (1/(z-w)). -/
def primitive (g : ℂ → ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  -(Real.pi : ℂ)⁻¹ * ∫ r in (0 : ℝ)..R, angularPrimitive g (z,r)

theorem smooth_primitive {g : ℂ → ℂ} (smooth : ContDiff ℝ ∞ g) (R : ℝ) :
    ContDiff ℝ ∞ (primitive g R) :=
  contDiff_const.mul (contDiff_parameterIntervalIntegral _ (smooth_angularPrimitive smooth) _ _)

/-- The Cauchy–Green integral is a right inverse for the coefficient
of the antiholomorphic derivative when the data vanish on the outer
circle. -/
theorem dbar_primitive {g : ℂ → ℂ} (smooth : ContDiff ℝ ∞ g) (z : ℂ)
    {R : ℝ} (hR : 0 ≤ R) (boundary : ∀ θ, g (circleMap z R θ) = 0) :
    LocalDolbeault.dbar (primitive g R) z 1 = g z := by
  let means := fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi),
    LocalDolbeault.dbar g (circleMap z r θ) (direction θ)
  let coeff := -(Real.pi : ℂ)⁻¹
  let F := angularPrimitive g
  let integral := fun x => ∫ r in (0 : ℝ)..R, F (x,r)
  have hF : ContDiff ℝ ∞ F := smooth_angularPrimitive smooth
  have hInt : ContDiff ℝ ∞ integral := contDiff_parameterIntervalIntegral _ hF _ _
  have dConst : HasFDerivAt (fun x : ℂ => coeff * x)
      (coeff • ContinuousLinearMap.id ℂ ℂ) (integral z) :=
    by simpa only [id_eq, smul_eq_mul] using!
      (hasFDerivAt_id (𝕜 := ℂ) (integral z)).const_smul coeff
  change LocalDolbeault.dbar ((fun x : ℂ => coeff * x) ∘ integral) z 1 = g z
  rw [LocalDolbeault.dbar_holomorphic_comp dConst.differentiableAt
    (hInt.differentiable (by simp) z), dConst.fderiv, dbar_parameterIntervalIntegral F (hF.of_le (by simp))]
  change coeff * (∫ r in (0 : ℝ)..R, LocalDolbeault.dbar (fun y => F (y,r)) z 1) = g z
  have cont_means : Continuous means := by
    have eq : means = fun r => LocalDolbeault.dbar (fun y => F (y,r)) z 1 := by
      funext r
      exact (dbar_angularPrimitive smooth z r).symm
    have slice (r : ℝ) : fderiv ℝ (fun y => F (y,r)) z =
        (fderiv ℝ F (z,r)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ) := by
      have path : HasFDerivAt (fun y : ℂ => (y,r)) (ContinuousLinearMap.inl ℝ ℂ ℝ) z :=
        (hasFDerivAt_id z).prodMk (hasFDerivAt_const r z)
      exact ((hF.differentiable (by simp) (z,r)).hasFDerivAt.comp z path).fderiv
    have partialDerivative : Continuous (fun r => (fderiv ℝ F (z,r)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)) :=
      ((hF.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const
    simp only [eq, LocalDolbeault.dbar, LocalDolbeault.antiPart_apply, slice]
    exact (continuous_const (y := (2 : ℂ)⁻¹)).smul
      ((partialDerivative.clm_apply (continuous_const (y := (1 : ℂ)))).add
        ((continuous_const (y := I)).smul
          (partialDerivative.clm_apply (continuous_const (y := I • (1 : ℂ))))))
  have value : (∫ r in (0 : ℝ)..R, 2 * means r) = circularMean g z R - circularMean g z 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
    · exact (fun r => (circularMean_derivative g smooth z r).continuousAt) |> continuous_iff_continuousAt.mpr |>.continuousOn
    · exact fun r hr => circularMean_derivative_dbar g smooth z r (ne_of_gt hr.1)
    · exact (continuous_const.mul cont_means).intervalIntegrable _ _
  have right : circularMean g z R = 0 := by simp [circularMean, boundary]
  have left : circularMean g z 0 = (2 * (Real.pi : ℂ)) * g z := by
    simp [circularMean, circleMap]
  rw [right, left, zero_sub, intervalIntegral.integral_const_mul] at value
  have intEq := intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := R)
    (fun r _ => dbar_angularPrimitive smooth z r)
  rw [intEq]
  have two : (2 : ℂ) ≠ 0 := by norm_num
  have pi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have eq : (∫ r in (0 : ℝ)..R, means r) = -(2 * (Real.pi : ℂ) * g z) / 2 :=
    (eq_div_iff two).2 ((mul_comm _ _).trans value)
  change coeff * (∫ r in (0 : ℝ)..R, means r) = g z
  rw [eq]
  dsimp [coeff]
  field_simp

/-- In one complex dimension a smooth scalar coefficient on an open
set has a smooth local Dolbeault primitive. The outer integration
circle is chosen outside the support of a cutoff of the coefficient. -/
theorem local_primitive {U : Set ℂ} (openU : IsOpen U) {g : ℂ → ℂ}
    (smooth : ContDiffOn ℝ ∞ g U) {x : ℂ} (hx : x ∈ U) :
    ∃ ρ > 0, Metric.ball x ρ ⊆ U ∧ ∃ u : ℂ → ℂ,
      ContDiff ℝ ∞ u ∧ ∀ z ∈ Metric.ball x ρ, LocalDolbeault.dbar u z 1 = g z := by
  obtain ⟨R,hR,hRU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (openU.mem_nhds hx)
  let cutoff : ContDiffBump x := ⟨R / 2,R,half_pos hR,half_lt_self hR⟩
  let G := fun z => (cutoff z : ℝ) • g z
  have hG : ContDiff ℝ ∞ G := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases h : z ∈ Metric.closedBall x R
    · exact cutoff.contDiff.contDiffAt.smul (smooth.contDiffAt (openU.mem_nhds (hRU h)))
    · have hz : ∀ᶠ y in 𝓝 z, y ∈ (Metric.closedBall x R)ᶜ :=
        Metric.isClosed_closedBall.isOpen_compl.mem_nhds h
      have eq : G =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
        filter_upwards [hz] with y hy
        have zero : cutoff y = 0 :=
          cutoff.zero_of_le_dist (le_of_not_ge (fun hle => hy (Metric.mem_closedBall.mpr hle)))
        simp [G, zero]
      exact contDiffAt_const.congr_of_eventuallyEq eq
  refine ⟨R / 2,half_pos hR,?_, primitive G (2 * R), smooth_primitive hG _, ?_⟩
  · exact (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (half_le_self hR.le))).trans hRU
  · intro z hz
    have hz' : dist z x < R / 2 := Metric.mem_ball.mp hz
    have outer (θ : ℝ) : G (circleMap z (2 * R) θ) = 0 := by
      have hrad : dist (circleMap z (2 * R) θ) z = 2 * R :=
        circleMap_mem_sphere z (by positivity) θ
      have ht := dist_triangle (circleMap z (2 * R) θ) x z
      rw [hrad, dist_comm x z] at ht
      have zero : cutoff (circleMap z (2 * R) θ) = 0 :=
        cutoff.zero_of_le_dist (by change R ≤ dist _ x; linarith)
      simp [G, zero]
    rw [dbar_primitive hG z (by positivity) outer]
    have one : cutoff z = 1 := cutoff.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
    simp [G, one]

section Parameters

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- Apply the primitive in the last complex coordinate, with the
other coordinates kept as parameters. -/
def parameterPrimitive (g : E × ℂ → ℂ) (R : ℝ) (p : E × ℂ) : ℂ :=
  primitive (fun w => g (p.1,w)) R p.2

private def parameterAngular (g : E × ℂ → ℂ) (p : (E × ℂ) × ℝ) : ℂ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    conj (direction θ) * g (p.1.1, circleMap p.1.2 p.2 θ)

private theorem smooth_parameterAngular {g : E × ℂ → ℂ} (smooth : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (parameterAngular g) := by
  let V := ((E × ℂ) × ℝ) × ℝ
  have d : ContDiff ℝ ∞ (fun q : V => direction q.2) := smooth_direction.comp contDiff_snd
  have amount : ContDiff ℝ ∞ (fun q : V => (q.1.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)
  have p : ContDiff ℝ ∞ (fun q : V => q.1.1) := contDiff_fst.comp contDiff_fst
  let F (q : V) := conj (direction q.2) * g (q.1.1.1, circleMap q.1.1.2 q.1.2 q.2)
  have hF : ContDiff ℝ ∞ F :=
    (Complex.conjCLE.contDiff.comp d).mul (smooth.comp
      ((contDiff_fst.comp p).prodMk ((contDiff_snd.comp p).add (amount.mul d))))
  exact contDiff_parameterIntervalIntegral F hF 0 (2 * Real.pi)

theorem smooth_parameterPrimitive {g : E × ℂ → ℂ} (smooth : ContDiff ℝ ∞ g) (R : ℝ) :
    ContDiff ℝ ∞ (parameterPrimitive g R) := by
  change ContDiff ℝ ∞ (fun p : E × ℂ =>
    -(Real.pi : ℂ)⁻¹ * ∫ r in (0 : ℝ)..R, parameterAngular g (p,r))
  exact contDiff_const.mul
    (contDiff_parameterIntervalIntegral (parameterAngular g) (smooth_parameterAngular smooth) 0 R)

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- With the parameters fixed, the last component of the Dolbeault
derivative is the coefficient supplied to the integral. -/
theorem dbar_parameterPrimitive_last {g : E × ℂ → ℂ} (smooth : ContDiff ℝ ∞ g)
    (p : E × ℂ) {R : ℝ} (hR : 0 ≤ R)
    (boundary : ∀ θ, g (p.1, circleMap p.2 R θ) = 0) :
    LocalDolbeault.dbar (parameterPrimitive g R) p (0,1) = g p := by
  rw [← LocalDolbeault.dbar_verticalSlice
    ((smooth_parameterPrimitive smooth R).differentiable (by simp) p)]
  change LocalDolbeault.dbar (primitive (fun w => g (p.1,w)) R) p.2 1 = g p
  exact dbar_primitive (smooth.comp (contDiff_const.prodMk contDiff_id)) p.2 hR boundary

omit [ProperSpace E] in
private theorem dbar_const_mul {f : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x)
    (c : ℂ) (v : E) :
    LocalDolbeault.dbar (fun y => c * f y) x v = c * LocalDolbeault.dbar f x v := by
  simpa only [smul_eq_mul] using! LocalDolbeault.dbar_const_smul hf c v

/-- The Cauchy–Green operator in the last coordinate commutes with
the Dolbeault derivative in every parameter direction. -/
theorem dbar_parameterPrimitive_base {g : E × ℂ → ℂ} (smooth : ContDiff ℝ ∞ g)
    (p : E × ℂ) (R : ℝ) (v : E) :
    LocalDolbeault.dbar (parameterPrimitive g R) p (v,0) =
      primitive (fun w => LocalDolbeault.dbar (fun x => g (x,w)) p.1 v) R p.2 := by
  let z := p.2
  let F (q : E × ℝ) := parameterAngular g ((q.1,z),q.2)
  have hF : ContDiff ℝ ∞ F := (smooth_parameterAngular smooth).comp
    ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
  have hInt : ContDiff ℝ ∞ (fun x => ∫ r in (0 : ℝ)..R, F (x,r)) :=
    contDiff_parameterIntervalIntegral F hF 0 R
  rw [← LocalDolbeault.dbar_baseSlice
    ((smooth_parameterPrimitive smooth R).differentiable (by simp) p)]
  change LocalDolbeault.dbar (fun x => -(Real.pi : ℂ)⁻¹ * ∫ r in (0 : ℝ)..R, F (x,r))
    p.1 v = _
  rw [dbar_const_mul (hInt.differentiable (by simp) p.1) (-(Real.pi : ℂ)⁻¹) v,
    dbar_parameterIntervalIntegral F (hF.of_le (by simp))]
  apply congrArg (fun u : ℂ => -(Real.pi : ℂ)⁻¹ * u)
  apply intervalIntegral.integral_congr
  intro r _
  let H (q : E × ℝ) := conj (direction q.2) * g (q.1, circleMap z r q.2)
  have shiftSmooth : ContDiff ℝ ∞ (fun θ => circleMap z r θ) :=
    contDiff_const.add (contDiff_const.mul smooth_direction)
  have hH : ContDiff ℝ ∞ H :=
    ((Complex.conjCLE.contDiff.comp smooth_direction).comp contDiff_snd).mul
      (smooth.comp (contDiff_fst.prodMk (shiftSmooth.comp contDiff_snd)))
  change LocalDolbeault.dbar (fun x => ∫ θ in (0 : ℝ)..(2 * Real.pi), H (x,θ)) p.1 v = _
  rw [dbar_parameterIntervalIntegral H (hH.of_le (by simp))]
  apply intervalIntegral.integral_congr
  intro θ _
  have hg : DifferentiableAt ℝ (fun x => g (x,circleMap z r θ)) p.1 :=
    (smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _
  exact dbar_const_mul hg (conj (direction θ)) v

/-- Solve in the last coordinate of a neighborhood. The cutoff is
a product of cutoffs, so the solution preserves any parameter
direction in which the coefficient is holomorphic along the slice. -/
theorem local_parameter_primitive [HasContDiffBump E] {U : Set (E × ℂ)} (openU : IsOpen U)
    {g : E × ℂ → ℂ} (smooth : ContDiffOn ℝ ∞ g U) {p : E × ℂ} (hp : p ∈ U) :
    ∃ ρ > 0, Metric.ball p ρ ⊆ U ∧ ∃ u : E × ℂ → ℂ, ContDiff ℝ ∞ u ∧
      ∀ q ∈ Metric.ball p ρ, LocalDolbeault.dbar u q (0,1) = g q ∧
        ∀ v : E, (∀ w : ℂ, (q.1,w) ∈ U → LocalDolbeault.dbar g (q.1,w) (v,0) = 0) →
          LocalDolbeault.dbar u q (v,0) = 0 := by
  obtain ⟨R,hR,hRU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (openU.mem_nhds hp)
  let base : ContDiffBump p.1 := ⟨R / 2,R,half_pos hR,half_lt_self hR⟩
  let last : ContDiffBump p.2 := ⟨R / 2,R,half_pos hR,half_lt_self hR⟩
  let G := fun q : E × ℂ => (base q.1 * last q.2 : ℝ) • g q
  have hG : ContDiff ℝ ∞ G := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases h : y ∈ Metric.closedBall p R
    · exact (((base.contDiff.comp contDiff_fst).mul (last.contDiff.comp contDiff_snd)).contDiffAt).smul
        (smooth.contDiffAt (openU.mem_nhds (hRU h)))
    · have near : ∀ᶠ a in 𝓝 y, a ∈ (Metric.closedBall p R)ᶜ :=
        Metric.isClosed_closedBall.isOpen_compl.mem_nhds h
      have eq : G =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
        filter_upwards [near] with a ha
        have distLarge : R < max (dist a.1 p.1) (dist a.2 p.2) :=
          lt_of_not_ge (fun hle => ha (Metric.mem_closedBall.mpr hle))
        rcases lt_max_iff.mp distLarge with hbase | hlast
        · simp [G, base.zero_of_le_dist hbase.le]
        · simp [G, last.zero_of_le_dist hlast.le]
      exact contDiffAt_const.congr_of_eventuallyEq eq
  let B := Metric.ball p (R / 2)
  have BU : B ⊆ U := (Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (half_le_self hR.le))).trans hRU
  refine ⟨R / 2,half_pos hR,BU,parameterPrimitive G (2 * R),
    smooth_parameterPrimitive hG _, ?_⟩
  intro q hq
  have hbase : q.1 ∈ Metric.ball p.1 (R / 2) :=
    Metric.mem_ball.mpr ((le_max_left _ _).trans_lt (Metric.mem_ball.mp hq))
  have hlast : q.2 ∈ Metric.ball p.2 (R / 2) :=
    Metric.mem_ball.mpr ((le_max_right _ _).trans_lt (Metric.mem_ball.mp hq))
  have outer (θ : ℝ) : G (q.1,circleMap q.2 (2 * R) θ) = 0 := by
    have hrad : dist (circleMap q.2 (2 * R) θ) q.2 = 2 * R :=
      circleMap_mem_sphere q.2 (by positivity) θ
    have ht := dist_triangle (circleMap q.2 (2 * R) θ) p.2 q.2
    rw [hrad, dist_comm p.2 q.2] at ht
    have zero : last (circleMap q.2 (2 * R) θ) = 0 :=
      last.zero_of_le_dist (by change R ≤ dist _ p.2; linarith [Metric.mem_ball.mp hlast])
    simp [G, zero]
  refine ⟨?_, ?_⟩
  · rw [dbar_parameterPrimitive_last hG q (by positivity) outer]
    simp [G, base.one_of_mem_closedBall (Metric.ball_subset_closedBall hbase),
      last.one_of_mem_closedBall (Metric.ball_subset_closedBall hlast)]
  · intro v hv
    rw [dbar_parameterPrimitive_base hG]
    have eq (w : ℂ) : LocalDolbeault.dbar (fun x => G (x,w)) q.1 v = 0 := by
      by_cases inside : w ∈ Metric.closedBall p.2 R
      · have inU : (q.1,w) ∈ U := hRU (Metric.mem_closedBall.mpr (max_le
          ((Metric.mem_ball.mp hbase).le.trans (half_le_self hR.le)) (Metric.mem_closedBall.mp inside)))
        have hgs : DifferentiableAt ℝ (fun x => g (x,w)) q.1 :=
          ((smooth.contDiffAt (openU.mem_nhds inU)).differentiableAt (by simp)).comp q.1
            (differentiableAt_id.prodMk (differentiableAt_const w))
        have germ : (fun x => G (x,w)) =ᶠ[𝓝 q.1] fun x => (last w : ℝ) • g (x,w) := by
          filter_upwards [base.eventuallyEq_one_of_mem_ball hbase] with x hx
          simp [G, hx]
        rw [LocalDolbeault.dbar_congr_germ germ]
        have hs := LocalDolbeault.dbar_const_smul hgs (last w : ℂ) v
        have z : LocalDolbeault.dbar (fun x => g (x,w)) q.1 v = 0 := by
          rw [LocalDolbeault.dbar_baseSlice
            ((smooth.contDiffAt (openU.mem_nhds inU)).differentiableAt (by simp)) v]
          exact hv w inU
        change LocalDolbeault.dbar (fun x => (last w : ℂ) • g (x,w)) q.1 v =
          (last w : ℂ) • LocalDolbeault.dbar (fun x => g (x,w)) q.1 v at hs
        simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ), z, smul_zero] using! hs
      · have zz : last w = 0 :=
          last.zero_of_le_dist (le_of_not_ge (fun h => inside (Metric.mem_closedBall.mpr h)))
        simp [G, zz, LocalDolbeault.dbar, LocalDolbeault.antiPart_apply]
    simp [eq, primitive, angularPrimitive, weighted]

end Parameters

end NonlinearHodge.PaperGeometry.CauchyGreen