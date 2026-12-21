import NonlinearBKNMorphism.Analysis.ODE.ComplexPicard
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.ComplexParameterPrimitive
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexJacobian

/-! # Holomorphic dependence of Picard solutions on their initial value -/

noncomputable section

open Set Metric

namespace NonlinearHodge.PaperGeometry.ComplexODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- For the initial values in a single smaller ball, the Picard solutions
exist on a common time disk and are holomorphic jointly in time and the
initial value. -/
theorem parametricPicardLimit_on_disk (F : ℂ × E → E) (center : E) {r R M L : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (small : r * M ≤ R / 2) (contract : r * L < 1)
    (hol : ∀ z ∈ ball (0 : ℂ) r, ∀ y ∈ closedBall center R, DifferentiableAt ℂ F (z, y))
    (bound : ∀ z ∈ ball (0 : ℂ) r, ∀ y ∈ closedBall center R, ‖F (z, y)‖ ≤ M)
    (lip : ∀ z ∈ ball (0 : ℂ) r, ∀ y ∈ closedBall center R, ∀ w ∈ closedBall center R,
      ‖F (z, y) - F (z, w)‖ ≤ L * ‖y - w‖) :
    DifferentiableOn ℂ (fun q : ℂ × E => picardLimit F q.2 q.1)
      (ball (0 : ℂ) r ×ˢ ball center (R / 2)) ∧
    ∀ y₀ ∈ ball center (R / 2), picardLimit F y₀ 0 = y₀ ∧
      ∀ z ∈ ball (0 : ℂ) r, picardLimit F y₀ z ∈ closedBall center R ∧
        HasDerivAt (picardLimit F y₀) (F (z, picardLimit F y₀ z)) z := by
  let D := ball (0 : ℂ) r ×ˢ ball center (R / 2)
  have oD : IsOpen D := isOpen_ball.prod isOpen_ball
  have fit {y₀ : E} (hy₀ : y₀ ∈ ball center (R / 2)) :
      closedBall y₀ (R / 2) ⊆ closedBall center R := by
    intro y hy
    exact mem_closedBall.mpr ((dist_triangle y y₀ center).trans (by
      have a := mem_closedBall.mp hy
      have b := (mem_ball.mp hy₀).le
      linarith))
  have atInitial {y₀ : E} (hy₀ : y₀ ∈ ball center (R / 2)) :=
    picardLimit_on_disk F y₀ hr (by positivity : 0 ≤ R / 2) hM hL small contract
      (fun z hz y hy => hol z hz y (fit hy₀ hy)) (fun z hz y hy => bound z hz y (fit hy₀ hy))
      (fun z hz y hy w hw => lip z hz y (fit hy₀ hy) w (fit hy₀ hw))
  refine ⟨?_, fun y₀ hy₀ => ⟨(atInitial hy₀).2.2.1, fun z hz => ?_⟩⟩
  swap
  · have h := (atInitial hy₀).2.2.2 z hz
    exact ⟨fit hy₀ h.1, h.2⟩
  let p (n : ℕ) (q : ℂ × E) := picardIterate F q.2 n q.1
  let rhs (n : ℕ) (q : ℂ × E) := F (q.1, p n q)
  have hd (n : ℕ) : DifferentiableOn ℂ (p n) D := by
    induction n with
    | zero => exact differentiableOn_snd
    | succ n ih =>
      have rhsHol : DifferentiableOn ℂ (rhs n) D := by
        intro q hq
        have mem := fit hq.2 ((atInitial hq.2).1 n q.1 hq.1)
        exact ((hol q.1 hq.1 (p n q) mem).comp q
          (differentiableAt_fst.prodMk (ih.differentiableAt (oD.mem_nhds hq)))).differentiableWithinAt
      have smooth : ContDiffOn ℂ 1 (rhs n) D :=
        (MultiComplexRegularity.differentiableOn_contDiffOn_complex oD rhsHol).of_le
        (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
      change DifferentiableOn ℂ (fun q => q.2 + parameterPrimitive (rhs n) q) D
      exact differentiableOn_snd.add (differentiableOn_parameterPrimitive isOpen_ball smooth)
  let δ (n : ℕ) (q : ℂ × E) := p (n + 1) q - p n q
  let m (n : ℕ) := (r * L) ^ n * (r * M)
  have hm : Summable m :=
    (summable_geometric_of_lt_one (mul_nonneg hr.le hL) contract).mul_right _
  have hδ (n : ℕ) (q : ℂ × E) (hq : q ∈ D) : ‖δ n q‖ ≤ m n :=
    (atInitial hq.2).2.1 n q.1 hq.1
  change DifferentiableOn ℂ (fun q : ℂ × E => q.2 + ∑' n, δ n q) D
  exact differentiableOn_snd.add (MultiComplexRegularity.differentiableOn_tsum_of_summable_norm
    oD hm hδ (fun n => (hd (n + 1)).sub (hd n)))

/-- A holomorphic local flow on a common time disk and a neighborhood of
the initial fiber point, from local continuously complex-differentiable data. -/
theorem exists_parametric_solution_near (F : ℂ × E → E) (z₀ : ℂ) (y₀ : E)
    {ε : ℝ} (hε : 0 < ε) (hf : ContDiffOn ℂ 1 F (ball (z₀, y₀) ε)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ε / 2 ∧ ∃ y : ℂ × E → E,
      DifferentiableOn ℂ y (ball z₀ r ×ˢ ball y₀ (ε / 4)) ∧
      ∀ v ∈ ball y₀ (ε / 4), y (z₀, v) = v ∧
        ∀ z ∈ ball z₀ r, y (z, v) ∈ closedBall y₀ (ε / 2) ∧
          HasDerivAt (fun w => y (w, v)) (F (z, y (z, v))) z := by
  let data := localPicardBounds F z₀ y₀ hε hf
  let r := data.timeRadius
  let shift := fun q : ℂ × E => (z₀ + q.1, q.2)
  let unshift := fun q : ℂ × E => (q.1 - z₀, q.2)
  let G := F ∘ shift
  have dshift : Differentiable ℂ shift :=
    ((differentiable_const z₀).add differentiable_fst).prodMk differentiable_snd
  have dus : Differentiable ℂ unshift :=
    (differentiable_fst.sub (differentiable_const z₀)).prodMk differentiable_snd
  have moved {z : ℂ} (hz : z ∈ ball 0 r) : z₀ + z ∈ ball z₀ r := by
    simpa [mem_ball, dist_eq_norm] using hz
  have unmoved {z : ℂ} (hz : z ∈ ball z₀ r) : z - z₀ ∈ ball (0 : ℂ) r := by
    simpa [mem_ball, dist_eq_norm] using hz
  have quarter : ε / 2 / 2 = ε / 4 := by ring
  have ⟨h, sol⟩ := parametricPicardLimit_on_disk G y₀ data.time_pos (by positivity : 0 < ε / 2)
    data.magnitude_nonneg data.lipschitz_nonneg data.small data.contract
    (fun z hz v hv => (data.holomorphic _ (moved hz) v hv).comp (z, v) (dshift _))
    (fun z hz v hv => data.bound _ (moved hz) v hv)
    (fun z hz v hv w hw => data.lip _ (moved hz) v hv w hw)
  rw [quarter] at h sol
  refine ⟨r, data.time_pos, data.time_le, fun q => picardLimit G q.2 (q.1 - z₀), ?_, ?_⟩
  · exact h.comp dus.differentiableOn (fun _ hq => ⟨unmoved hq.1, hq.2⟩)
  · intro v hv
    refine ⟨by simpa only [sub_self] using (sol v hv).1, fun z hz => ?_⟩
    have hh := (sol v hv).2 _ (unmoved hz)
    refine ⟨hh.1, ?_⟩
    have d : HasDerivAt (fun w => w - z₀) 1 z := (hasDerivAt_id z).sub_const z₀
    simpa [G, shift] using! (hh.2.scomp z d)

end NonlinearHodge.PaperGeometry.ComplexODE
