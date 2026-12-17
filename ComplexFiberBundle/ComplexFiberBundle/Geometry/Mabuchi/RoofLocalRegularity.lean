import ComplexFiberBundle.Geometry.Mabuchi.RoofLowerDifference
import ComplexFiberBundle.Geometry.Mabuchi.RoofDerivativeBound

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff NNReal
namespace ComplexFiberBundle.Geometry.Mabuchi.LocalRoof

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E → E →L[ℝ] E →L[ℝ] ℝ} {H f : E → ℝ} {x z h k : E} {r C K : ℝ}

theorem envelope_continuousAt (hr : 0 < r) (hf : Candidate A H x r f)
    (hu : ∀ y ∈ ball x (3*r), ∀ v : E, ‖v‖ < r/4 →
      envelope A H x r (y+v) + envelope A H x r (y-v) - 2 * envelope A H x r y ≤ C*‖v‖^2)
    (hz : z ∈ ball x (3*r)) : ContinuousAt (envelope A H x r) z := by
  have hz' : z ∈ ball x (4*r) := ball_subset_ball (by linarith : 3*r ≤ 4*r) hz
  let U := envelope A H x r
  have hlow (a : ℝ) (ha : a < U z) : ∀ᶠ y in 𝓝 z, a < U y := by
    obtain ⟨w,hw,ha'⟩ := exists_candidate_gt hf ha
    have hw' : ContinuousAt w z := hw.smooth.continuousOn.continuousAt (isOpen_ball.mem_nhds hz')
    filter_upwards [hw'.eventually (lt_mem_nhds ha'),isOpen_ball.mem_nhds hz'] with y hy hy'
    exact lt_of_lt_of_le hy (hw.le_envelope hy')
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hl := hlow (U z - ε/4) (by linarith)
  have hc : Tendsto (fun y => z - (y-z)) (𝓝 z) (𝓝 z) := by
    simpa using (show Continuous (fun y => z - (y-z)) by fun_prop).tendsto z
  have hb : ∀ᶠ y in 𝓝 z, C * ‖y-z‖ ^ 2 < ε/2 :=
    (show Continuous (fun y => C * ‖y-z‖ ^ 2) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using half_pos hε : C * ‖z-z‖ ^ 2 < ε/2))
  filter_upwards [hl,hc.eventually hl,hb,ball_mem_nhds z (by positivity : 0 < r/4)] with y hy hy' hyb hym
  have he := hu z hz (y-z) (by rwa [mem_ball,dist_eq_norm] at hym)
  rw [show z + (y-z) = y by abel] at he
  rw [Real.dist_eq,abs_lt]
  unfold U at hy hy'
  constructor <;> linarith only [hy,hy',hyb,he,hε]

private theorem regular_of_pair {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : F → ℝ} {x : F} {B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (hc : ∀ y ∈ ball x (3*r), ContinuousAt U y)
    (hb : ∀ y ∈ ball x (3*r), ∀ v : F, ‖v‖ < r/16 →
      y+v ∈ ball x (3*r) → y-v ∈ ball x (3*r) →
        |U (y+v) + U (y-v) - 2 * U y| ≤ B*‖v‖^2) :
    ∀ z ∈ ball x (3*r), ∃ V, ∃ L : ℝ≥0, IsOpen V ∧ z ∈ V ∧ V ⊆ ball x (3*r) ∧
      DifferentiableOn ℝ U V ∧ LipschitzOnWith L (fderiv ℝ U) V := by
  intro z hz
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hz)
  let R := min (δ/4) (r/16)
  have hR : 0 < R := by positivity
  have hd' : R ≤ δ/4 := min_le_left _ _
  have hr' : R ≤ r/16 := min_le_right _ _
  let V := ball z (R/8)
  have hV : V ⊆ ball x (3*r) := (ball_subset_ball (by linarith : R/8 ≤ δ)).trans hd
  refine ⟨V,Real.toNNReal (3*B),isOpen_ball,mem_ball_self (by positivity),hV,?_⟩
  refine QuadraticBound.derivative_lipschitz (f := U) (V := V) hB hR ?_ (fun y hy =>
    hc y (hV hy)) ?_
  swap
  · intro u hu v hv
    rw [← dist_eq_norm]
    have h₁ : dist u z < R/8 := hu
    have h₂ : dist v z < R/8 := hv
    linarith only [dist_triangle_right u v z,h₁,h₂,hR]
  · intro u hu y hy v hv
    have h₁ : ‖u-z‖ < R/8 := by simpa only [V,mem_ball,dist_eq_norm] using hu
    have h₂ : ‖y-z‖ < 2*R := by
      have ht := dist_triangle y u z
      simp only [dist_eq_norm] at ht
      linarith only [ht,hy,h₁,hR]
    have hym : y ∈ ball x (3*r) := hd (by rw [mem_ball,dist_eq_norm]; linarith only [h₂,hd',hR])
    have hp : y+v ∈ ball x (3*r) := by
      apply hd
      rw [mem_ball,dist_eq_norm,add_sub_right_comm]
      linarith only [h₂,hd',hv,hR,norm_add_le (y-z) v]
    have hm : y-v ∈ ball x (3*r) := by
      apply hd
      rw [mem_ball,dist_eq_norm,sub_right_comm]
      linarith only [h₂,hd',hv,hR,norm_sub_le (y-z) v]
    exact hb y hym v (hv.trans_le hr') hp hm

private theorem compact_norm_bound {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    (g : X → F) {S : Set X} (hs : IsCompact S) (hg : ContinuousOn g S) :
    ∃ M : ℝ, ∀ y ∈ S, ‖g y‖ ≤ M :=
  hs.exists_bound_of_continuousOn hg

variable [FiniteDimensional ℂ E]

/-- For a nonempty family of smooth strict minorants, the upper second
difference bound alone implies local C¹,¹ regularity of the envelope. -/
theorem envelope_regular (hr : 0 < r) (hA : ContDiffOn ℝ ∞ A (ball x (4*r)))
    (hf : Candidate A H x r f)
    (hu : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ ball x (3*r), ∀ v : E, ‖v‖ < r/4 →
      envelope A H x r (y+v) + envelope A H x r (y-v) - 2 * envelope A H x r y ≤ C*‖v‖^2) :
    ∀ z ∈ ball x (3*r), ∃ V, ∃ L : ℝ≥0, IsOpen V ∧ z ∈ V ∧ V ⊆ ball x (3*r) ∧
      DifferentiableOn ℝ (envelope A H x r) V ∧
      LipschitzOnWith L (fderiv ℝ (envelope A H x r)) V := by
  obtain ⟨C,hC,hs⟩ := hu
  let _ : ProperSpace E := FiniteDimensional.proper ℂ E
  have hsub : closedBall x (7*r/2) ⊆ ball x (4*r) :=
    closedBall_subset_ball (by linarith)
  obtain ⟨M,hM'⟩ := compact_norm_bound (F := E →L[ℝ] E →L[ℝ] ℝ) A (isCompact_closedBall x (7*r/2))
    (hA.continuousOn.mono hsub)
  let K := max M 0
  have hK : 0 ≤ K := le_max_right _ _
  have hA' : ∀ y ∈ closedBall x (7*r/2), ‖A y‖ ≤ K := fun y hy => (hM' y hy).trans (le_max_left _ _)
  let B := 2*(10*C+10*K+1)
  have hB : 0 ≤ B := by positivity
  have hBC : C ≤ B := by unfold B; linarith only [hC,hK]
  refine regular_of_pair (x := x) (U := envelope A H x r) hr hB
    (fun _ hy => envelope_continuousAt hr hf hs hy) ?_
  intro y hym v hv hp hm
  exact abs_le.mpr ⟨PlaneTest.lower_pair hr hf hA' hK hC hs hym hv hp hm,
    (hs y hym v (by linarith only [hv,hr])).trans (mul_le_mul_of_nonneg_right hBC (sq_nonneg _))⟩

end ComplexFiberBundle.Geometry.Mabuchi.LocalRoof
end
