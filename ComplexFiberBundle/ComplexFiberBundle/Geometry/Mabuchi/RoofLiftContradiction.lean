import ComplexFiberBundle.Geometry.Mabuchi.RoofCandidateMaximum

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
namespace ComplexFiberBundle.Geometry.Mabuchi.LocalRoof

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E → E →L[ℝ] E →L[ℝ] ℝ} {H f g q : E → ℝ} {x z : E} {R r : ℝ}

/-- Paste a strict test across a sphere. Off the ball use the lowered
candidate. The boundary gap guarantees equality on a neighborhood of
each boundary point, and the downward shift pays for regularization. -/
theorem Candidate.paste_test (hg : Candidate A H x R g)
    (hq : ContDiff ℝ ∞ q) (hpos : ∀ y ∈ ball z r, Strict A q y ∧ q y ≤ H y)
    {δ : ℝ} (hδ : 0 < δ) (hbd : ∀ y ∈ sphere z r, q y + δ < g y - δ) :
    ∃ F, Candidate A H x R F ∧ ∀ y ∈ ball z r, q y ≤ F y := by
  classical
  let b := fun y => g y - δ
  let M := fun y => smoothMax δ (b y) (q y)
  let F := fun y => if y ∈ ball z r then M y else b y
  have hF (y : E) (hy : y ∈ ball x (4*R)) :
      ContDiffAt ℝ ∞ F y ∧ Strict A F y ∧ F y ≤ H y := by
    have hb : ContDiffAt ℝ ∞ b y := (hg.smoothAt hy).sub contDiffAt_const
    have hbs : Strict A b y := (hg.strict y hy).sub_const δ
    by_cases hi : y ∈ ball z r
    · have he : F =ᶠ[𝓝 y] M := by
        filter_upwards [isOpen_ball.mem_nhds hi] with w hw
        exact ite_eq_left hw
      refine ⟨(smoothMax_contDiffAt δ hb hq.contDiffAt).congr_of_eventuallyEq he,
        (hbs.regularized (hpos y hi).1 hb hq.contDiffAt hδ).congr he,?_⟩
      rw [he.self_of_nhds]
      exact (smoothMax_le hδ _ _).trans (max_le
        ((sub_add_cancel (g y) δ).le.trans (hg.le y hy)) (hpos y hi).2)
    have he : F =ᶠ[𝓝 y] b := by
      by_cases hc : y ∈ closedBall z r
      · have hs : y ∈ sphere z r := mem_sphere.mpr
          ((mem_closedBall.mp hc).antisymm (not_lt.mp (mt mem_ball.mpr hi)))
        have hm : M =ᶠ[𝓝 y] b := smoothMax_germ hδ hb.continuousAt
          hq.continuous.continuousAt (hbd y hs)
        filter_upwards [hm] with w hw
        by_cases h : w ∈ ball z r
        · exact (show F w = M w from ite_eq_left h).trans hw
        exact ite_eq_right h
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hc] with w hw
      exact ite_eq_right (fun h => hw (ball_subset_closedBall h))
    exact ⟨hb.congr_of_eventuallyEq he,hbs.congr he,
      he.self_of_nhds.le.trans ((sub_le_self _ hδ.le).trans (hg.le y hy))⟩
  refine ⟨F,⟨fun y hy => (hF y hy).1.contDiffWithinAt,fun y hy => (hF y hy).2.1,
    fun y hy => (hF y hy).2.2⟩,?_⟩
  intro y hy
  rw [show F y = M y from ite_eq_left hy]
  exact (le_max_right _ _).trans (smoothMax_bound hδ _ _).1

/-- A strictly positive polynomial test cannot lift the local envelope
inside the ball while staying below it on the sphere. -/
theorem no_lift [FiniteDimensional ℝ E] (hf : Candidate A H x R f)
    (hr : 0 < r) (hdom : closedBall z r ⊆ ball x (4*R)) (hq : ContDiff ℝ ∞ q)
    (hz : envelope A H x R z < q z)
    (hpos : ∀ y ∈ closedBall z r, Strict A q y ∧ q y < H y)
    (hbd : ∀ y ∈ sphere z r, q y < envelope A H x R y) : False := by
  have hs : sphere z r ⊆ ball x (4*R) := sphere_subset_closedBall.trans hdom
  have hK : IsCompact (sphere z r) := isCompact_sphere z r
  obtain ⟨g,hg,hgt⟩ := candidate_above_compact hf hK hs hq.continuous hbd
  have gap : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ sphere z r, q y + δ < g y - δ := by
    by_cases he : (sphere z r).Nonempty
    · have hc : ContinuousOn (fun y => g y - q y) (sphere z r) :=
        (hg.smooth.continuousOn.mono hs).sub hq.continuous.continuousOn
      obtain ⟨a,ha,hmin⟩ := hK.exists_isMinOn he hc
      refine ⟨(g a - q a)/3,div_pos (sub_pos.mpr (hgt a ha)) (by norm_num),?_⟩
      intro y hy
      have hle : g a - q a ≤ g y - q y := hmin hy
      linarith only [hle,hgt a ha]
    exact ⟨1,one_pos,fun y hy => (he ⟨y,hy⟩).elim⟩
  obtain ⟨δ,hδ,hgap⟩ := gap
  obtain ⟨F,hF,hm⟩ := hg.paste_test hq (fun y hy =>
    ⟨(hpos y (ball_subset_closedBall hy)).1,(hpos y (ball_subset_closedBall hy)).2.le⟩)
      hδ hgap
  exact hz.not_ge ((hm z (mem_ball_self hr)).trans
    (hF.le_envelope (hdom (mem_closedBall_self hr.le))))

end ComplexFiberBundle.Geometry.Mabuchi.LocalRoof
end
