import ComplexFiberBundle.Geometry.HodgeVariation.VerticalSup
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff Classical
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.HodgeVariation.VerticalSlice
set_option maxHeartbeats 2400000

variable {n : ℕ} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {K : Set ℂ} [CompactSpace K] {W : Set (Coord n)}

/-- Successive derivatives in the curve coordinate, with no requirement
on the other parameter away from the indicated germ. -/
def curveJet {T : Type} (g : ℂ × T → Z) : ℕ → ℂ × T → Z
  | 0 => g
  | k+1 => fun p => deriv (fun z => curveJet g k (z,p.2)) p.1

theorem curveJet_eq {T S : Type} {g : ℂ × T → Z} {f : ℂ × S → Z}
    {u : T} {v : S} {z : ℂ} (he : ∀ᶠ w in 𝓝 z, g (w,u) = f (w,v))
    (k : ℕ) : curveJet g k (z,u) = curveJet f k (z,v) := by
  induction k generalizing z with
  | zero => exact he.self_of_nhds
  | succ k ih =>
    simp only [curveJet]
    have h : (fun w => curveJet g k (w,u)) =ᶠ[𝓝 z] fun w => curveJet f k (w,v) :=
      he.eventually_nhds.mono fun w hw => ih hw
    exact h.deriv_eq

variable [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z] [CompleteSpace Z]

theorem curveJet_diff {g : ℂ × Coord n → Z} {p : ℂ × Coord n}
    (hg : ∀ᶠ y in 𝓝 p, DifferentiableAt ℂ g y) (k : ℕ) :
    DifferentiableAt ℂ (curveJet g k) p := by
  induction k generalizing p with
  | zero => exact hg.self_of_nhds
  | succ k ih =>
    have h : ∀ᶠ y in 𝓝 p, DifferentiableAt ℂ (curveJet g k) y :=
      hg.eventually_nhds.mono fun _ hy => ih hy
    have d : DifferentiableAt ℂ (fderiv ℂ (curveJet g k)) p := differentiableAt_jacobian h
    apply (d.clm_apply (differentiableAt_const ((1,0) : ℂ × Coord n))).congr_of_eventuallyEq
    filter_upwards [h] with y hy
    have e : HasDerivAt (fun z => (z,y.2)) (1,0) y.1 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    exact (hy.hasFDerivAt.comp_hasDerivAt (f := fun z => (z,y.2)) y.1 e).deriv

/-- A single compact disc works for every order. In particular, no
compatibility or extension beyond the given joint germs is postulated. -/
theorem jointAt_patch {T : Parameter} {f : Loc T → Z} {z : ℂ} {t : T.Pts}
    (hf : jointAt (D := T) f (z,t)) {W : Set (Loc T)}
    (hW : ∀ᶠ p in 𝓝 (z,t), p ∈ W) :
    ∃ r : ℝ, 0 < r ∧
      (∀ᶠ y in 𝓝 t, ∀ w : ↥(closedBall z r), (w.val,y) ∈ W) ∧
      let _ : CompactSpace ↥(closedBall z r) :=
        isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      ∀ k : ℕ, ∃ a : T.Pts → C(↥(closedBall z r),Z), ParamAt T a t ∧
        ∀ᶠ y in 𝓝 t, ∀ w : ↥(closedBall z r), a y w = curveJet f k (w.val,y) := by
  obtain ⟨g,dg,eg⟩ := hf
  obtain ⟨r₁,h₁,dr⟩ := Metric.mem_nhds_iff.mp dg
  obtain ⟨r₂,h₂,er⟩ := Metric.mem_nhds_iff.mp (eg.and hW)
  let r := min r₁ r₂ / 2
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : r < r₁ := (half_lt_self (lt_min h₁ h₂)).trans_le (min_le_left _ _)
  have hr₂ : r < r₂ := (half_lt_self (lt_min h₁ h₂)).trans_le (min_le_right _ _)
  refine ⟨r,hr,?_,?_⟩
  · filter_upwards [ball_mem_nhds t hr] with y hy
    intro w
    have h : (w.val,y) ∈ ball (z,t) r₂ := by
      rw [mem_ball,Prod.dist_eq]
      exact max_lt ((mem_closedBall.mp w.property).trans_lt hr₂) ((mem_ball.mp hy).trans hr₂)
    exact (er h).2
  intro inst k
  have hd (w : ↥(closedBall z r)) (s : Coord T.dim) (hs : s ∈ ball t.val r) :
      ∀ᶠ p in 𝓝 (w.val,s), DifferentiableAt ℂ (curveJet g k) p := by
    have hm : (w.val,s) ∈ ball (z,t.val) r₁ := by
      rw [mem_ball,Prod.dist_eq]
      exact max_lt ((mem_closedBall.mp w.property).trans_lt hr₁) ((mem_ball.mp hs).trans hr₁)
    exact (isOpen_ball.eventually_mem hm).mono fun y hy =>
      curveJet_diff ((isOpen_ball.eventually_mem hy).mono fun _ ht => dr ht) k
  obtain ⟨u,hu⟩ := sup_patch (K := closedBall z r) (curveJet g k)
    (W := ball t.val r) isOpen_ball hd
  refine ⟨fun y => u y.val,⟨u,?_,Eventually.of_forall fun _ => rfl⟩,?_⟩
  · exact (isOpen_ball.eventually_mem (mem_ball_self hr)).mono fun y hy => (hu y hy).1
  · have ct : ContinuousAt (fun p : T.Pts => p.val) t := continuous_subtype_val.continuousAt
    filter_upwards [ct.eventually (ball_mem_nhds t.val hr),ball_mem_nhds t hr] with y hy hy'
    intro w
    refine ((hu _ hy).2 w).trans (curveJet_eq ?_ k)
    have hw : w.val ∈ ball z r₂ := mem_ball.mpr ((mem_closedBall.mp w.property).trans_lt hr₂)
    filter_upwards [isOpen_ball.mem_nhds hw] with a ha
    have h : (a,y) ∈ ball (z,t) r₂ := by
      rw [mem_ball,Prod.dist_eq]
      exact max_lt (mem_ball.mp ha) ((mem_ball.mp hy').trans hr₂)
    exact (er h).1.symm

end ComplexFiberBundle.Geometry.HodgeVariation.VerticalSlice
