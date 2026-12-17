import ComplexFiberBundle.Topology.Surfaces.SurfaceSignedPolygon

noncomputable section
open Set Metric
open scoped unitInterval Classical
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- Exponential collar coordinates for a positively parametrized side. -/
def seamPoint (θ : ℝ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * ((θ z.re : ℂ) + Complex.I * z.im))

private lemma seamPoint_eq (θ : ℝ → ℝ) (z : ℂ) :
    seamPoint θ z = (Real.exp (-z.im) : ℂ) * (Circle.exp (θ z.re) : ℂ) := by
  rw [seamPoint, Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_add,
    mul_add, ← mul_assoc Complex.I Complex.I, Complex.I_mul_I]
  congr 1
  push_cast
  ring

namespace SignedPolygon
variable {n : ℕ} (w : SignedPolygon n)

/-- The quotient projection on the disk, extended by the center off the disk. -/
def project (z : ℂ) : w.realization :=
  if hz : z ∈ closedBall (0 : ℂ) 1 then Quotient.mk _ (⟨z,hz⟩ : RoundDisk)
  else Quotient.mk _ (⟨0,mem_closedBall_self zero_le_one⟩ : RoundDisk)

lemma project_val (z : RoundDisk) : w.project z.val = Quotient.mk _ z := by
  rw [project,dite_eq_left z.property]

lemma project_continuous : ContinuousOn w.project (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (closedBall (0:ℂ) 1).domRestrict w.project =
      (Quotient.mk (Relation.EqvGen.setoid w.wordStep)) := funext w.project_val
  rw [h]
  exact continuous_quotient_mk'

private lemma project_preserves (P : ℂ → Prop)
    (hP : ∀ i t, P (w.arc i (turn (w.sign i) t)).val →
      P (w.arc (w.mate i) (turn (w.sign (w.mate i)) t)).val)
    {x y : ℂ} (hx : x ∈ closedBall 0 1) (hy : y ∈ closedBall 0 1)
    (e : w.project x = w.project y) (h : P x) : P y := by
  have hp (a b : RoundDisk) (hab : Relation.EqvGen w.wordStep a b) :
      P a.val ↔ P b.val := by
    induction hab with
    | rel a b hab =>
      obtain ⟨i,t,rfl,rfl⟩ := hab
      exact ⟨hP i t,by simpa only [w.twice i] using hP (w.mate i) t⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ha hb => exact ha.trans hb
  simp only [project,dite_eq_left hx,dite_eq_left hy] at e
  exact (hp ⟨x,hx⟩ ⟨y,hy⟩ (Quotient.exact e)).mp h

private lemma norm_arc (i : Fin n) (t : I) : ‖(w.arc i t).val‖ = 1 := by
  simpa only [mem_sphere,dist_zero_right] using w.pieces.on_circle i t

theorem inside : ContinuousOn w.project (ball 0 1) ∧ InjOn w.project (ball 0 1) := by
  refine ⟨w.project_continuous.mono ball_subset_closedBall,?_⟩
  intro x hx y hy e
  refine w.project_preserves (fun z => x = z) ?_
    (ball_subset_closedBall hx) (ball_subset_closedBall hy) e rfl
  intro i t h
  have hn : ‖x‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hx
  exact (hn.ne ((congrArg norm h).trans (w.norm_arc _ _))).elim

private lemma matched (i : Fin n) (he : w.sign i = w.sign (w.mate i)) (s : I) :
    w.project (w.arc i s).val = w.project (w.arc (w.mate i) s).val := by
  rw [project_val,project_val]
  apply Quotient.sound
  exact Relation.EqvGen.rel _ _ ((w.wordStep_iff _ _).mpr ⟨i,s,rfl,by rw [ite_eq_left he]⟩)

private lemma arc_unique {i j : Fin n} {s t : I} (hs : s.val ∈ Ioo (0:ℝ) 1)
    (h : (w.arc i s).val = (w.arc j t).val) : i = j ∧ s = t := by
  have hij := w.pieces.separate i j s t hs h
  subst j
  exact ⟨rfl,w.pieces.injective i h⟩

/-- No chain of identifications through vertices meets an interior side point. -/
private lemma boundary_unique (i : Fin n) (he : w.sign i = w.sign (w.mate i))
    (s t : I) (hs : s.val ∈ Ioo (0:ℝ) 1)
    (e : w.project (w.arc i s).val = w.project (w.arc i t).val) : s = t := by
  let P (z : ℂ) := (w.arc i s).val = z ∨ (w.arc (w.mate i) s).val = z
  have hp (j : Fin n) (u : I) (h : P (w.arc j (turn (w.sign j) u)).val) :
      P (w.arc (w.mate j) (turn (w.sign (w.mate j)) u)).val := by
    rcases h with h|h
    · obtain ⟨rfl,hs'⟩ := w.arc_unique hs h
      exact Or.inr (by rw [hs',he])
    · obtain ⟨rfl,hs'⟩ := w.arc_unique hs h
      exact Or.inl (by rw [w.twice i,hs',he])
  rcases w.project_preserves P hp (w.arc i s).property (w.arc i t).property e
      (Or.inl rfl) with h|h
  · exact (w.arc_unique hs h).2
  · exact (w.arc_unique hs h).2

private def seamTime (x : ℝ) : I := projIcc 0 1 zero_le_one x

private lemma seamTime_val {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : (seamTime x).val = x := by
  unfold seamTime
  rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx)]

private def collar (i : Fin n) (z : ℂ) : ℂ :=
  (Real.exp (-|z.im|) : ℂ) * (w.arc i (seamTime z.re)).val

private lemma collar_norm (i : Fin n) (z : ℂ) :
    ‖w.collar i z‖ = Real.exp (-|z.im|) := by
  rw [collar,norm_mul,w.norm_arc,mul_one,Complex.norm_of_nonneg (Real.exp_pos _).le]

private lemma collar_closed (i : Fin n) (z : ℂ) : w.collar i z ∈ closedBall 0 1 := by
  rw [mem_closedBall,dist_zero_right,w.collar_norm,Real.exp_le_one_iff]
  exact neg_nonpos.mpr (abs_nonneg _)

private lemma collar_continuous (i : Fin n) :
    Continuous (fun z => w.project (w.collar i z)) := by
  have ht : Continuous seamTime := continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1))
  have hc : Continuous (w.collar i) := by
    unfold collar
    exact (show Continuous (fun z : ℂ => (Real.exp (-|z.im|) : ℂ)) from by fun_prop).mul
      ((w.pieces.continuous i).comp (ht.comp Complex.continuous_re))
  exact w.project_continuous.comp_continuous hc (w.collar_closed i)

private lemma collar_zero (i : Fin n) {z : ℂ} (hz : z.im = 0) :
    w.collar i z = (w.arc i (seamTime z.re)).val := by
  simp [collar,hz]

private def stripSide (i : Fin n) (z : ℂ) := if 0 ≤ z.im then i else w.mate i

private def stripMap (i : Fin n) (z : ℂ) := w.project (w.collar (w.stripSide i z) z)

private lemma stripMap_continuous (i : Fin n) (he : w.sign i = w.sign (w.mate i)) :
    Continuous (w.stripMap i) := by
  have hh : w.stripMap i = fun z : ℂ =>
      if 0 ≤ z.im then w.project (w.collar i z) else w.project (w.collar (w.mate i) z) := by
    funext z
    unfold stripMap stripSide
    split <;> rfl
  rw [hh]
  refine (w.collar_continuous i).if_le (w.collar_continuous (w.mate i))
    continuous_const Complex.continuous_im ?_
  intro z hz
  rw [w.collar_zero i hz.symm,w.collar_zero (w.mate i) hz.symm]
  exact w.matched i he _

private lemma stripSide_unique (i : Fin n) {x y : ℂ} (h : w.stripSide i x = w.stripSide i y)
    (ha : |x.im| = |y.im|) : x.im = y.im := by
  unfold stripSide at h
  by_cases hx : 0 ≤ x.im <;> by_cases hy : 0 ≤ y.im <;> simp only [hx,hy,ite_true,ite_false] at h
  · rwa [abs_of_nonneg hx,abs_of_nonneg hy] at ha
  · exact (w.distinct i h.symm).elim
  · exact (w.distinct i h).elim
  · rwa [abs_of_neg (lt_of_not_ge hx),abs_of_neg (lt_of_not_ge hy),neg_inj] at ha

private lemma stripMap_inj (i : Fin n) (he : w.sign i = w.sign (w.mate i)) :
    InjOn (w.stripMap i) {z : ℂ | z.re ∈ Ioo (0:ℝ) 1} := by
  intro x hx y hy e
  change x.re ∈ Ioo (0:ℝ) 1 at hx
  change y.re ∈ Ioo (0:ℝ) 1 at hy
  let j := w.stripSide i x
  let k := w.stripSide i y
  change w.project (w.collar j x) = w.project (w.collar k y) at e
  have ha : ‖w.collar j x‖ = ‖w.collar k y‖ := by
    refine w.project_preserves (fun a => ‖w.collar j x‖ = ‖a‖) ?_
      (w.collar_closed j x) (w.collar_closed k y) e rfl
    intro l t hl
    exact hl.trans ((w.norm_arc _ _).trans (w.norm_arc _ _).symm)
  rw [w.collar_norm,w.collar_norm,Real.exp_eq_exp,neg_inj] at ha
  have hs : (seamTime x.re).val ∈ Ioo (0:ℝ) 1 := by rwa [seamTime_val hx]
  have ht (h : seamTime x.re = seamTime y.re) : x.re = y.re :=
    (seamTime_val hx).symm.trans ((congrArg Subtype.val h).trans (seamTime_val hy))
  by_cases hz : x.im = 0
  · have hz' : y.im = 0 := abs_eq_zero.mp (ha.symm.trans (by rw [hz,abs_zero]))
    have hj : j = i := ite_eq_left hz.ge
    have hk : k = i := ite_eq_left hz'.ge
    rw [hj,hk,w.collar_zero i hz,w.collar_zero i hz'] at e
    exact Complex.ext (ht (w.boundary_unique i he _ _ hs e)) (hz.trans hz'.symm)
  · have h₁ : w.collar j x ∈ ball 0 1 := by
      rw [mem_ball,dist_zero_right,w.collar_norm,Real.exp_lt_one_iff]
      exact neg_lt_zero.mpr (abs_pos.mpr hz)
    have h₂ : w.collar k y ∈ ball 0 1 := by
      rw [mem_ball,dist_zero_right,w.collar_norm,← ha,Real.exp_lt_one_iff]
      exact neg_lt_zero.mpr (abs_pos.mpr hz)
    have hxy := w.inside.2 h₁ h₂ e
    unfold collar at hxy
    rw [ha] at hxy
    have hn : (Real.exp (-|y.im|) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    obtain ⟨hjk,hst⟩ := w.arc_unique hs (mul_left_cancel₀ hn hxy)
    exact Complex.ext (ht hst) (w.stripSide_unique i hjk ha)

private lemma side_angle (i : Fin n) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 1) ∧ StrictMonoOn θ (Icc 0 1) ∧
      ∀ x : ℝ, (Circle.exp (θ x) : ℂ) = (w.arc i (seamTime x)).val := by
  obtain ⟨θ,hc,hm,ha⟩ := w.pieces.positive i
  have ht : Continuous seamTime := continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1))
  refine ⟨θ ∘ seamTime,(hc.comp ht).continuousOn,?_,fun x => ha (seamTime x)⟩
  intro x hx y hy hxy
  exact hm (strictMonoOn_projIcc zero_le_one hx hy hxy)

/-- With equal signs both arcs run counterclockwise with the same parameter.
The two exponential collars give a single injective chart on the open strip. -/
theorem strip_seam (i : Fin n) (he : w.sign i = w.sign (w.mate i)) :
    let U := {z : ℂ | z.re ∈ Ioo (0:ℝ) 1}
    ∃ (H : ℂ → w.realization) (θ φ : ℝ → ℝ),
      ContinuousOn H U ∧ InjOn H U ∧
      ContinuousOn θ (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧
      StrictMonoOn θ (Icc 0 1) ∧ StrictMonoOn φ (Icc 0 1) ∧
      (∀ z ∈ U, 0 < z.im → H z = w.project (seamPoint θ z)) ∧
      (∀ z ∈ U, z.im < 0 → H z = w.project (seamPoint φ (star z))) := by
  obtain ⟨θ,hθ,hm,h₁⟩ := w.side_angle i
  obtain ⟨φ,hφ,hn,h₂⟩ := w.side_angle (w.mate i)
  refine ⟨w.stripMap i,θ,φ,(w.stripMap_continuous i he).continuousOn,
    w.stripMap_inj i he,hθ,hφ,hm,hn,?_,?_⟩
  · intro z _ hz
    simp only [stripMap,stripSide,ite_eq_left hz.le,collar,seamPoint_eq,abs_of_pos hz,h₁]
  · intro z _ hz
    simp only [stripMap,stripSide,ite_eq_right hz.not_ge,collar,seamPoint_eq,abs_of_neg hz,
      Complex.star_def,Complex.conj_re,Complex.conj_im,h₂]

end SignedPolygon
end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
