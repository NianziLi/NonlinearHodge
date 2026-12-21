import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardExample
import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedRelative

/-!
# Failure of continuous selection on the compact family

The coefficients are evaluated in the actual affine charts of the
projective bundle. Continuity is tested only at the two marked points,
and no horizontal components are prescribed.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Classical
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled.Branch
open Twisted (inClass complexTwist coefficient modifiedPoint)
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 240000

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] (B : Branch S)

def param (s : S) (u : ℂ) (b : Bool) (x : Coord 2) : Twisted u :=
  Twisted.Dual.point u (x 0)
    (B.unitary (B.index s) s (B.in_chart s) u (x 0) (Twisted.Dual.rep b (x 1)))

/-- These are ordinary projective coordinates with the original elliptic lift. -/
theorem insert_param (s : S) (hs : s ∈ B.U B.o) (b : Bool) (x : Coord 2) :
    B.insert s (B.param s (B.twist s) b x) =
      B.atlas.project B.o s (x 0) (Twisted.Dual.rep b (x 1)) := by
  unfold insert param
  rw [B.fiber_point (B.index s) s _ (B.twist s) rfl _ (Twisted.Dual.rep_ne _ _)]
  rw [index,ite_eq_left hs]

def continuousInCharts (om : ∀ s, Forms 2 (Twisted (B.twist s))) : Prop :=
  ∀ b, ContinuousAt (fun p : S × Coord 2 =>
    coefficient (om p.1) (B.param p.1 (B.twist p.1) b) p.2) (B.o,0)

def onArc (om : ∀ s, Forms 2 (Twisted (B.twist s))) (r : ℂ) :
    Forms 2 (Twisted (complexTwist r)) :=
  if h : B.twist (B.arc r) = complexTwist r then
    cast (congrArg (fun u => Forms 2 (Twisted u)) h) (om (B.arc r))
  else fun _ _ => 0

omit [T2Space S] in
theorem onArc_read (om : ∀ s, Forms 2 (Twisted (B.twist s))) (r : ℂ)
    (h : B.twist (B.arc r) = complexTwist r) (P : ∀ u, Forms 2 (Twisted u) → Prop)
    (hp : P (B.twist (B.arc r)) (om (B.arc r))) : P (complexTwist r) (B.onArc om r) := by
  rw [onArc,dite_eq_left h]
  exact (show ∀ w (e : B.twist (B.arc r) = w),
    P w (cast (congrArg (fun u => Forms 2 (Twisted u)) e) (om (B.arc r))) from
      fun w e => by subst w; exact hp) _ h

theorem param_onArc :
    ∀ᶠ r : ℂ in 𝓝 0, ∀ b, B.param (B.arc r) (complexTwist r) b =
      if b then Twisted.localQ r else Twisted.localP r := by
  filter_upwards [B.near_twist,B.arc_inv,B.along_modified] with r ht hr h
  intro b
  have eq := (B.fiber_bijective (B.index (B.arc r)) (B.arc r) (B.in_chart _) _ ht.symm).1
  funext x
  apply eq
  change B.along r _ = B.along r _
  have hs := B.fiber_point (B.index (B.arc r)) (B.arc r) (B.in_chart _)
    (complexTwist r) ht.symm (x 0) (Twisted.Dual.rep_ne b (x 1))
  have h' := h (x 0) (Twisted.Dual.rep b (x 1)) (Twisted.Dual.rep_ne b (x 1))
  rw [← show B.index (B.arc r) = B.o from ite_eq_left hr.1] at h'
  cases b <;> exact hs.trans h'.symm

theorem continuous_onArc (om : ∀ s, Forms 2 (Twisted (B.twist s)))
    (h : B.continuousInCharts om) : Twisted.RelativeContinuous (B.onArc om) := by
  let g : ℂ × Coord 2 → S × Coord 2 := fun p => (B.arc p.1,p.2)
  have hg : ContinuousAt g (0,0) := (B.arc_hol.continuousAt.comp
    (f := Prod.fst) continuousAt_fst).prodMk_nhds continuousAt_snd
  have he : g (0,0) = (B.o,0) := Prod.ext B.arc_zero rfl
  have aux (b : Bool) : ContinuousAt (fun p : ℂ × Coord 2 =>
      coefficient (B.onArc om p.1) (if b then Twisted.localQ p.1 else Twisted.localP p.1) p.2)
      (0,0) := by
    have hc := h b
    rw [← he] at hc
    apply (hc.comp hg).congr_of_eventuallyEq
    have ht : Tendsto (@Prod.fst ℂ (Coord 2)) (𝓝 (0,0)) (𝓝 0) := continuousAt_fst
    filter_upwards [ht.eventually B.near_twist,ht.eventually B.param_onArc] with p hp hq
    rw [← hq b]
    exact B.onArc_read om p.1 hp (fun u m =>
      coefficient m (B.param (B.arc p.1) u b) p.2 =
      coefficient (om (B.arc p.1)) (B.param (B.arc p.1) (B.twist (B.arc p.1)) b) p.2) rfl
  exact ⟨aux false,aux true⟩

theorem no_continuous_metrics (om : ∀ s, Forms 2 (Twisted (B.twist s)))
    (hc : ∀ᶠ s in 𝓝 B.o, inClass (B.twist s) (om s))
    (h : B.continuousInCharts om) : False := by
  have ht : Tendsto B.arc (𝓝 0) (𝓝 B.o) := by
    rw [← B.arc_zero]
    exact B.arc_hol.continuousAt
  refine Twisted.relative_obstruction (B.onArc om) ?_ (B.continuous_onArc om h)
  filter_upwards [B.near_twist,ht.eventually hc] with r hr hm
  exact B.onArc_read om r hr inClass hm

/-- The same compact submersion refutes continuous choice and the existence
of a smooth relative form. -/
theorem counterexample_no_choice :
    ∃ B : Branch Branched.Curve,
      CompactSpace B.atlas.Projective ∧ ConnectedSpace B.atlas.Projective ∧
      B.PolarizedFamily ∧
      (¬ ∃ om : ∀ s, Forms 2 (Twisted (B.twist s)),
        (∀ᶠ s in 𝓝 B.o, inClass (B.twist s) (om s)) ∧ B.continuousInCharts om) ∧
      ¬ ∃ Ω : Subfibrations.TwoForm ((ℂ × ℂ) × ℂ) B.atlas.Projective,
        Subfibrations.SmoothTwo Ω ∧ ∀ᶠ s in 𝓝 B.o,
          inClass (B.twist s) (B.restrictForm Ω s) := by
  obtain ⟨D,hx,hy,hp,hn⟩ := counterexample
  refine ⟨D,hx,hy,hp,?_,hn⟩
  rintro ⟨om,hc,h⟩
  exact D.no_continuous_metrics om hc h

end NonlinearBKNMorphism.Polarized.Jumping.Ruled.Branch
