import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalCoordinateLimit
import NonlinearBKNMorphism.Geometry.ParallelTransport.FiberSmoothSeries

/-! # Local complex coordinates for a smooth integrable family

The change of coordinates respects the base, has a smooth inverse and
intertwines the given vertical complex structure with multiplication by i.
Both the original real regularity and that of the resulting map concern
all variables together.
-/

noncomputable section
open Set Metric Filter
open scoped ContDiff Topology

namespace NzLean.HolomorphicConnections.RealBundleTransport.Beltrami

set_option maxHeartbeats 2400000

theorem verticalComplexCoordinates {n m : ℕ} {U : Set (TotalModel n m)}
    {J : Field n m} {p : TotalModel n m} (ho : IsOpen U) (hp : p ∈ U)
    (hJ : ContDiffOn ℝ ∞ J U) (hs : ∀ q ∈ U, ∀ v, J q (J q v) = -v)
    (hn : ∀ q ∈ U, ∀ v w, verticalNijenhuis J q v w = 0) :
    ∃ e : OpenPartialHomeomorph (TotalModel n m) (TotalModel n m), p ∈ e.source ∧
      e.source ⊆ U ∧ ∀ x ∈ e.source, (e x).1 = x.1 ∧ ContDiffAt ℝ ∞ e x ∧
        ContDiffAt ℝ ∞ e.symm (e x) ∧ ∀ w : Coord m,
        fderiv ℝ e x (0,J x w) = (0,Complex.I • (fderiv ℝ e x (0,w)).2) := by
  obtain ⟨c,r,K,u,e,C,D,P,h,a,H,hr,_,hK,v,sm,_,hj⟩ :=
    verticalBeltramiIteration ho hp hJ hs hn
  have hg (i) : ContDiff ℝ ∞ (moves u i) :=
    (ContinuousLinearMap.inr ℝ (Coord n) (Coord m)).contDiff.comp (v.step i).smooth
  have hb (k : ℕ) : ∀ᶠ i in atTop, ∀ y : TotalModel n m, ‖y‖ ≤ 3/8 →
      FiberSmoothing.Jet (moves u i) y k (h i) := by
    filter_upwards [hj k] with i hi y hy j hji
    exact (jet_post_linear (x := y) (v.step i).smooth.contDiffAt
      (norm_inr (Coord n) (Coord m)) j).trans (hi y hy j hji)
  obtain ⟨F,hf,hl⟩ := FiberSmoothing.fiberSmoothSeries h v.schedule.pos sm
    (moves u) (orbit u) hg rfl (orbit_succ _) v.orbit_inner hb
  refine normalized_to_local c hr ho hp hf ?_
  intro x hx
  rw [← hK]
  exact v.limit_solves (hx.le.trans (by norm_num)) (hl x hx).1 (hl x hx).2

end NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
