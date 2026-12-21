import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalScalarSchedule
import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalSummableCorrection

/-! # Iterating the vertical Beltrami correction

One sequence starting from the given integrable tensor achieves decay
in every order on a fixed interior ball.  The base variables participate
in all derivative estimates.
-/

noncomputable section
open Set Metric Filter
open scoped ContDiff Topology

namespace NzLean.HolomorphicConnections.RealBundleTransport.Beltrami

theorem verticalBeltramiIteration {n m : ℕ} {U : Set (TotalModel n m)}
    {J : Field n m} {p : TotalModel n m} (ho : IsOpen U) (hp : p ∈ U)
    (hJ : ContDiffOn ℝ ∞ J U) (hs : ∀ q ∈ U, ∀ v, J q (J q v) = -v)
    (hn : ∀ q ∈ U, ∀ v w, verticalNijenhuis J q v w = 0) :
    ∃ (c : FiberEquiv m) (r : ℝ) (K : ℕ → Field n m) (u : ℕ → TotalModel n m → Coord m)
      (e : ℕ → OpenPartialHomeomorph (TotalModel n m) (TotalModel n m))
      (C : ℕ → ℝ) (D : ℝ) (P h a H : ℕ → ℝ), 0 < r ∧
      (∀ x : TotalModel n m, ‖x‖ ≤ 1 → p + r • act c.symm x ∈ U) ∧
      K 0 = (fun x => rotate c J (act c p + r • x)) ∧
      Iteration C D P h a H K u e ∧ Summable h ∧
      (∀ i, ∀ x ∈ closedBall (0:TotalModel n m) (radius i),
        JetAt 1 (h i^6) (coeff (K i)) x) ∧
      ∀ l : ℕ, ∀ᶠ i in atTop, ∀ x : TotalModel n m, ‖x‖ ≤ 3/8 → JetAt l (h i) (u i) x := by
  obtain ⟨C,hC,A⟩ := verticalTameStep
  obtain ⟨D,P,hD,hP,op⟩ := A n m
  obtain ⟨h,a,H,sch,hc⟩ := verticalScalarIteration C hC m D P hD hP
  obtain ⟨c,r,K,u,e,hr,sub,hK,v⟩ :=
    iterate_normalized (n := n) (m := m) op sch hP ho hp hJ hs hn
  refine ⟨c,r,K,u,e,C,D,P,h,a,H,hr,sub,hK,v,sch.sum,?_,v.correction_estimate hc⟩
  intro i x hx
  rw [← sch.low]
  exact (v.ready i).low x hx

end NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
