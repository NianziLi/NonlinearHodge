import NonlinearBKNMorphism.Examples.Subfibrations.Boxes
import NonlinearBKNMorphism.Geometry.Subfibrations.AnalyticGraph

/-!
# Local graph tests for regular analytic inequalities

A single shear makes all the finitely many gradients transverse to the
vertical axis. After shrinking to a box, each test is read from the
side of an analytic graph. The graphs extend across the endpoints of
a compact interval containing the horizontal projection of the box.
-/

open Set Filter Topology
noncomputable section
namespace NonlinearBKNMorphism.Subexamples.MultiSection

structure SignPatch (A : Set Plane) where
  box : OpenRect
  r : ℝ
  pos : 0 < r
  a : ℝ
  b : ℝ
  le : a ≤ b
  n : ℕ
  graph : Fin n → ℝ → ℝ
  analytic : ∀ i, AnalyticOnNhd ℝ (graph i) (Icc a b)
  inside : ∀ t, turn r t ∈ box.area → t.1 ∈ Icc a b
  test : ∀ x, turn r x ∈ box.area → ∀ y, turn r y ∈ box.area →
    SameSide graph x y → (turn r x ∈ A ↔ turn r y ∈ A)

theorem SignLocal.patch {A : Set Plane} {p : Plane} (h : SignLocal A p) :
    ∃ P : SignPatch A, p ∈ P.box.area := by
  obtain ⟨n,F,hF,W,hW,hread⟩ := h
  obtain ⟨r,hr,ht⟩ := choose_turn (fun i => fderiv ℝ (F i) p) (fun i => (hF i).2)
  let T := turn r
  let z := T.symm p
  have hz : T z = p := T.apply_symm_apply p
  have ha (i : Fin n) : AnalyticAt ℝ (F i ∘ T) z := by
    have hf : AnalyticAt ℝ (F i) (T z) := by rw [hz]; exact (hF i).1
    exact hf.comp (T.toContinuousLinearMap.analyticAt z)
  have hd (i : Fin n) : fderiv ℝ (F i ∘ T) z (0,1) ≠ 0 := by
    have hf : DifferentiableAt ℝ (F i) (T z) := by rw [hz]; exact (hF i).1.differentiableAt
    rw [fderiv_comp z hf T.toContinuousLinearMap.differentiableAt,hz]
    change fderiv ℝ (F i) p (fderiv ℝ T.toContinuousLinearMap z (0,1)) ≠ 0
    rw [T.toContinuousLinearMap.fderiv]
    exact ht i
  choose g hg V hv hside using fun i => analytic_local_graph (ha i) (hd i)
  have han : ∀ᶠ t in 𝓝 z.1, ∀ i, AnalyticAt ℝ (g i) t :=
    eventually_all.mpr fun i => (hg i).eventually_analyticAt
  obtain ⟨δ,hδ,hc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp han
  rw [Real.closedBall_eq_Icc] at hc
  have hs : Icc (z.1 - δ) (z.1 + δ) ∈ 𝓝 z.1 := by
    rw [← Real.closedBall_eq_Icc]
    exact Metric.closedBall_mem_nhds _ hδ
  have he : ∀ᶠ u in 𝓝 p, u ∈ W ∧ (T.symm u).1 ∈ Icc (z.1 - δ) (z.1 + δ) ∧
      ∀ i, T.symm u ∈ V i := by
    exact (show ∀ᶠ u in 𝓝 p, u ∈ W from hW).and
      (T.symm.continuous.continuousAt.eventually
        ((continuousAt_fst.eventually hs).and (eventually_all.mpr fun i => hv i)))
  obtain ⟨ρ,hρ,hh⟩ := Metric.mem_nhds_iff.mp he
  let B : OpenRect := ⟨p,ρ,hρ⟩
  have test (u : Plane) (hu : T u ∈ B.area) :
      T u ∈ W ∧ u.1 ∈ Icc (z.1 - δ) (z.1 + δ) ∧ ∀ i, u ∈ V i := by
    have hu' := hh hu
    dsimp only [mem_ofPred_eq] at hu'
    rwa [T.symm_apply_apply] at hu'
  refine ⟨⟨B,r,hr,_,_,le_trans (sub_le_self _ hδ.le) (le_add_of_nonneg_right hδ.le),
    n,g,fun i t h => hc h i,fun t ht => (test t ht).2.1,?_⟩,B.center_mem⟩
  intro x hx y hy hs
  apply hread _ (test x hx).1 _ (test y hy).1
  intro i
  exact hside i x ((test x hx).2.2 i) y ((test y hy).2.2 i) (hs.1 i) (hs.2 i)

end NonlinearBKNMorphism.Subexamples.MultiSection
