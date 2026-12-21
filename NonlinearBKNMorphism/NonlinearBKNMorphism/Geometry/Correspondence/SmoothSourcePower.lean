import NonlinearBKNMorphism.Geometry.Correspondence.SourcePower

/-!
# Smooth coefficients of the complementary power

The volume weight and the entries of the inverse have the full
regularity of the fundamental matrix on its nonsingular locus. In
particular the columns used in fiber integration are smooth even if
the pointwise choice of unitary frames is discontinuous.
-/

open scoped Manifold ContDiff

namespace NonlinearBKNMorphism.Bochner.KahlerMatrix
noncomputable section

open private detMap from NonlinearBKNMorphism.Analysis.Bochner.KahlerBalance

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : WithTop ℕ∞} {x : E} {A : E → Matrix ι ι ℝ}
  (ha : ∀ i j, ContDiffAt ℝ n (fun y => A y i j) x) (hn : (A x).det ≠ 0)

include ha in
theorem contDiffAt_det : ContDiffAt ℝ n (fun y => (A y).det) x :=
  (detMap (ι := ι)).contDiffAt.comp x
    (show ContDiffAt ℝ n (fun y i j => A y i j) x from
      contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (ha i))

include ha hn in
theorem contDiffAt_inv (i j : ι) : ContDiffAt ℝ n (fun y => (A y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((contDiffAt_det ha).inv hn).mul
  apply contDiffAt_det
  intro k l
  by_cases h : k = j
  · simp only [Matrix.updateRow_apply, h, ite_true]
    exact contDiffAt_const
  · simp [Matrix.updateRow_apply, h]
    exact ha k l

include ha hn in
theorem contDiffAt_root : ContDiffAt ℝ n (root A) x := by
  have hd := contDiffAt_det ha
  have habs : ContDiffAt ℝ n (fun y => |(A y).det|) x := by
    rcases lt_or_gt_of_ne hn with h|h
    · apply hd.neg.congr_of_eventuallyEq
      filter_upwards [hd.continuousAt.preimage_mem_nhds (gt_mem_nhds h)] with y hy
      exact abs_of_neg hy
    · apply hd.congr_of_eventuallyEq
      filter_upwards [hd.continuousAt.preimage_mem_nhds (lt_mem_nhds h)] with y hy
      exact abs_of_pos hy
  exact habs.sqrt (abs_pos.mpr hn).ne'

include ha hn in
theorem contDiffAt_weighted (c : ℝ) (i l : ι) :
    ContDiffAt ℝ n (weighted A c i l) x :=
  contDiffAt_const.mul ((contDiffAt_root ha hn).mul (contDiffAt_inv ha hn i l))

end
end NonlinearBKNMorphism.Bochner.KahlerMatrix

open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42

namespace NonlinearBKNMorphism.Graphs.SourcePower
noncomputable section

open Coupling.Global Sections SmoothMorphism Bochner
universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  (H : RealConnection B V P.f) (g₁ : FiberwiseKahlerMetric P)
  (h : (x : X) → Hermitian _ ((inducedJ P H).J x))
  {d : ℕ} (b : Module.Basis (Fin d) ℝ (B × V))
  (c : OpenPartialHomeomorph X (B × V))
  (cf : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ c c.source)
  (ci : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ c.symm c.target)

local notation "T" => B × V
local notation "N" => sourceDim B V

include ci in
theorem skew_smooth_all (hΩ : Regular H h) (y : T) (hy : y ∈ c.target) (i j : Fin d) :
    ContDiffAt ℝ ∞ (fun z => skew H h b c z i j) y := by
  obtain ⟨Ω,hΩ,he⟩ := hΩ
  have h₁ := (regularity_plot hΩ c.open_target ci).1.contDiffAt (c.open_target.mem_nhds hy)
  have q := (ContinuousAlternatingMap.apply ℝ T ℝ ![b i,b j]).contDiff.contDiffAt.comp y h₁
  apply q.neg.congr_of_eventuallyEq
  filter_upwards with z
  change -(h (c.symm z)).fundamentalForm _ _ = -(plot Ω c.symm z ![b i,b j])
  rw [he, plot_eval]

include cf ci g₁ in
theorem column_smooth_all (hΩ : Regular H h) (i j : Fin d) (y : T) (hy : y ∈ c.target) :
    ContDiffAt ℝ ∞ (column H h b c i j) y :=
  KahlerMatrix.contDiffAt_weighted (skew_smooth_all H h b c ci hΩ y hy)
    (nonsingular H g₁ h b c cf ci y hy) _ i j

include cf ci in
theorem powerComponent_smooth_all (hn : 0 < N) (hΩ : Regular H h)
    (i j : Fin d) (y : T) (hy : y ∈ c.target) :
    ContDiffAt ℝ ∞ (powerComponent H g₁ h b c i j) y := by
  have hd := column_smooth_all H g₁ h b c cf ci hΩ i j y hy
  apply (hd.div_const (N : ℝ)).congr_of_eventuallyEq
  filter_upwards [c.open_target.mem_nhds hy] with z hz
  rw [column_eq_power H g₁ h b c cf ci hn z hz i j]
  field_simp

end
end NonlinearBKNMorphism.Graphs.SourcePower
