import NonlinearBKNMorphism.Cohomology.Transgression.LocalizedDerivative

/-!
# Exterior differentiation commutes with fiber integration

All localized derivatives are transferred to a common chart before
summing. The derivative of the partition sum vanishes. The proof uses
the absolute determinant in the integral change of variables and the
signed determinant on the alternating forms.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SubmersionAtlas

open MeasureTheory Filter Set Coupling.Global
open scoped Topology ContDiff Manifold

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [TopologicalSpace S]
    [MeasurableSpace B] [MeasurableSpace V] [MeasurableSpace X]
    {μ : Measure X} {τ : Measure B} {ν : Measure V} {f : X → S}
    {q : OpenPartialHomeomorph S B}
    (P : SubmersionAtlas μ τ ν f q)
    [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]
    {k : ℕ} (e : Module.Basis (Fin (2*k)) ℝ V)
    (O α : Subfibrations.TwoForm (B × V) X)
    {l : ℕ} (γ : X → (B × V) [⋀^Fin (2*k+l)]→L[ℝ] ℝ)
    (a : Fin l → B)

open scoped Classical

variable [ChartedSpace B S] {P e O γ}
    (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)

include hf in
theorem Orients.sum_derivativeCoeff (ho : P.Orients e O) (hg : P.RegularForm γ)
    (u : Fin (l+1) → B) (i : Fin P.count) (s : S) (hs : s ∈ q.source)
    (z : V) (hz : (q s,z) ∈ (P.patch i).chart.target) :
    (∑ j, P.transferCoeff P i j (P.derivativeCoeff e O γ u j) s z) =
      P.orientation e O i (q s,z) *
        relativeEval e u (extDeriv (P.inProduct γ i) (q s,z)) := by
  have he : q ∘ q.symm =ᶠ[𝓝 (q s)] id := by
    filter_upwards [q.open_target.mem_nhds (q.map_source hs)] with y hy
    exact q.right_inv hy
  have ha : DifferentiableAt ℝ (q ∘ q.symm) (q s) :=
    differentiableAt_id.congr_of_eventuallyEq he
  have hF : fderiv ℝ (q ∘ q.symm) (q s) = ContinuousLinearMap.id ℝ B := by
    rw [he.fderiv_eq,fderiv_id]
  let M := ContinuousAlternatingMap.apply ℝ (B × V) ℝ
    (slots (fun j => (0,e j)) (fun i => (u i,0)))
  change _ = P.orientation e O i (q s,z) * M (extDeriv (P.inProduct γ i) (q s,z))
  rw [← partition_extDeriv hf hg i s hs z hz, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : z ∈ P.overlap P i j (q s)
  · rw [ite_eq_left h, transferCoeff, indicator_of_mem h,
      ho.derivativeCoeff_eq γ u j _ (verticalChange_mem hs h).1 (q.map_source hs)]
    let F := fderiv ℝ (P.changeMap P i j) (q s,z)
    have hb (t : Fin (l+1)) : (F (u t,0)).1 = u t := by
      unfold F
      rw [changeMap_base hs h ha, hF]
      rfl
    have hd : P.changeMap P i j (q s,z) = _ := chart_verticalChange hs h
    rw [hd]
    unfold orientation verticalCoeff
    rw [← powerField_inProduct,← powerField_inProduct,inProduct_change hs (powerField O k) h]
    exact (oriented_relativeEval_comp e F _ (changeMap_vertical hs h ha) u u hb _ _).symm
  · rw [ite_eq_right h, transferCoeff, indicator_of_notMem h, map_zero, mul_zero]

variable [BorelSpace V] [ν.IsAddHaarMeasure]

include hf in
/-- The coefficient identity for exterior differentiation under a proper
submersion. It holds in every degree with the horizontal arguments first. -/
theorem Orients.chartPush_extDeriv (ho : P.Orients e O) (hg : P.RegularForm γ)
    {y : B} (hy : y ∈ q.target) (u : Fin (l+1) → B) :
    extDeriv (P.chartPush e O γ) y u =
      P.fiberIntegral (fun i t =>
        P.orientation e O i t * relativeEval e u (extDeriv (P.inProduct γ i) t)) y := by
  rw [ho.chartPush_derivative hg hy]
  obtain ⟨s,hs,rfl⟩ := q.surjOn hy
  rw [integrate_change hs hs P (P.derivativeCoeff_supported e O γ u)
    (ho.derivativeCoeff_smooth hg u)]
  unfold fiberIntegral integrate slice
  refine Finset.sum_congr rfl fun i _ => ?_
  apply integral_congr_ae
  filter_upwards with z
  unfold localize
  by_cases hz : (q s,z) ∈ (P.patch i).chart.target
  · rw [ho.sum_derivativeCoeff hf hg u i s hs z hz]
  · have h : P.cutoff i (q s,z) = 0 := by
      by_contra hn
      exact hz ((P.cutoff_supported i).2 (subset_tsupport _ hn))
    rw [h,zero_mul,zero_mul]

include hf in
theorem Orients.chartPush_closed (ho : P.Orients e O) (hg : P.RegularForm γ)
    (hd : ∀ i t, t ∈ (P.patch i).chart.target → extDeriv (P.inProduct γ i) t = 0)
    {y : B} (hy : y ∈ q.target) :
    extDeriv (P.chartPush e O γ) y = 0 := by
  apply ContinuousAlternatingMap.ext
  intro u
  rw [ho.chartPush_extDeriv hf hg hy]
  refine (fiberIntegral_congr (h := fun _ _ => 0) y ?_).trans ?_
  · intro i z hz
    rw [hd i _ hz]
    exact mul_zero _
  · simp [fiberIntegral, integrate, slice, localize]

end NonlinearBKNMorphism.Bochner.SubmersionAtlas

