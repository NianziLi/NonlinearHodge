import NonlinearBKNMorphism.Cohomology.Transgression.FiberPush
import NonlinearBKNMorphism.Cohomology.Transgression.SliceDerivative

/-!
# Differentiating a partition of a form

Each localized derivative contributes to a fixed product chart only
on the overlap. There it is the derivative of the weighted form in the
fixed chart. Off the overlap the weight vanishes in a neighborhood.
Summing the weighted forms first recovers the original form.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SubmersionAtlas

open MeasureTheory Filter Set Coupling.Global
open scoped Topology ContDiff Manifold Classical

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [TopologicalSpace S]
    [MeasurableSpace B] [MeasurableSpace V] [MeasurableSpace X]
    {μ : Measure X} {τ : Measure B} {ν : Measure V} {f : X → S}
    {q : OpenPartialHomeomorph S B} {m : ℕ}
    (P : SubmersionAtlas μ τ ν f q)
    (γ : X → (B × V) [⋀^Fin m]→L[ℝ] ℝ)

/-- The coordinate form multiplied by its own partition weight. -/
def localizedForm (j : Fin P.count) (t : B × V) :=
  P.cutoff j t • P.inProduct γ j t

theorem localizedForm_supported (j : Fin P.count) :
    HasCompactSupport (P.localizedForm γ j) ∧
      tsupport (P.localizedForm γ j) ⊆ (P.patch j).chart.target :=
  ⟨(P.cutoff_supported j).1.smul_right (f' := P.inProduct γ j),
    (tsupport_smul_subset_left (P.cutoff j) (P.inProduct γ j)).trans (P.cutoff_supported j).2⟩

/-- Weight j read in chart i, without evaluating chart j outside its domain. -/
private def weightedIn (i j : Fin P.count) (t : B × V) :=
  P.weight j ((P.patch i).chart.symm t) • P.inProduct γ i t

private theorem weightedIn_change (i j : Fin P.count) (t : B × V)
    (ht : t ∈ ((P.patch i).chart.symm.trans (P.patch j).chart).source) :
    P.weightedIn γ i j t =
      (P.localizedForm γ j (P.changeMap P i j t)).compContinuousLinearMap
        (fderiv ℝ (P.changeMap P i j) t) := by
  let c := (P.patch i).chart
  let d := (P.patch j).chart
  let g := P.changeMap P i j
  have he : d.symm ∘ g =ᶠ[𝓝 t] c.symm := by
    filter_upwards [(c.symm.trans d).open_source.mem_nhds ht] with y hy using d.left_inv hy.2
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,B × V)) (I' := 𝓘(ℝ,B × V))
  have hg : ContDiffAt ℝ ∞ g t :=
    (P.changeMap_smooth P i j).contDiffAt ((c.symm.trans d).open_source.mem_nhds ht)
  have hi : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) d.symm (g t) :=
    ((P.inverse j).contMDiffAt (d.open_target.mem_nhds (d.map_source ht.2))).mdifferentiableAt
      (by simp)
  rw [mfderiv_comp _ hi (hg.differentiableAt (by simp)).mdifferentiableAt, mfderiv_eq_fderiv] at hd
  have hD : D (B × V) (B × V) c.symm t =
      (D (B × V) (B × V) d.symm (g t)).comp (fderiv ℝ g t) := hd.symm
  have hw : P.cutoff j (g t) = P.weight j (c.symm t) := P.cutoff_eq j _ ht.2
  have hx : d.symm (g t) = c.symm t := d.left_inv ht.2
  change P.weight j (c.symm t) • (γ (c.symm t)).compContinuousLinearMap
      (D (B × V) (B × V) c.symm t) =
    (P.cutoff j (g t) • (γ (d.symm (g t))).compContinuousLinearMap
      (D (B × V) (B × V) d.symm (g t))).compContinuousLinearMap (fderiv ℝ g t)
  rw [hw, hx, hD]
  exact ContinuousAlternatingMap.ext fun _ => rfl

variable {P γ}

theorem RegularForm.localizedForm_smooth (hg : P.RegularForm γ) (j : Fin P.count) :
    ContDiff ℝ ∞ (P.localizedForm γ j) := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  by_cases ht : t ∈ (P.patch j).chart.target
  · exact (P.cutoff_smooth j).contDiffAt.smul (hg j t ht)
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp
      fun h => ht ((P.localizedForm_supported γ j).2 h))

private theorem weightedIn_extDeriv (hg : P.RegularForm γ)
    (i j : Fin P.count) (s : S) (z : V) (hz : (q s,z) ∈ (P.patch i).chart.target) :
    (if z ∈ P.overlap P i j (q s) then
      (extDeriv (P.localizedForm γ j) (P.changeMap P i j (q s,z))).compContinuousLinearMap
        (fderiv ℝ (P.changeMap P i j) (q s,z)) else 0) =
      extDeriv (P.weightedIn γ i j) (q s,z) := by
  let c := (P.patch i).chart
  let d := (P.patch j).chart
  let g := P.changeMap P i j
  by_cases h : z ∈ P.overlap P i j (q s)
  · have he : P.weightedIn γ i j =ᶠ[𝓝 (q s,z)] fun t =>
        (P.localizedForm γ j (g t)).compContinuousLinearMap (fderiv ℝ g t) := by
      filter_upwards [(c.symm.trans d).open_source.mem_nhds h] with t ht
      exact P.weightedIn_change γ i j t ht
    rw [ite_eq_left h, he.extDeriv_eq]
    exact (extDeriv_pullback ((hg.localizedForm_smooth j).differentiable (by simp) _)
      (changeMap_smoothAt h) (by simp)).symm
  · have hn : c.symm (q s,z) ∉ tsupport (P.weight j) :=
      fun h' => h ⟨hz, P.support j h'⟩
    have hw := notMem_tsupport_iff_eventuallyEq.mp hn
    have he : P.weightedIn γ i j =ᶠ[𝓝 (q s,z)] fun _ => 0 := by
      filter_upwards [(c.continuousAt_symm hz).eventually hw] with t ht
      change P.weight j (c.symm t) = 0 at ht
      rw [weightedIn, show P.weight j _ = 0 from ht, zero_smul]
    rw [ite_eq_right h, he.extDeriv_eq, extDeriv, fderiv_fun_const]
    exact (map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (B × V) ℝ
      (n := m))).symm

/-- The sum of localized derivatives, pulled back along the chart
changes on the overlaps, is the derivative in the fixed chart. -/
theorem partition_extDeriv [ChartedSpace B S]
    (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f) (hg : P.RegularForm γ)
    (i : Fin P.count) (s : S) (hs : s ∈ q.source) (z : V)
    (hz : (q s,z) ∈ (P.patch i).chart.target) :
    (∑ j : Fin P.count, if z ∈ P.overlap P i j (q s) then
      (extDeriv (P.localizedForm γ j) (P.changeMap P i j (q s,z))).compContinuousLinearMap
        (fderiv ℝ (P.changeMap P i j) (q s,z)) else 0) =
      extDeriv (P.inProduct γ i) (q s,z) := by
  let c := (P.patch i).chart
  have hm : f (c.symm (q s,z)) ∈ q.source := by
    rw [show f (c.symm (q s,z)) = q.symm (q s) from P.inverse_projects i hz (q.map_source hs),
      q.left_inv hs]
    exact hs
  have he : (fun t => ∑ j, P.weightedIn γ i j t) =ᶠ[𝓝 (q s,z)] P.inProduct γ i := by
    have h := hf.continuous.continuousAt.comp (c.continuousAt_symm hz)
    filter_upwards [h.preimage_mem_nhds (q.open_source.mem_nhds hm)] with t ht
    simp only [weightedIn, ← Finset.sum_smul, P.partition ((P.patch i).chart.symm t) ht, one_smul]
  have hd (j : Fin P.count) : DifferentiableAt ℝ (P.weightedIn γ i j) (q s,z) := by
    have hw : ContDiffAt ℝ ∞ (P.weight j ∘ c.symm) (q s,z) :=
      contMDiffAt_iff_contDiffAt.mp ((P.smooth j _).comp _
        ((P.inverse i).contMDiffAt (c.open_target.mem_nhds hz)))
    exact (hw.smul (hg i _ hz)).differentiableAt (by simp)
  rw [← he.extDeriv_eq, extDeriv, fderiv_fun_sum (A := P.weightedIn γ i) (fun j _ => hd j),
    ContinuousAlternatingMap.alternatizeUncurryFin, map_sum]
  exact Finset.sum_congr rfl fun j _ => weightedIn_extDeriv hg i j s z hz

end NonlinearBKNMorphism.Bochner.SubmersionAtlas

