import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Hadamard's lemma with parameters and Banach space values

The coefficient is the Bochner integral of the derivative on the
coordinate segment. It varies smoothly in both endpoints at the
diagonal. Restricting the source to a product gives smooth dependence
on an external parameter while varying just the second variable.
-/

noncomputable section

open Filter Metric Set MeasureTheory
open scoped Manifold ContDiff Topology Interval

namespace NonlinearBKNMorphism.Subfibrations.ParameterHadamard

variable {D R : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R]

/-- The averaged derivative between two variable endpoints. -/
def average (f : D → R) (p : D × D) : D →L[ℝ] R :=
  ∫ t in Ioc (0 : ℝ) 1, fderiv ℝ f (p.1 + t • (p.2 - p.1))

variable {x : D} {f : D → R}

omit [CompleteSpace R] in
theorem average_smooth (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (average f) (x,x) := by
  have hd := hf.fderiv_right (m := ∞) (by simp)
  apply contDiffAt_infty.mpr
  intro n
  have hn := (contDiffAt_infty.mp hd n).eventually (by simp)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hn
  let U := ball x r ×ˢ ball x r
  let F := fun p : D × D => fun t : ℝ => fderiv ℝ f (p.1 + t • (p.2 - p.1))
  have hF : ContDiffOn ℝ (n : ℕ∞) F.uncurry (U ×ˢ Icc (0 : ℝ) 1) := by
    intro q hq
    have ht := (convex_ball x r).add_smul_sub_mem hq.1.1 hq.1.2 hq.2
    have hm : ContDiffAt ℝ n (fun q : (D × D) × ℝ => q.1.1 + q.2 • (q.1.2 - q.1.1)) q :=
      contDiffAt_fst.fst.add (contDiffAt_snd.smul (contDiffAt_fst.snd.sub contDiffAt_fst.fst))
    have d : ContDiffAt ℝ n (fderiv ℝ f) (q.1.1 + q.2 • (q.1.2 - q.1.1)) := hb ht
    exact (d.comp q hm).contDiffWithinAt
  have ho : IsOpen U := isOpen_ball.prod isOpen_ball
  have e := hF.parametric_integral ho isCompact_Icc Ioc_subset_Icc_self
    (μ := volume) (measure_Ioc_lt_top.ne)
  exact e.contDiffAt (ho.mem_nhds ⟨mem_ball_self hr,mem_ball_self hr⟩)

theorem average_eq (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ p : D × D in 𝓝 (x,x), f p.2 = f p.1 + average f p (p.2 - p.1) := by
  have h := (contDiffAt_infty.mp hf 1).eventually (by simp)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [prod_mem_nhds (ball_mem_nhds x hr) (ball_mem_nhds x hr)] with p hp
  let γ := fun t : ℝ => p.1 + t • (p.2 - p.1)
  have hm (t : ℝ) : HasDerivAt γ (p.2 - p.1) t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (p.2 - p.1)).const_add p.1)
  have hγ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ (1 : ℕ) f (γ t) :=
    hb ((convex_ball x r).add_smul_sub_mem hp.1 hp.2 ht)
  let G := fun t => fderiv ℝ f (γ t)
  have hG : ContinuousOn G (Icc (0 : ℝ) 1) := by
    intro t ht
    exact (((hγ t ht).fderiv_right (m := 0) (by simp)).continuousAt.comp
      (hm t).continuousAt).continuousWithinAt
  have di (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (f ∘ γ) (G t (p.2 - p.1)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    exact ((hγ t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hm t)
  have hi : IntervalIntegrable (fun t => G t (p.2 - p.1)) volume 0 1 :=
    (hG.clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt di hi
  rw [intervalIntegral.integral_of_le zero_le_one] at e
  have hint : IntegrableOn G (Ioc (0 : ℝ) 1) := hG.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  change f p.2 = f p.1 + (∫ t in Ioc (0 : ℝ) 1, G t) (p.2 - p.1)
  rw [ContinuousLinearMap.integral_apply hint,e]
  simp [γ]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ,D) ∞ M]
    {a : M → R} {y : M}

/-- The coordinate segment is taken in one fixed chart, even when its
two endpoints vary. -/
def pairFactor (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] [ChartedSpace D M]
    (a : M → R) (y : M) (p : M × M) : D →L[ℝ] R :=
  let c := chartAt D y
  average (a ∘ c.symm) (c p.1,c p.2)

theorem pair_spec (ha : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,R) ∞ a y) :
    ContMDiffAt (𝓘(ℝ,D).prod 𝓘(ℝ,D)) 𝓘(ℝ,D →L[ℝ] R) ∞ (pairFactor D a y) (y,y) ∧
    ∀ᶠ p : M × M in 𝓝 (y,y),
      a p.2 = a p.1 + pairFactor D a y p (chartAt D y p.2 - chartAt D y p.1) := by
  let c := chartAt D y
  have hy : y ∈ c.source := mem_chart_source D y
  have hi : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ c.symm (c y) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hy))
  have h : ContDiffAt ℝ ∞ (a ∘ c.symm) (c y) :=
    contMDiffAt_iff_contDiffAt.mp (ha.comp_of_eq hi (c.left_inv hy))
  have hc : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ c y :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hy)
  have hd : ContMDiffAt (𝓘(ℝ,D).prod 𝓘(ℝ,D)) 𝓘(ℝ,D × D) ∞
      (fun p : M × M => (c p.1,c p.2)) (y,y) :=
    (hc.comp (y,y) contMDiffAt_fst).prodMk_space (hc.comp (y,y) contMDiffAt_snd)
  constructor
  · exact (average_smooth h).comp_contMDiffAt (f := fun p : M × M => (c p.1,c p.2))
      (x := (y,y)) hd
  filter_upwards [hd.continuousAt.eventually (average_eq h),
    prod_mem_nhds (c.open_source.mem_nhds hy) (c.open_source.mem_nhds hy)] with p he hp
  change a (c.symm (c p.2)) = a (c.symm (c p.1)) + pairFactor D a y p (c p.2 - c p.1) at he
  rwa [c.left_inv hp.1,c.left_inv hp.2] at he

def factor (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] [ChartedSpace D M]
    (a : M → R) (y z : M) : D →L[ℝ] R := pairFactor D a y (y,z)

theorem factor_spec (ha : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,R) ∞ a y) :
    ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D →L[ℝ] R) ∞ (factor D a y) y ∧
    ∀ᶠ z in 𝓝 y, a z = a y + factor D a y z (chartAt D y z - chartAt D y y) := by
  have h : ContMDiffAt 𝓘(ℝ,D) (𝓘(ℝ,D).prod 𝓘(ℝ,D)) ∞ (fun z => (y,z)) y :=
    contMDiffAt_const.prodMk contMDiffAt_id
  exact ⟨(pair_spec ha).1.comp y h,h.continuousAt.eventually (pair_spec ha).2⟩

theorem exists_factor (ha : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,R) ∞ a y) :
    ∃ L : M → D →L[ℝ] R, ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D →L[ℝ] R) ∞ L y ∧
      ∀ᶠ z in 𝓝 y, a z = a y + L z (chartAt D y z - chartAt D y y) :=
  ⟨factor D a y,factor_spec ha⟩

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]

/-- With an extra parameter, only the second variable of `a` is varied
along the segment. The resulting coefficient is jointly smooth. -/
theorem exists_parameter_factor {a : N × M → R} {q : N}
    (ha : ContMDiffAt (𝓘(ℝ,E).prod 𝓘(ℝ,D)) 𝓘(ℝ,R) ∞ a (q,y)) :
    ∃ L : N × M → D →L[ℝ] R,
      ContMDiffAt (𝓘(ℝ,E).prod 𝓘(ℝ,D)) 𝓘(ℝ,D →L[ℝ] R) ∞ L (q,y) ∧
      ∀ᶠ z in 𝓝 (q,y), a z = a (z.1,y) + L z (chartAt D y z.2 - chartAt D y y) := by
  have hm : IsManifold (𝓘(ℝ,E).prod 𝓘(ℝ,D)) ∞ (N × M) := inferInstance
  let _ : ChartedSpace (E × D) (N × M) :=
    inferInstanceAs (ChartedSpace (ModelProd E D) (N × M))
  let _ : IsManifold 𝓘(ℝ,E × D) ∞ (N × M) := by
    rw [modelWithCornersSelf_prod]
    exact hm
  have ha' : ContMDiffAt 𝓘(ℝ,E × D) 𝓘(ℝ,R) ∞ a (q,y) := by
    rw [modelWithCornersSelf_prod]
    exact ha
  let F := fun z : N × M => ((z.1,y),z)
  have hF : ContMDiffAt (𝓘(ℝ,E).prod 𝓘(ℝ,D)) (𝓘(ℝ,E × D).prod 𝓘(ℝ,E × D)) ∞ F (q,y) := by
    rw [modelWithCornersSelf_prod]
    exact (contMDiffAt_fst.prodMk contMDiffAt_const).prodMk contMDiffAt_id
  let A := pairFactor (E × D) a (q,y)
  let J := ContinuousLinearMap.inr ℝ E D
  refine ⟨fun z => (A (F z)).comp J,?_,?_⟩
  · have hA := (pair_spec ha').1.comp (q,y) (f := F) hF
    exact hA.clm_comp contMDiffAt_const
  filter_upwards [hF.continuousAt.eventually (pair_spec ha').2] with z hz
  have e : chartAt (E × D) (q,y) z - chartAt (E × D) (q,y) (z.1,y) =
      J (chartAt D y z.2 - chartAt D y y) := Prod.ext (sub_self _) rfl
  change a z = a (z.1,y) + A (F z)
    (chartAt (E × D) (q,y) z - chartAt (E × D) (q,y) (z.1,y)) at hz
  rw [e] at hz
  exact hz

end NonlinearBKNMorphism.Subfibrations.ParameterHadamard
