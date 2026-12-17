import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleSmoothComparison
import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleHolomorphicInverse

/-! # Smooth and real analytic bundle comparisons

A bijection over a base whose differential identifies the two vertical
kernels is a diffeomorphism as soon as the source projection is submersive.
The manifold inverse function theorem supplies continuity of the inverse.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 1800000

universe u

variable (M N B : ComplexManifold.{u})

local notation "IM" => 𝓘(ℝ,M.model)
local notation "IN" => 𝓘(ℝ,N.model)
local notation "IB" => 𝓘(ℝ,B.model)

/-- The original complex charts also form a real analytic atlas. -/
theorem underlyingRealAnalyticManifold : IsManifold IM ω M.carrier := by
  letI := FiniteDimensional.complete ℂ M.model
  apply isManifold_of_contDiffOn
  intro a b ha hb
  let c := a.symm.trans b
  have d : c.MDifferentiable 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) :=
    (mdifferentiable_of_mem_atlas (I := 𝓘(ℂ,M.model)) ha).symm.trans
      (mdifferentiable_of_mem_atlas (I := 𝓘(ℂ,M.model)) hb)
  have h : ContDiffOn ℂ ω c c.source :=
    (MultiComplexRegularity.differentiableOn_analyticOnNhd c.open_source
      (mdifferentiableOn_iff_differentiableOn.mp d.1)).contDiffOn c.open_source.uniqueDiffOn
  simpa [c, mfld_simps] using h.restrict_scalars ℝ

section Inverse

variable (F : M.carrier → N.carrier) {n : WithTop ℕ∞}

/-- Invertible differentials give an open map, independently of global injectivity. -/
theorem isOpenMap_of_bijective_differential (hn : 1 ≤ n) (hF : ContMDiff IM IN n F)
    (dbij : ∀ x, Function.Bijective (mfderiv IM IN F x)) : IsOpenMap F := by
  letI : FiniteDimensional ℝ M.model := FiniteDimensional.trans ℝ ℂ M.model
  letI := FiniteDimensional.complete ℝ M.model
  apply isOpenMap_iff_nhds_le.mpr
  intro x
  let a := chartAt M.model x
  let b := chartAt N.model (F x)
  have ax : x ∈ a.source := mem_chart_source _ _
  have bx : F x ∈ b.source := mem_chart_source _ _
  let g : M.model → N.model := b ∘ F ∘ a.symm
  have hg : ContDiffAt ℝ n g (a x) := by
    apply contDiffWithinAt_univ.mp
    simpa [g, a, b, writtenInExtChartAt, mfld_simps] using (contMDiffAt_iff.mp (hF x)).2
  let d : M.model →L[ℝ] N.model := mfderiv IM IN F x
  let e : M.model ≃L[ℝ] N.model :=
    (LinearEquiv.ofBijective d.toLinearMap (dbij x)).toContinuousLinearEquiv
  have hn' : n ≠ 0 := ne_of_gt (zero_lt_one.trans_le hn)
  have hd : HasFDerivAt g (e : M.model →L[ℝ] N.model) (a x) := by
    simpa [g, a, b, writtenInExtChartAt, mfld_simps, e, d] using!
      ((hF x).mdifferentiableAt hn').hasMFDerivAt.2
  have he := (hg.hasStrictFDerivAt hd hn').map_nhds_eq_of_equiv
  have center : g (a x) = b (F x) := by
    change b (F (a.symm (a x))) = b (F x)
    rw [a.left_inv ax]
  rw [center] at he
  have mapped : map b (map F (𝓝 x)) = 𝓝 (b (F x)) := by
    rw [← a.symm_map_nhds_eq ax, map_map, map_map]
    exact he
  have germ : b.symm ∘ b =ᶠ[map F (𝓝 x)] id :=
    (hF x).continuousAt.tendsto.eventually (b.eventually_left_inverse bx)
  have back := congrArg (map b.symm) mapped
  rw [map_map, map_congr germ, map_id, b.symm_map_nhds_eq bx] at back
  exact back.ge

/-- The global comparison for every regularity order from C¹ to real analytic. -/
def realComparisonOfBijectiveDifferential (hn : 1 ≤ n) (bij : Function.Bijective F)
    (hF : ContMDiff IM IN n F) (dbij : ∀ x, Function.Bijective (mfderiv IM IN F x)) :
    Diffeomorph IM IN M.carrier N.carrier n := by
  letI : FiniteDimensional ℝ M.model := FiniteDimensional.trans ℝ ℂ M.model
  let e := (Equiv.ofBijective F bij).toHomeomorphOfContinuousOpen hF.continuous
    (isOpenMap_of_bijective_differential M N F hn hF dbij)
  exact ⟨e.toEquiv,hF,contMDiff_symm_of_bijective_mfderiv hn e hF dbij⟩

end Inverse

section Bundle

variable (p : M.carrier → B.carrier) (q : N.carrier → B.carrier)
  (F : M.carrier → N.carrier) (bij : Function.Bijective F) (over : q ∘ F = p)
  {n : WithTop ℕ∞} (hF : ContMDiff 𝓘(ℝ,M.model) 𝓘(ℝ,N.model) n F) (hq : MDifferentiable 𝓘(ℝ,N.model) 𝓘(ℝ,B.model) q)
  (onto : ∀ x, Function.Surjective (mfderiv 𝓘(ℝ,M.model) 𝓘(ℝ,B.model) p x))
  (vinj : ∀ x (v : M.model), mfderiv 𝓘(ℝ,M.model) 𝓘(ℝ,B.model) p x v = 0 → mfderiv 𝓘(ℝ,M.model) 𝓘(ℝ,N.model) F x v = 0 → v = 0)
  (vsur : ∀ x (w : N.model), mfderiv 𝓘(ℝ,N.model) 𝓘(ℝ,B.model) q (F x) w = 0 →
    ∃ v : M.model, mfderiv 𝓘(ℝ,M.model) 𝓘(ℝ,B.model) p x v = 0 ∧ mfderiv 𝓘(ℝ,M.model) 𝓘(ℝ,N.model) F x v = w)

include over hq hF in
private theorem comparison_over (hn : 1 ≤ n) (x : M.carrier) (v : M.model) :
    mfderiv IM IB p x v = mfderiv IN IB q (F x) (mfderiv IM IN F x v) := by
  erw [← over, mfderiv_comp_apply x (hq (F x)) ((hF x).mdifferentiableAt (ne_of_gt (zero_lt_one.trans_le hn)))]

include over hq hF vinj in
private theorem comparison_injective (hn : 1 ≤ n) (x : M.carrier) :
    Function.Injective (mfderiv IM IN F x) := by
  intro v w eq
  have zero : mfderiv IM IN F x (v - w) = 0 := by rw [map_sub,eq,sub_self]
  apply sub_eq_zero.mp
  refine vinj x (v - w) ?_ zero
  erw [comparison_over M N B p q F over hF hq hn, zero, map_zero]
  rfl

include over hq hF onto vinj vsur in
/-- Lift a desired base component through the source projection, then
correct the difference by a vertical vector. -/
theorem bijective_differential_of_vertical (hn : 1 ≤ n) (x : M.carrier) :
    Function.Bijective (mfderiv IM IN F x) := by
  refine ⟨comparison_injective M N B p q F over hF hq vinj hn x, ?_⟩
  intro w
  obtain ⟨u,hu⟩ := onto x (mfderiv IN IB q (F x) w)
  have vertical : mfderiv IN IB q (F x) (w - mfderiv IM IN F x u) = 0 := by
    erw [map_sub, ← comparison_over M N B p q F over hF hq hn,hu,sub_self]
  obtain ⟨v,_,hv⟩ := vsur x _ vertical
  let v' : TangentSpace IM x := v
  refine ⟨u + v', ?_⟩
  erw [map_add,hv,add_sub_cancel]

/-- Lemma 6.31 with a bijection in place of a given homeomorphism. -/
def smoothBundleDiffeomorph (hF : ContMDiff IM IN ∞ F)
    (hq : MDifferentiable IN IB q)
    (onto : ∀ x, Function.Surjective (mfderiv IM IB p x))
    (vinj : ∀ x (v : M.model), mfderiv IM IB p x v = 0 → mfderiv IM IN F x v = 0 → v = 0)
    (vsur : ∀ x (w : N.model), mfderiv IN IB q (F x) w = 0 →
      ∃ v : M.model, mfderiv IM IB p x v = 0 ∧ mfderiv IM IN F x v = w) :
    Diffeomorph IM IN M.carrier N.carrier ∞ :=
  realComparisonOfBijectiveDifferential M N F (by simp) bij hF
    (bijective_differential_of_vertical M N B p q F over hF hq onto vinj vsur (by simp))

/-- The real analytic version, with no dimension comparison required. -/
def realAnalyticBundleDiffeomorph (hF : ContMDiff IM IN ω F)
    (hq : MDifferentiable IN IB q)
    (onto : ∀ x, Function.Surjective (mfderiv IM IB p x))
    (vinj : ∀ x (v : M.model), mfderiv IM IB p x v = 0 → mfderiv IM IN F x v = 0 → v = 0)
    (vsur : ∀ x (w : N.model), mfderiv IN IB q (F x) w = 0 →
      ∃ v : M.model, mfderiv IM IB p x v = 0 ∧ mfderiv IM IN F x v = w) :
    Diffeomorph IM IN M.carrier N.carrier ω :=
  realComparisonOfBijectiveDifferential M N F le_top bij hF
    (bijective_differential_of_vertical M N B p q F over hF hq onto vinj vsur le_top)

/-- In equal real dimensions, injectivity on the vertical kernel suffices. -/
def realAnalyticBundleDiffeomorphOfDim (hF : ContMDiff IM IN ω F)
    (hq : MDifferentiable IN IB q) (dim : Module.finrank ℝ M.model = Module.finrank ℝ N.model)
    (vinj : ∀ x (v : M.model), mfderiv IM IB p x v = 0 → mfderiv IM IN F x v = 0 → v = 0) :
    Diffeomorph IM IN M.carrier N.carrier ω := by
  letI : FiniteDimensional ℝ M.model := FiniteDimensional.trans ℝ ℂ M.model
  letI : FiniteDimensional ℝ N.model := FiniteDimensional.trans ℝ ℂ N.model
  apply realComparisonOfBijectiveDifferential M N F le_top bij hF
  intro x
  let d : M.model →ₗ[ℝ] N.model := (mfderiv IM IN F x).toLinearMap
  have hi : Function.Injective d := comparison_injective M N B p q F over hF hq vinj le_top x
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp hi⟩

end Bundle

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
