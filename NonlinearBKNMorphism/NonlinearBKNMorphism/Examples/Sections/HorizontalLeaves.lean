import NonlinearBKNMorphism.Examples.Sections.TorusConnection
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Complete flat coordinates in Example 4.18

Every point lies on a unique leaf s ↦ (s,u(s)+a), and the inverse
coordinate is z-u(s). The leaves are smooth horizontal sections. None
is holomorphic for the original product complex structure.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.Square
open NonlinearBKNMorphism.Sections
open Complex Filter Topology
open scoped Manifold ContDiff

local notation "R" => 𝓘(ℝ, ℂ)
local notation "C" => 𝓘(ℂ, ℂ)

theorem translate_local (a x : Torus) :
    ∃ c : ℂ, (fun z => chartAt ℂ (x + a) ((chartAt ℂ x).symm z + a))
      =ᶠ[𝓝 (chartAt ℂ x x)] fun z => z + c := by
  obtain ⟨t, rfl⟩ := covering.surjective a
  let b := (covering.surjective x).choose
  let d := (covering.surjective (x + π t)).choose
  have hx : x ∈ (chart b).source := mem_chart_source ℂ x
  have ht : π (chart b x + t) ∈ (chart d).source := by
    rw [map_add, chart_right _ hx]
    exact mem_chart_source _ _
  obtain ⟨c,hc⟩ := chart_translation d _ ht
  refine ⟨t + c, ?_⟩
  change (fun z => chart d ((chart b).symm z + π t)) =ᶠ[𝓝 (chart b x)] _
  simp only [chart_symm, ← map_add, ← add_assoc]
  exact hc.comp_tendsto (continuousAt_id.add continuousAt_const)

theorem translate_smooth (a : Torus) : ContMDiff R R ∞ (fun x => x + a) := by
  intro x
  obtain ⟨c,hc⟩ := translate_local a x
  refine contMDiffAt_iff.mpr ⟨continuousAt_id.add continuousAt_const, ?_⟩
  exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hc).contDiffWithinAt

theorem translate_holomorphic (a : Torus) : ContMDiff C C ∞ (fun x => x + a) := by
  intro x
  obtain ⟨c,hc⟩ := translate_local a x
  refine contMDiffAt_iff.mpr ⟨continuousAt_id.add continuousAt_const, ?_⟩
  exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hc).contDiffWithinAt

theorem translate_derivative (a x : Torus) :
    (mfderiv R R (fun s : Torus => s + a) x : ℂ →L[ℝ] ℂ) = ContinuousLinearMap.id ℝ ℂ := by
  obtain ⟨c,hc⟩ := translate_local a x
  have hd : HasMFDerivAt R R (fun s : Torus => s + a) x (ContinuousLinearMap.id ℝ ℂ) :=
    ⟨continuousAt_id.add continuousAt_const,
      (((hasFDerivAt_id _).add_const c).congr_of_eventuallyEq hc).hasFDerivWithinAt⟩
  exact hd.mfderiv

/-- The obstruction to holomorphicity can be seen directly without
referring to θ. Complex-linearity would force d(u)(i) = i d(u)(1). -/
theorem u_not_holomorphic (x : Torus) : ¬ MDifferentiableAt C C u x := by
  intro hh
  let f := fun z => chartAt ℂ (u x) (u ((chartAt ℂ x).symm z))
  let z := chartAt ℂ x x
  have hd : DifferentiableWithinAt ℂ f (Set.range (id : ℂ → ℂ)) z :=
    hh.differentiableWithinAt_writtenInExtChartAt
  rw [Set.range_id, differentiableWithinAt_univ] at hd
  obtain ⟨c, hc⟩ := u_in_charts x
  have hr : HasFDerivAt f lift z :=
    (lift.hasFDerivAt.add_const c).congr_of_eventuallyEq hc
  have e := hr.unique (hd.hasFDerivAt.restrictScalars ℝ)
  have h : lift I = I • lift 1 := by
    rw [e]
    change fderiv ℂ f z I = I • fderiv ℂ f z 1
    rw [← map_smul, smul_eq_mul, mul_one]
  have hi := congrArg Complex.im h
  norm_num [lift_apply] at hi

def leaf (a : Torus) : SmoothSection ℂ ℂ (@Prod.fst Torus Torus) where
  map s := (s, u s + a)
  right _ := rfl
  smooth := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_id.prodMk ((translate_smooth a).comp smooth_u)

theorem all_leaves_flat (a : Torus) : Sections.IsFlat (leaf a) (graphConnection lift) := by
  apply (isFlat_iff _ _).mpr
  intro s v
  have hs := (smooth_u.mdifferentiable (by decide) s)
  have ht := ((translate_smooth a).mdifferentiable (by decide) (u s))
  have h := mfderiv_prodMk (mdifferentiableAt_id (I := R) (x := s)) (ht.comp s hs)
  rw [mfderiv_id, mfderiv_comp s ht hs, translate_derivative, derivative_u] at h
  change mfderiv R 𝓘(ℝ, ℂ × ℂ) (fun t => (t, u t + a)) s v = (v, lift v)
  rw [modelWithCornersSelf_prod]
  exact DFunLike.congr_fun h v

theorem all_leaves_nonholomorphic (a x : Torus) :
    ¬ MDifferentiableAt C C (fun s => u s + a) x := by
  intro h
  have hc := ((translate_holomorphic (-a)).mdifferentiable (by decide) (u x + a)).comp x h
  apply u_not_holomorphic x
  simpa only [Function.comp_def, add_neg_cancel_right] using hc

theorem horizontal_leaf (s z : Torus) :
    ∃! a : Torus, (leaf a).map s = (s,z) ∧ Sections.IsFlat (leaf a) (graphConnection lift) := by
  refine ⟨z - u s, ⟨Prod.ext rfl (add_sub_cancel _ _), all_leaves_flat _⟩, fun a ha => ?_⟩
  have he : u s + a = z := congrArg Prod.snd ha.1
  rw [← he, add_sub_cancel_left]

end NonlinearBKNMorphism.Examples.Square
