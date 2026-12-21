import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth dependence of fiberwise primitives

A primitive on each fiber may contain an arbitrary constant depending
on the parameter. Subtracting the value at a fixed point gives a smooth
family whenever the vertical derivative is smooth. A segment integral
proves this on a convex neighborhood. Connectedness then allows the
reference point to be chosen independently of the neighborhood.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling

open Set Filter
open scoped Manifold Topology ContDiff

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set B}

private theorem integral_vertical_difference (F : V → ℝ) (o z : V)
    (hd : ∀ t ∈ uIcc (0 : ℝ) 1, DifferentiableAt ℝ F (o + t • (z - o)))
    (hc : ContinuousOn (fun t : ℝ => fderiv ℝ F (o + t • (z - o)) (z - o))
      (uIcc (0 : ℝ) 1)) :
    F z - F o = ∫ t in (0 : ℝ)..1, fderiv ℝ F (o + t • (z - o)) (z - o) := by
  let path (t : ℝ) := o + t • (z - o)
  have hD (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (F ∘ path) (fderiv ℝ F (o + t • (z - o)) (z - o)) t := by
    have ht' : HasDerivAt path (z - o) t := by
      simpa only [path, one_smul] using ((hasDerivAt_id' t).smul_const (z - o)).const_add o
    exact (hd _ ht).hasFDerivAt.comp_hasDerivAt t ht'
  have ht₁ : path 1 = z := by unfold path; rw [one_smul, add_comm, sub_add_cancel]
  have ht₀ : path 0 = o := by unfold path; rw [zero_smul, add_zero]
  symm
  simpa only [Function.comp_apply, ht₁, ht₀] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt hD hc.intervalIntegrable

set_option maxHeartbeats 600000 in
/-- Recover the difference between two values by integrating only in
the fiber direction. No regularity in the parameter of `F` is needed. -/
theorem parametric_primitive_convex (ho : IsOpen U) {W : Set V} (hw : IsOpen W)
    (hc : Convex ℝ W) (F : B → V → ℝ)
    (hd : ∀ s ∈ U, ∀ z ∈ W, DifferentiableAt ℝ (F s) z)
    (hs : ContDiffOn ℝ ∞ (fun p : B × V => fderiv ℝ (F p.1) p.2) (U ×ˢ W))
    (o : V) (ho' : o ∈ W) :
    ContDiffOn ℝ ∞ (fun p : B × V => F p.1 p.2 - F p.1 o) (U ×ˢ W) := by
  let path (z : V) (t : ℝ) := o + t • (z - o)
  let g (p : B × V) (t : ℝ) := fderiv ℝ (F p.1) (path p.2 t) (p.2 - o)
  have hpath {z : V} (hz : z ∈ W) {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 1) :
      path z t ∈ W := by
    rw [uIcc_of_le zero_le_one] at ht
    exact hc.add_smul_sub_mem ho' hz ht
  have hg : ContDiffOn ℝ ∞ g.uncurry ((U ×ˢ W) ×ˢ uIcc (0 : ℝ) 1) := by
    let J := fun p : (B × V) × ℝ => (p.1.1, path p.1.2 p.2)
    have hL : ContDiff ℝ ∞ (fun p : (B × V) × ℝ => p.1.2 - o) :=
      (contDiff_snd.comp contDiff_fst).sub contDiff_const
    have hJ : ContDiff ℝ ∞ J :=
      (contDiff_fst.comp contDiff_fst).prodMk (contDiff_const.add (contDiff_snd.smul hL))
    have hJW : MapsTo J ((U ×ˢ W) ×ˢ uIcc (0 : ℝ) 1) (U ×ˢ W) :=
      fun _ hp => ⟨hp.1.1, hpath hp.1.2 hp.2⟩
    exact (hs.comp hJ.contDiffOn hJW).clm_apply hL.contDiffOn
  have hI : ContDiffOn ℝ ∞ (fun p => ∫ t in (0 : ℝ)..1, g p t) (U ×ˢ W) :=
    ContDiffOn.parametric_intervalIntegral (f := g) (a := 0) (b := 1) (ho.prod hw) hg
  apply hI.congr
  intro p hp
  have hι : Continuous (fun t : ℝ => (p,t)) := continuous_const.prodMk continuous_id
  have hC : ContinuousOn (g p) (uIcc (0 : ℝ) 1) :=
    hg.continuousOn.comp hι.continuousOn
      (fun _ ht => ⟨hp, ht⟩)
  exact integral_vertical_difference (F p.1) o p.2 (fun _ ht =>
    hd _ hp.1 _ (hpath hp.2 ht)) hC

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]

/-- Smoothness of the vertical differential in the standard manifold charts. -/
def SmoothVerticalDerivative (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V Y] (U : Set B) (F : B → Y → ℝ) : Prop :=
  ∀ y : Y, ContDiffOn ℝ ∞
    (fun p : B × V => fderiv ℝ (F p.1 ∘ (chartAt V y).symm) p.2)
      (U ×ˢ (chartAt V y).target)

variable (ho : IsOpen U) (F : B → Y → ℝ)
    (hd : ∀ s ∈ U, MDifferentiable 𝓘(ℝ,V) 𝓘(ℝ,ℝ) (F s))
    (hs : SmoothVerticalDerivative V U F)

include ho hd hs in
private theorem primitive_patch (y : Y) :
    ∃ W : Set V, IsOpen W ∧ chartAt V y y ∈ W ∧
      ContDiffOn ℝ ∞ (fun p : B × V => F p.1 ((chartAt V y).symm p.2) - F p.1 y)
        (U ×ˢ W) := by
  let e := chartAt V y
  have hy : y ∈ e.source := mem_chart_source _ _
  obtain ⟨r, hr, hw⟩ := Metric.isOpen_iff.mp e.open_target (e y) (e.map_source hy)
  have hb := Metric.mem_ball_self (x := e y) hr
  refine ⟨Metric.ball (e y) r, Metric.isOpen_ball, hb, ?_⟩
  have hD (s : B) (hu : s ∈ U) (z : V) (hz : z ∈ Metric.ball (e y) r) :
      DifferentiableAt ℝ (F s ∘ e.symm) z := by
    have he : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) e.symm z :=
      (mdifferentiable_chart _).symm.mdifferentiableAt (hw hz)
    exact mdifferentiableAt_iff_differentiableAt.mp ((hd s hu _).comp z he)
  have h := parametric_primitive_convex ho Metric.isOpen_ball (convex_ball _ _)
    (fun s => F s ∘ e.symm) hD ((hs y).mono (prod_mono Subset.rfl hw)) _ hb
  apply h.congr
  intro p _
  simp only [Function.comp_apply, e.left_inv hy]
  rfl

include ho hd hs in
private theorem primitive_anchor [PreconnectedSpace Y] (y₀ y : Y) :
    ContDiffOn ℝ ∞ (fun s => F s y - F s y₀) U := by
  let P (z : Y) := ContDiffOn ℝ ∞ (fun s => F s z - F s y₀) U
  have hl : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    let e := chartAt V z
    have hz : z ∈ e.source := mem_chart_source _ _
    obtain ⟨W, hw, hW, hG⟩ := primitive_patch ho F hd hs z
    filter_upwards [e.open_source.mem_nhds hz,
      (e.continuousAt hz).eventually (hw.eventually_mem hW)] with w he hmem
    have hwz : ContDiffOn ℝ ∞ (fun s => F s w - F s z) U := by
      have hj : ContDiff ℝ ∞ (fun s : B => (s, e w)) := contDiff_id.prodMk contDiff_const
      apply (hG.comp hj.contDiffOn (fun _ h => ⟨h, hmem⟩)).congr
      intro s _
      change F s w - F s z = F s (e.symm (e w)) - F s z
      rw [e.left_inv he]
    apply propext
    unfold P
    constructor
    · intro h
      apply (h.sub hwz).congr
      intro s _
      abel
    · intro h
      apply (hwz.add h).congr
      intro s _
      abel
  have h₀ : P y₀ := by
    unfold P
    simp only [sub_self]
    exact contDiffOn_const
  exact Eq.mp (hl.apply_eq_of_preconnectedSpace y₀ y) h₀

include ho hd hs in
/-- The primitive anchored at a fixed fiber point is jointly smooth. -/
theorem parametric_primitive [PreconnectedSpace Y] (y₀ : Y) :
    ContMDiffOn (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,ℝ) ∞
      (fun p : B × Y => F p.1 p.2 - F p.1 y₀) (U ×ˢ Set.univ) := by
  rintro ⟨s,y⟩ ⟨hu,_⟩
  let e := chartAt V y
  have hy : y ∈ e.source := mem_chart_source _ _
  obtain ⟨W, hw, hW, hG⟩ := primitive_patch ho F hd hs y
  have he : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ e y :=
    contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hy)
  have he' : ContMDiffAt (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,B × V) ∞
      (fun p : B × Y => (p.1,e p.2)) (s,y) :=
    contMDiffAt_fst.prodMk_space (he.comp (s,y) contMDiffAt_snd)
  have h₁ := (contMDiffAt_iff_contDiffAt.mpr
    (hG.contDiffAt ((ho.prod hw).mem_nhds (show (s,e y) ∈ U ×ˢ W from ⟨hu,hW⟩)))).comp (s,y) he'
  have h₂ : ContMDiffAt (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,ℝ) ∞
      (fun p : B × Y => F p.1 y - F p.1 y₀) (s,y) :=
    (contMDiffAt_iff_contDiffAt.mpr
      ((primitive_anchor ho F hd hs y₀ y).contDiffAt (ho.mem_nhds hu))).comp (s,y) contMDiffAt_fst
  apply ContMDiffAt.contMDiffWithinAt
  apply (h₁.add h₂).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (e.open_source.eventually_mem hy)] with p hp
  change F p.1 p.2 - F p.1 y₀ =
    (F p.1 (e.symm (e p.2)) - F p.1 y) + (F p.1 y - F p.1 y₀)
  rw [e.left_inv hp]
  abel

end NonlinearBKNMorphism.Coupling
