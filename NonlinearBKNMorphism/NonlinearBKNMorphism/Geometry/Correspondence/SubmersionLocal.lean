import NonlinearBKNMorphism.Geometry.Correspondence.SubmersionIntegral
import NonlinearBKNMorphism.Geometry.Correspondence.SmoothSourcePower
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Smooth density tests in submersion coordinates

In an adapted chart the projected frame is the first component of
the source frame. To evaluate the skew contraction, transfer the test
to a chart of the balanced atlas by differentiating the transition.
The two coordinate densities differ by the absolute determinant of
that transition. Only the balanced coefficients need be smooth.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SubmersionAtlas

open MeasureTheory Filter Set Coupling.Global
open scoped Manifold ContDiff Topology

section CoordinateChange

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X]

private theorem transition {c d : OpenPartialHomeomorph X E}
    (ci : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target)
    (df : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ d d.source) :
    ContDiffOn ℝ ∞ (d ∘ c.symm) (c.symm.trans d).source :=
  contMDiffOn_iff_contDiffOn.mp (df.comp (ci.mono inter_subset_left) fun _ hz => hz.2)

private theorem smooth_det [FiniteDimensional ℝ E] {t : E} {g : E → E}
    (hg : ContDiffAt ℝ ∞ g t) (hn : (fderiv ℝ g t).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => |(fderiv ℝ g z).det|) t := by
  let b := Module.finBasis ℝ E
  have hd : ContDiffAt ℝ ∞ (fun z => (fderiv ℝ g z).det) t := by
    simp_rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
    apply KahlerMatrix.contDiffAt_det
    intro i j
    simp only [LinearMap.toMatrix_apply]
    exact (b.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp t
      ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
  exact hd.abs hn

end CoordinateChange

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [TopologicalSpace S]
    [MeasurableSpace B] [MeasurableSpace V] [MeasurableSpace X]
    {μ : Measure X} {τ : Measure B} {ν : Measure V} {f : X → S}
    {q : OpenPartialHomeomorph S B} (P : SubmersionAtlas μ τ ν f q)
    {T : VolumeAtlas μ (τ.prod ν)} {n : ℕ} (g : Balanced T n)
    (U W : X → Fin n → B × V)
    (hv : ∀ j x, x ∈ (T.patch j).chart.source → ∀ r,
      g.v j x r = D (B × V) (B × V) (T.patch j).chart x (U x r))
    (hw : ∀ j x, x ∈ (T.patch j).chart.source → ∀ r,
      g.w j x r = D (B × V) (B × V) (T.patch j).chart x (W x r))
    (hT : T.Regular)
    (hg : ∀ j k l b, b ∈ (T.patch j).chart.target → ContDiffAt ℝ ∞ (g.D j k l) b)

private def proj (a : Fin P.count) (d : OpenPartialHomeomorph X (B × V)) :
    B × V → B := Prod.fst ∘ ((P.patch a).chart ∘ d.symm)

include hT in
private theorem proj_smooth (a : Fin P.count) (j : Fin T.count) (x : X)
    (ha : x ∈ (P.patch a).chart.source) (hj : x ∈ (T.patch j).chart.source) :
    ContDiffAt ℝ ∞ (P.proj a (T.patch j).chart) ((T.patch j).chart x) := by
  let c := (P.patch a).chart
  let d := (T.patch j).chart
  have h : d x ∈ (d.symm.trans c).source := by
    refine ⟨d.map_source hj,?_⟩
    change d.symm (d x) ∈ c.source
    rwa [d.left_inv hj]
  exact contDiffAt_fst.comp _ ((transition (hT.inverse j) (P.forward a)).contDiffAt
    ((d.symm.trans c).open_source.mem_nhds h))

include hT in
private theorem proj_derivative (a : Fin P.count) (j : Fin T.count) (x : X)
    (ha : x ∈ (P.patch a).chart.source) (hj : x ∈ (T.patch j).chart.source) (v : B × V) :
    fderiv ℝ (P.proj a (T.patch j).chart) ((T.patch j).chart x)
      (D (B × V) (B × V) (T.patch j).chart x v) =
    D (B × V) B (q ∘ f) x v := by
  let d := (T.patch j).chart
  have he : P.proj a d ∘ d =ᶠ[𝓝 x] q ∘ f := by
    filter_upwards [(P.patch a).chart.open_source.eventually_mem ha,d.open_source.eventually_mem hj]
      with z hz hz'
    simp only [proj,Function.comp_apply,d.left_inv hz',P.projects a z hz]
  have e := he.mfderiv_eq (I := 𝓘(ℝ,B × V)) (I' := 𝓘(ℝ,B))
  have h := (P.proj_smooth hT a j x ha hj).differentiableAt (by simp)
  rw [mfderiv_comp x h.mdifferentiableAt (T.chart_diff j x hj), mfderiv_eq_fderiv] at e
  exact DFunLike.congr_fun e v

include hv hw hT in
private theorem eval_test (Q : B →L[ℝ] B →L[ℝ] ℝ)
    (a : Fin P.count) (j : Fin T.count) (x : X)
    (ha : x ∈ (P.patch a).chart.source) (hj : x ∈ (T.patch j).chart.source) :
    let L := D (B × V) B (q ∘ f) x
    let M := fderiv ℝ (P.proj a (T.patch j).chart) ((T.patch j).chart x)
    (∑ r, (Q (L (U x r)) (L (W x r)) - Q (L (W x r)) (L (U x r)))) =
      (T.patch j).jac x * ∑ k, ∑ l, g.D j k l ((T.patch j).chart x) *
        Q (M (T.basis k)) (M (T.basis l)) := by
  intro L M
  have h := g.inverse j x hj (Q.bilinearComp M M)
  simp only [ContinuousLinearMap.bilinearComp_apply, M,hv j x hj,hw j x hj,
    P.proj_derivative hT a j x ha hj] at h
  exact h.symm

variable [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] [BorelSpace B] [BorelSpace V]
    [τ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]

include hv hw hT hg in
/-- Every constant bilinear test on the base gives a smooth density in
the submersion atlas. The frames themselves only enter pointwise. -/
theorem smooth_test (Q : B →L[ℝ] B →L[ℝ] ℝ) :
    let u := fun x r => D (B × V) B (q ∘ f) x (U x r)
    let w := fun x r => D (B × V) B (q ∘ f) x (W x r)
    P.Smooth (fun x => ∑ r, (Q (u x r) (w x r) - Q (w x r) (u x r))) := by
  intro u w a t ht
  let c := (P.patch a).chart
  obtain ⟨j,hj⟩ := T.covers (c.symm t)
  let d := (T.patch j).chart
  let C := d ∘ c.symm
  let H := fderiv ℝ (P.proj a d) ∘ C
  let M (y : B × V) := ∑ k, ∑ l, g.D j k l (C y) * Q (H y (T.basis k)) (H y (T.basis l))
  have htr : ContDiffOn ℝ ∞ C (c.symm.trans d).source :=
    transition (P.inverse a) (hT.forward j)
  have hh : ∀ᶠ y in 𝓝 t, y ∈ (c.symm.trans d).source :=
    (c.symm.trans d).open_source.eventually_mem ⟨ht,hj⟩
  have hc := htr.contDiffAt hh
  have jac (y) (hy : y ∈ (c.symm.trans d).source) :
      (T.patch j).jac (c.symm y) = (P.patch a).jac (c.symm y) * |(fderiv ℝ C y).det| := by
    have e := (P.patch a).jac_change (T.patch j) (P.jac a) (hT.jac j)
      (htr.of_le (by simp)) _ (c.map_target hy.1) hy.2
    rw [show (P.patch a).chart (c.symm y) = y from c.right_inv hy.1] at e
    exact e
  have hn : (fderiv ℝ C t).det ≠ 0 := by
    intro h
    apply ((T.patch j).positive _ hj).ne'
    rw [jac t hh.self_of_nhds,h,abs_zero,mul_zero]
  have hH : ContDiffAt ℝ ∞ H t :=
    ((P.proj_smooth hT a j _ (c.map_target ht) hj).fderiv_right (m := ∞) (by simp)).comp t hc
  have hM : ContDiffAt ℝ ∞ M t := by
    apply ContDiffAt.sum
    intro k _
    apply ContDiffAt.sum
    intro l _
    exact ((hg j k l _ (d.map_source hj)).comp t hc).mul
      ((Q.contDiff.contDiffAt.comp t (hH.clm_apply contDiffAt_const)).clm_apply
        (hH.clm_apply contDiffAt_const))
  apply ((smooth_det hc hn).mul hM).congr_of_eventuallyEq
  filter_upwards [hh] with y hy
  have h : (∑ r, (Q (u (c.symm y) r) (w (c.symm y) r) -
      Q (w (c.symm y) r) (u (c.symm y) r))) = (T.patch j).jac (c.symm y) * M y :=
    P.eval_test g U W hv hw hT Q a j _ (c.map_target hy.1) hy.2
  change (∑ r, (Q (u (c.symm y) r) (w (c.symm y) r) -
      Q (w (c.symm y) r) (u (c.symm y) r))) / (P.patch a).jac (c.symm y) =
    |(fderiv ℝ C y).det| * M y
  rw [h,jac y hy,mul_assoc,mul_div_cancel_left₀ _ ((P.patch a).positive _ (c.map_target hy.1)).ne']

end NonlinearBKNMorphism.Bochner.SubmersionAtlas
