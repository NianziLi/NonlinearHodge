import NonlinearBKNMorphism.Geometry.HiggsBundles.AdjointBracketNormalization
import NonlinearBKNMorphism.Geometry.HiggsBundles.PrincipalPartialFormDifference

/-!
Li–Sheng, Definition 5.3. Differentiating the principal action gives
the vertical contraction and equivariance identities for the exterior
derivative of a horizontal equivariant one-form.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.NonlinearHarmonicMetrics.PrincipalPartialFormDifference
open NzLean.NonlinearHarmonicMetrics.AdjointCovariantVariationType

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.HiggsBundles.PrincipalForms

variable {B L T S H P : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace S] [ChartedSpace B S]
  [Group H] [TopologicalSpace H] [ChartedSpace L H]
  [TopologicalSpace P] [ChartedSpace T P]

abbrev baseD (π : PrincipalAtlas ℝ B L T S H P) (p : P) : T →L[ℝ] B :=
  tangentD ℝ T B π.proj p

abbrev orbit (π : PrincipalAtlas ℝ B L T S H P) (p : P) : L →L[ℝ] T :=
  tangentD ℝ L T (fun g : H => π.act (p,g)) 1

abbrev translate (π : PrincipalAtlas ℝ B L T S H P) (g : H) (p : P) : T →L[ℝ] T :=
  tangentD ℝ T T (fun q : P => π.act (q,g)) p

lemma projection_smooth (π : PrincipalAtlas ℝ B L T S H P) :
    ContMDiff 𝓘(ℝ,T) 𝓘(ℝ,B) ∞ π.proj := π.regularProj

private lemma action_coordinates (π : PrincipalAtlas ℝ B L T S H P) (p : P) (g : H) :
    ContinuousAt π.act (p,g) ∧ ContDiffAt ℝ ∞
      (fun z : T × L => chartAt T (π.act (p,g))
        (π.act ((chartAt T p).symm z.1, (chartAt L g).symm z.2)))
      (chartAt T p p, chartAt L g g) := by
  have h := π.regularAct (p,g)
  refine ⟨h.continuousAt, ?_⟩
  have d := (contMDiffAt_iff.mp h).2
  exact d.contDiffAt (Filter.mem_of_superset Filter.univ_mem (fun w _ => ⟨w,rfl⟩))

lemma action_right (π : PrincipalAtlas ℝ B L T S H P) (p : P) (g : H) :
    ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,T) ∞ (fun q : P => π.act (q,g)) p := by
  obtain ⟨hc,hs⟩ := action_coordinates π p g
  have hp : Continuous (fun q : P => (q,g)) := continuous_id.prodMk continuous_const
  refine contMDiffAt_iff.mpr ⟨continuous_after (x := p) hp.continuousAt hc, ?_⟩
  have hi : ContDiffAt ℝ ∞ (fun z : T => (z, chartAt L g g)) (chartAt T p p) :=
    contDiffAt_id.prodMk contDiffAt_const
  have d := smooth_after hi hs
  simp only [(chartAt L g).left_inv (mem_chart_source L g)] at d
  exact d.contDiffWithinAt

lemma action_orbit (π : PrincipalAtlas ℝ B L T S H P) (p : P) :
    ContMDiffAt 𝓘(ℝ,L) 𝓘(ℝ,T) ∞ (fun g : H => π.act (p,g)) 1 := by
  obtain ⟨hc,hs⟩ := action_coordinates π p 1
  have hp : Continuous (fun g : H => (p,g)) := continuous_const.prodMk continuous_id
  refine contMDiffAt_iff.mpr ⟨continuous_after (x := (1 : H)) hp.continuousAt hc, ?_⟩
  have hi : ContDiffAt ℝ ∞ (fun z : L => (chartAt T p p,z))
      (chartAt L (1 : H) 1) := contDiffAt_const.prodMk contDiffAt_id
  have d := smooth_after hi hs
  simp only [(chartAt T p).left_inv (mem_chart_source T p)] at d
  exact d.contDiffWithinAt

private def actionPlot (π : PrincipalAtlas ℝ B L T S H P) (p : P) (g : H)
    (z : T × L) : P := π.act ((chartAt T p).symm z.1, (chartAt L g).symm z.2)

private lemma plot_center (π : PrincipalAtlas ℝ B L T S H P) (p : P) (g : H) :
    actionPlot π p g (chartAt T p p, chartAt L g g) = π.act (p,g) := by
  simp only [actionPlot, (chartAt T p).left_inv (mem_chart_source T p),
    (chartAt L g).left_inv (mem_chart_source L g)]

private lemma plot_regular (π : PrincipalAtlas ℝ B L T S H P) (p : P) (g : H) :
    ContinuousAt (actionPlot π p g) (chartAt T p p, chartAt L g g) ∧
    ContDiffAt ℝ ∞ (centered T (actionPlot π p g) (chartAt T p p, chartAt L g g))
      (chartAt T p p, chartAt L g g) := by
  let e := chartAt T p
  let k := chartAt L g
  let x := (e p, k g)
  obtain ⟨hc,hs⟩ := action_coordinates π p g
  have hf : ContinuousAt (fun z : T × L => z.1) x := continuous_fst.continuousAt
  have hsnd : ContinuousAt (fun z : T × L => z.2) x := continuous_snd.continuousAt
  have hu : ContinuousAt (fun z : T × L => e.symm z.1) x :=
    continuous_after hf (e.symm.continuousAt (e.map_source (mem_chart_source T p)))
  have hv : ContinuousAt (fun z : T × L => k.symm z.2) x :=
    continuous_after hsnd (k.symm.continuousAt (k.map_source (mem_chart_source L g)))
  constructor
  · have h : ContinuousAt π.act (e.symm (e p), k.symm (k g)) := by
      rw [e.left_inv (mem_chart_source T p), k.left_inv (mem_chart_source L g)]
      exact hc
    exact continuous_after (f := fun z : T × L => (e.symm z.1, k.symm z.2))
      (g := π.act) (x := x) (hu.prodMk hv) h
  · unfold centered
    rw [plot_center]
    exact hs

variable [IsManifold 𝓘(ℝ,T) ∞ P]

private lemma left_component (π : PrincipalAtlas ℝ B L T S H P) (p : P) (g : H)
    (z : T × L) (hz : z.1 ∈ (chartAt T p).target)
    (hd : DifferentiableAt ℝ (centered T (actionPlot π p g) z) z) (u : T) :
    fderiv ℝ (centered T (actionPlot π p g) z) z (u,0) =
      translate π ((chartAt L g).symm z.2) ((chartAt T p).symm z.1) (frame p z.1 u) := by
  let y := (chartAt T p).symm z.1
  let k := (chartAt L g).symm z.2
  have hi : HasFDerivAt (fun t : T => (t,z.2)) (ContinuousLinearMap.inl ℝ T L) z.1 :=
    (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) z.2 z.1)
  have h₁ := tangent_has ((back_smooth ℝ (p := p) hz).mdifferentiableAt (by simp))
  have h₂ := tangent_has ((action_right π y k).mdifferentiableAt (by simp))
  have h := preferred (tangent_after h₁ h₂)
  have d := hd.hasFDerivAt.comp (f := fun t : T => (t,z.2)) z.1 hi
  exact congrArg (fun D : T →L[ℝ] T => D u) (d.unique h)

private lemma right_component (π : PrincipalAtlas ℝ B L T S H P) (p : P)
    (t : T) (hd : DifferentiableAt ℝ
      (centered T (actionPlot π p 1) (t,chartAt L (1 : H) 1))
      (t,chartAt L (1 : H) 1)) (ξ : L) :
    fderiv ℝ (centered T (actionPlot π p 1) (t,chartAt L (1 : H) 1))
      (t,chartAt L (1 : H) 1) (0,ξ) = orbit π ((chartAt T p).symm t) ξ := by
  let e := chartAt L (1 : H)
  let y := (chartAt T p).symm t
  let b := e 1
  have hi : HasFDerivAt (fun w : L => (t,w)) (ContinuousLinearMap.inr ℝ T L) b :=
    (hasFDerivAt_const (𝕜 := ℝ) t b).prodMk (hasFDerivAt_id b)
  have h : HasFDerivAt (fun w => centered T (actionPlot π p 1) (t,b) (t,w))
      (orbit π y) b := by
    change HasFDerivAt (fun w => chartAt T (π.act (y,e.symm b))
      (π.act (y,e.symm w))) (orbit π y) b
    rw [show e.symm b = 1 from e.left_inv (mem_chart_source L (1 : H))]
    exact chart_derivative (action_orbit π y)
  have d := hd.hasFDerivAt.comp (f := fun w : L => (t,w)) b hi
  exact congrArg (fun D : L →L[ℝ] T => D ξ) (d.unique h)

/-- Differentiating the action in its group variable gives smooth
coordinate coefficients of the fundamental vector fields. -/
lemma orbit_in_frame (π : PrincipalAtlas ℝ B L T S H P) (p : P) :
    ∃ r : T → L →L[ℝ] T, ContDiffAt ℝ ∞ r (chartAt T p p) ∧
      ∀ᶠ q in 𝓝 p, ∀ ξ : L,
        frame p (chartAt T p q) (r (chartAt T p q) ξ) = orbit π q ξ := by
  let e := chartAt T p
  let b := chartAt L (1 : H) 1
  let f := actionPlot π p 1
  let m := centered T f (e p,b)
  let i := ContinuousLinearMap.inr ℝ T L
  let r : T → L →L[ℝ] T := fun y => (fderiv ℝ m (y,b)).comp i
  have hc : ContinuousAt f (e p,b) := (plot_regular π p 1).1
  have hm : ContDiffAt ℝ ∞ m (e p,b) := (plot_regular π p 1).2
  have hi : ContDiffAt ℝ ∞ (fun y : T => (y,b)) (e p) :=
    contDiffAt_id.prodMk contDiffAt_const
  have hj : ContDiffAt ℝ ∞ (fun _ : T => i) (e p) := contDiffAt_const
  refine ⟨r, (smooth_after hi (hm.fderiv_right (m := ∞) (by simp))).clm_comp hj, ?_⟩
  have hp : ContinuousAt (fun q : P => (e q,b)) p :=
    (e.continuousAt (mem_chart_source T p)).prodMk continuous_const.continuousAt
  have ht : f (e p,b) = p := (plot_center π p 1).trans (π.rightOne p)
  have hn : ∀ᶠ z in 𝓝 (e p,b), HasFDerivAt (centered T f z)
      ((frame (f (e p,b)) (m z)).comp (fderiv ℝ m z)) z := center_changes hc hm
  filter_upwards [hp.eventually hn, e.open_source.mem_nhds (mem_chart_source T p)]
    with q hd hq
  have hq₀ : f (e q,b) = q := by
    change π.act (e.symm (e q),(chartAt L (1 : H)).symm b) = q
    rw [e.left_inv hq, show (chartAt L (1 : H)).symm b = 1 from
      (chartAt L (1 : H)).left_inv (mem_chart_source L (1 : H)), π.rightOne]
  have hq₁ : m (e q,b) = e q := by
    unfold m centered
    rw [ht,hq₀]
  intro ξ
  have eq : fderiv ℝ (centered T f (e q,b)) (e q,b) (0,ξ) =
      orbit π (e.symm (e q)) ξ := right_component π p (e q) hd.differentiableAt ξ
  rw [hd.fderiv, ht, hq₁, e.left_inv hq] at eq
  exact eq

private lemma derivative_along {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : E → E →L[ℝ] L} {f : F → E} {x : F} {d : F →L[ℝ] E}
    {r : F → L} {k : F →L[ℝ] L}
    (hc : ContDiffAt ℝ ∞ c (f x)) (hf : HasFDerivAt f d x)
    (hr : HasFDerivAt r k x) (w : E)
    (he : (fun z => c (f z) w) =ᶠ[𝓝 x] r) (u : F) :
    fderiv ℝ c (f x) (d u) w = k u := by
  have h := (ContinuousLinearMap.apply ℝ L w).hasFDerivAt.comp x
    ((hc.differentiableAt (by simp)).hasFDerivAt.comp x hf)
  exact congrArg (fun a : F →L[ℝ] L => a u)
    ((h.congr_of_eventuallyEq he.symm).unique hr)

variable [NormedSpace ℂ L] [IsScalarTower ℝ ℂ L]
  [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [IsManifold 𝓘(ℂ,B) ∞ S] [LieGroup 𝓘(ℂ,L) ∞ H]
  {π : PrincipalAtlas ℝ B L T S H P} {θ : P → T →L[ℝ] L}

lemma adjoint_regular (h : IsAdjointOneZero π θ) (p : P) : Regular θ p :=
  regular_of_test θ p (h.1 p 0)

lemma connection_regular (A : PrincipalConnection π) (p : P) : Regular A.form p :=
  regular_of_test A.form p (A.smoothForm p 0)

private lemma action_left_values (h : IsAdjointOneZero π θ) (p : P) (g : H) :
    ∀ᶠ z in 𝓝 (chartAt T p p,chartAt L g g), ∀ v : T,
      along θ (actionPlot π p g) z (v,0) =
        inverseAd ((chartAt L g).symm z.2) (coeff θ p z.1 v) := by
  obtain ⟨hc,hs⟩ := plot_regular π p g
  have ht := (chartAt T p).map_source (mem_chart_source T p)
  have hf : ContinuousAt (fun z : T × L => z.1) (chartAt T p p,chartAt L g g) :=
    continuous_fst.continuousAt
  filter_upwards [center_changes hc hs,
    hf.eventually ((chartAt T p).open_target.mem_nhds ht)] with z hd hz
  intro v
  change θ (actionPlot π p g z) (fderiv ℝ (centered T (actionPlot π p g) z) z (v,0)) = _
  rw [left_component π p g z hz hd.differentiableAt v]
  exact h.2.2.1 ((chartAt L g).symm z.2) ((chartAt T p).symm z.1) (frame p z.1 v)

private lemma action_left_center (π : PrincipalAtlas ℝ B L T S H P) (p : P) (g : H)
    (v : T) :
    fderiv ℝ (centered T (actionPlot π p g) (chartAt T p p,chartAt L g g))
      (chartAt T p p,chartAt L g g) (v,0) = translate π g p v := by
  have hs := (plot_regular π p g).2
  have h := left_component π p g (chartAt T p p,chartAt L g g)
    ((chartAt T p).map_source (mem_chart_source T p))
    (hs.differentiableAt (by simp)) v
  simp only [(chartAt L g).left_inv (mem_chart_source L g),
    (chartAt T p).left_inv (mem_chart_source T p), frame_center,
    ContinuousLinearMap.id_apply] at h
  exact h

/-- Exterior differentiation preserves the equivariance law for a
fixed right translation. -/
theorem exterior_equivariant (h : IsAdjointOneZero π θ) (g : H) (p : P) (u v : T) :
    exteriorOne θ (π.act (p,g)) (translate π g p u) (translate π g p v) =
      inverseAd g (exteriorOne θ p u v) := by
  let a := chartAt T p p
  let b := chartAt L g g
  let f := actionPlot π p g
  let c := along θ f
  let R := inverseAd (L := L) g
  obtain ⟨hc,hs⟩ := plot_regular π p g
  obtain ⟨hk,hd⟩ := pull_info hc hs (adjoint_regular h _)
  have hi : HasFDerivAt (fun y : T => (y,b)) (ContinuousLinearMap.inl ℝ T L) a :=
    (hasFDerivAt_id a).prodMk (hasFDerivAt_const (𝕜 := ℝ) b a)
  have ha : ContDiffAt ℝ ∞ (coeff θ p) a := adjoint_regular h p
  have eval (s t : T) : fderiv ℝ c (a,b) (s,0) (t,0) =
      R (fderiv ℝ (coeff θ p) a s t) := by
    have hr := R.hasFDerivAt.comp a ((ContinuousLinearMap.apply ℝ L t).hasFDerivAt.comp a
      (ha.differentiableAt (by simp)).hasFDerivAt)
    have he : (fun y => c (y,b) (t,0)) =ᶠ[𝓝 a] fun y => R (coeff θ p y t) := by
      filter_upwards [hi.continuousAt.eventually (action_left_values h p g)] with y hy
      have e := hy t
      change c (y,b) (t,0) = inverseAd ((chartAt L g).symm b) (coeff θ p y t) at e
      rw [show (chartAt L g).symm b = g from (chartAt L g).left_inv (mem_chart_source L g)] at e
      exact e
    exact derivative_along (c := c) (f := fun y : T => (y,b)) (x := a)
      hk hi hr (t,0) he s
  have e := hd (u,0) (v,0)
  rw [plot_center, action_left_center, action_left_center] at e
  rw [e, exterior_calc (adjoint_regular h p)]
  change fderiv ℝ c (a,b) (u,0) (v,0) - fderiv ℝ c (a,b) (v,0) (u,0) =
    R (fderiv ℝ (coeff θ p) a u v - fderiv ℝ (coeff θ p) a v u)
  rw [eval, eval, map_sub]

/-- The derivative in the group direction is the derivative of inverse
conjugation. The derivative in the opposite order vanishes by horizontality. -/
theorem exterior_vertical (h : IsAdjointOneZero π θ) (p : P) (ξ : L) (v : T) :
    exteriorOne θ p (orbit π p ξ) v = -groupBracket (H := H) ξ (θ p v) := by
  let a := chartAt T p p
  let b := chartAt L (1 : H) 1
  let f := actionPlot π p 1
  let c := along θ f
  obtain ⟨hc,hs⟩ := plot_regular π p 1
  obtain ⟨hk,hd⟩ := pull_info hc hs (adjoint_regular h _)
  have hi : HasFDerivAt (fun y : T => (y,b)) (ContinuousLinearMap.inl ℝ T L) a :=
    (hasFDerivAt_id a).prodMk (hasFDerivAt_const (𝕜 := ℝ) b a)
  have hj : HasFDerivAt (fun y : L => (a,y)) (ContinuousLinearMap.inr ℝ T L) b :=
    (hasFDerivAt_const (𝕜 := ℝ) a b).prodMk (hasFDerivAt_id b)
  have h₁ : fderiv ℝ c (a,b) (0,ξ) (v,0) = -groupBracket (H := H) ξ (θ p v) := by
    have he : (fun y => c (a,y) (v,0)) =ᶠ[𝓝 b]
        fun y => inverseAd ((chartAt L (1 : H)).symm y) (θ p v) := by
      filter_upwards [hj.continuousAt.eventually (action_left_values h p (1 : H))] with y hy
      have e := hy v
      change c (a,y) (v,0) = inverseAd ((chartAt L (1 : H)).symm y)
        (coeff θ p (chartAt T p p) v) at e
      rw [coeff_center] at e
      exact e
    exact derivative_along (c := c) (f := fun y : L => (a,y)) (x := b)
      hk hj (inverseAd_derivative (H := H) (θ p v)) (v,0) he ξ
  have h₂ : fderiv ℝ c (a,b) (v,0) (0,ξ) = 0 := by
    have he : (fun y => c (y,b) (0,ξ)) =ᶠ[𝓝 a] fun _ => (0 : L) := by
      filter_upwards [hi.continuousAt.eventually (center_changes hc hs)] with y hy
      change θ (f (y,b)) (fderiv ℝ (centered T f (y,b)) (y,b) (0,ξ)) = 0
      have hm : fderiv ℝ (centered T f (y,b)) (y,b) (0,ξ) =
          orbit π ((chartAt T p).symm y) ξ :=
        right_component π p y hy.differentiableAt ξ
      rw [hm]
      have ef : f (y,b) = (chartAt T p).symm y := by
        change π.act ((chartAt T p).symm y,(chartAt L (1 : H)).symm b) = _
        rw [show (chartAt L (1 : H)).symm b = 1 from
          (chartAt L (1 : H)).left_inv (mem_chart_source L (1 : H)), π.rightOne]
      rw [ef]
      exact h.2.1 _ _
    exact derivative_along (c := c) (f := fun y : T => (y,b)) (x := a)
      hk hi (hasFDerivAt_const (𝕜 := ℝ) (0 : L) a) (0,ξ) he v
  have dr := right_component π p (chartAt T p p) (hs.differentiableAt (by simp)) ξ
  rw [(chartAt T p).left_inv (mem_chart_source T p)] at dr
  have dl : translate π 1 p v = v := by
    have he : (fun q : P => π.act (q,1)) = id := funext π.rightOne
    change tangentD ℝ T T (fun q : P => π.act (q,1)) p v = v
    rw [he]
    have d := chart_derivative (E := T) (F := T) (x := p)
      (show ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,T) ∞ (id : P → P) p from contMDiffAt_id)
    let e := chartAt T p
    have eg : (fun z => e (e.symm z)) =ᶠ[𝓝 (e p)] id := by
      filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source T p))]
        with z hz
      exact e.right_inv hz
    exact congrArg (fun D : T →L[ℝ] T => D v)
      (d.unique ((hasFDerivAt_id (𝕜 := ℝ) (e p)).congr_of_eventuallyEq eg))
  have e := hd (0,ξ) (v,0)
  rw [plot_center, π.rightOne, dr, action_left_center, dl] at e
  rw [e]
  change fderiv ℝ c (a,b) (0,ξ) (v,0) - fderiv ℝ c (a,b) (v,0) (0,ξ) = _
  rw [h₁, h₂, sub_zero]

end ComplexFiberBundle.Geometry.HiggsBundles.PrincipalForms

end