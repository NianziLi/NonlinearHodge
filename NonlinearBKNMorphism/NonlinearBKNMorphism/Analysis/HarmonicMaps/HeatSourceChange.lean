import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatRiemannianCharts

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open CompactRealFormMetricDescent

set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Harmonic map heat flow in a single pair of charts at a point of space-time. -/
def SpatialEquation (G : E → Bil E) (Λ : F → F →L[ℝ] F →L[ℝ] F)
    (v : E × ℝ → F) (z : E × ℝ) : Prop :=
  ∃ c : Fin (Module.finrank ℝ E) → E, SpatialFrame G z.1 c ∧
    fderiv ℝ v z (0,1) = ∑ i, covHess (productChristoffel (metricChristoffel G)) Λ
      v z (c i,0) (c i,0)

def timeLift (φ : E → E) (z : E × ℝ) : E × ℝ := (φ z.1,z.2)

private lemma timeLift_smooth {φ : E → E} {z : E × ℝ} (hφ : ContDiffAt ℝ ∞ φ z.1) :
    ContDiffAt ℝ ∞ (timeLift φ) z :=
  (hφ.comp z contDiff_fst.contDiffAt).prodMk contDiff_snd.contDiffAt

private lemma timeLift_deriv {φ : E → E} {z : E × ℝ} (hφ : DifferentiableAt ℝ φ z.1)
    (a : E × ℝ) : fderiv ℝ (timeLift φ) z a = (fderiv ℝ φ z.1 a.1,a.2) := by
  have h₁ := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt (x := z)
  have h₂ := (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt (x := z)
  exact DFunLike.congr_fun ((hφ.hasFDerivAt.comp z h₁).prodMk h₂).fderiv a

/-- The chain rule for a spatial change of coordinates leaving time fixed. -/
private lemma precomp_second {φ : E → E} {v : E × ℝ → F} {z : E × ℝ}
    (hφ : ContDiffAt ℝ ∞ φ z.1) (hv : ContDiffAt ℝ ∞ v (timeLift φ z))
    (a b : E × ℝ) :
    fderiv ℝ (fderiv ℝ (v ∘ timeLift φ)) z a b =
      fderiv ℝ v (timeLift φ z) (fderiv ℝ (fderiv ℝ φ) z.1 a.1 b.1,0) +
      fderiv ℝ (fderiv ℝ v) (timeLift φ z)
        (fderiv ℝ φ z.1 a.1,a.2) (fderiv ℝ φ z.1 b.1,b.2) := by
  have ht := timeLift_smooth (z := z) hφ
  have h₁ : HasFDerivAt (fun y : E × ℝ => y.1)
      (ContinuousLinearMap.fst ℝ E ℝ) z :=
    (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt
  have hn := ((((hφ.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp z h₁).clm_apply (hasFDerivAt_const b.1 z)).prodMk
      (hasFDerivAt_const b.2 z)
  have hm := (((hv.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp z (ht.differentiableAt (by simp)).hasFDerivAt).clm_apply hn
  have he : (fun y => fderiv ℝ (v ∘ timeLift φ) y b) =ᶠ[𝓝 z]
      (fun y => fderiv ℝ v (timeLift φ y) (fderiv ℝ φ y.1 b.1,b.2)) := by
    have h₁' := (hv.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
    have h₂' := (ht.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
    have h₃' := (hφ.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
    filter_upwards [ht.continuousAt.eventually h₁', h₂', h₁.continuousAt.eventually h₃']
      with y hvy hty hφy
    rw [fderiv_comp y (hvy.differentiableAt one_ne_zero) (hty.differentiableAt one_ne_zero),
      ContinuousLinearMap.comp_apply, timeLift_deriv (hφy.differentiableAt one_ne_zero)]
  have hl := ((((hv.comp z ht).fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const b z))
  have e := DFunLike.congr_fun (hl.unique (hm.congr_of_eventuallyEq he)) a
  simpa [Function.comp_def, timeLift_deriv (hφ.differentiableAt (by simp)), add_comm] using e

/-- Transport a frame by an invertible metric-preserving linear map. -/
private lemma precomp_frame {G H : E → Bil E} {x y : E} {D : E →L[ℝ] E}
    (hb : Function.Bijective D) (hm : ∀ a b, G x a b = H y (D a) (D b))
    {c : Fin (Module.finrank ℝ E) → E} (hc : SpatialFrame H y c) :
    ∃ d : Fin (Module.finrank ℝ E) → E, SpatialFrame G x d ∧ ∀ i, D (d i) = c i := by
  choose d hd using fun i => hb.surjective (c i)
  refine ⟨d, ⟨?_, ?_, ?_⟩, hd⟩
  · intro i
    rw [hm, hd, hc.unit]
  · intro i j h
    rw [hm, hd, hd, hc.orth i j h]
  · intro a
    apply hb.injective
    simp only [map_sum, map_smul, hm, hd]
    exact hc.expand (D a)

/-- The second differential of the coordinate change cancels the inhomogeneous
part of the transformed Christoffel symbols. -/
private lemma precomp_hessian {G H : E → Bil E} {φ : E → E}
    {v : E × ℝ → F} {z : E × ℝ} (Λ : F → F →L[ℝ] F →L[ℝ] F)
    (hφ : ContDiffAt ℝ ∞ φ z.1) (hv : ContDiffAt ℝ ∞ v (timeLift φ z))
    (a : E)
    (ha : fderiv ℝ (fderiv ℝ φ) z.1 a a -
        fderiv ℝ φ z.1 (metricChristoffel G z.1 a a) =
      -(metricChristoffel H (φ z.1) (fderiv ℝ φ z.1 a) (fderiv ℝ φ z.1 a))) :
    covHess (productChristoffel (metricChristoffel G)) Λ
        (v ∘ timeLift φ) z (a,0) (a,0) =
      covHess (productChristoffel (metricChristoffel H)) Λ
        v (timeLift φ z) (fderiv ℝ φ z.1 a,0) (fderiv ℝ φ z.1 a,0) := by
  have ht := timeLift_smooth (z := z) hφ
  have he : (fderiv ℝ (fderiv ℝ φ) z.1 a a, (0:ℝ)) =
      (fderiv ℝ φ z.1 (metricChristoffel G z.1 a a), (0:ℝ)) -
      (metricChristoffel H (φ z.1) (fderiv ℝ φ z.1 a) (fderiv ℝ φ z.1 a), (0:ℝ)) := by
    apply Prod.ext
    · change _ = _ - _
      rw [sub_eq_iff_eq_add.mp ha]
      rw [add_comm, sub_eq_add_neg]
    · simp
  unfold covHess
  rw [precomp_second hφ hv, fderiv_comp z (hv.differentiableAt (by simp))
    (ht.differentiableAt (by simp))]
  simp only [ContinuousLinearMap.comp_apply, productChristoffel_apply,
    timeLift_deriv (hφ.differentiableAt (by simp)), Function.comp_apply, he, map_sub]
  change _ = _ - fderiv ℝ v (timeLift φ z)
    (metricChristoffel H (φ z.1) (fderiv ℝ φ z.1 a) (fderiv ℝ φ z.1 a), 0)
  abel_nf

lemma precomp_spatial {G H : E → Bil E} {φ : E → E}
    {v : E × ℝ → F} {z : E × ℝ} {Λ : F → F →L[ℝ] F →L[ℝ] F}
    (hφ : ContDiffAt ℝ ∞ φ z.1) (hv : ContDiffAt ℝ ∞ v (timeLift φ z))
    (hb : Function.Bijective (fderiv ℝ φ z.1))
    (hm : ∀ a b, G z.1 a b = H (φ z.1) (fderiv ℝ φ z.1 a) (fderiv ℝ φ z.1 b))
    (hΓ : ∀ a, fderiv ℝ (fderiv ℝ φ) z.1 a a -
        fderiv ℝ φ z.1 (metricChristoffel G z.1 a a) =
      -(metricChristoffel H (φ z.1) (fderiv ℝ φ z.1 a) (fderiv ℝ φ z.1 a)))
    (he : SpatialEquation H Λ v (timeLift φ z)) :
    SpatialEquation G Λ (v ∘ timeLift φ) z := by
  obtain ⟨c, hc, he⟩ := he
  obtain ⟨d, hd, hdc⟩ := precomp_frame hb hm hc
  refine ⟨d,hd,?_⟩
  rw [fderiv_comp z (hv.differentiableAt (by simp))
    ((timeLift_smooth hφ).differentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    timeLift_deriv (hφ.differentiableAt (by simp))]
  simp only [map_zero]
  rw [he]
  apply Finset.sum_congr rfl
  intro i _
  rw [precomp_hessian Λ hφ hv (d i) (hΓ (d i)), hdc]

variable [FiniteDimensional ℝ E]

/-- A smooth spatial local isometry preserves the heat equation by precomposition.
Positive definiteness on the source and equality of dimensions force the
differential to be invertible. -/
theorem source_isometry {G H : E → Bil E} {φ : E → E} {z : E × ℝ}
    (hφ : ContDiffAt ℝ ∞ φ z.1)
    (hG : ContDiffAt ℝ ∞ G z.1) (hH : ContDiffAt ℝ ∞ H (φ z.1))
    (hs : ∀ a b, H (φ z.1) a b = H (φ z.1) b a)
    (hp : ∀ a, a ≠ 0 → 0 < G z.1 a a)
    (hm : ∀ᶠ y in 𝓝 z.1, ∀ a b, G y a b = H (φ y) (fderiv ℝ φ y a) (fderiv ℝ φ y b))
    (v : E × ℝ → F) (Λ : F → F →L[ℝ] F →L[ℝ] F)
    (hv : ContDiffAt ℝ ∞ v (φ z.1,z.2)) (he : SpatialEquation H Λ v (φ z.1,z.2)) :
    SpatialEquation G Λ (fun w : E × ℝ => v (φ w.1,w.2)) z := by
  have hi : Function.Injective (G z.1) := by
    intro a b hab
    by_contra hn
    have hzero : G z.1 (a - b) = 0 := by rw [map_sub, hab, sub_self]
    apply (ne_of_gt (hp _ (sub_ne_zero.mpr hn)))
    rw [hzero]
    rfl
  have hD : Function.Injective (fderiv ℝ φ z.1) := by
    intro a b hab
    apply hi
    apply ContinuousLinearMap.ext
    intro c
    rw [hm.self_of_nhds a c, hm.self_of_nhds b c, hab]
  have hS : Function.Surjective (fderiv ℝ φ z.1) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ φ z.1).toLinearMap)).mp hD
  have hj : Function.Injective (H (φ z.1)) := by
    intro a b
    obtain ⟨u,rfl⟩ := hS a
    obtain ⟨v,rfl⟩ := hS b
    intro huv
    apply congrArg (fderiv ℝ φ z.1)
    apply hi
    apply ContinuousLinearMap.ext
    intro w
    rw [hm.self_of_nhds u w, hm.self_of_nhds v w, huv]
  refine precomp_spatial (G := G) (H := H) (φ := φ) (v := v) (Λ := Λ) (z := z)
    hφ hv ⟨hD,hS⟩ hm.self_of_nhds ?_ he
  intro a
  have hd := (hφ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hs' := tangentChange_spray_of_metric
    (g := G) (h := H) (Γ := metricChristoffel G) (Γ' := metricChristoffel H)
    (f := φ) (p := (z.1,a))
    (hG.differentiableAt (by simp)) (hH.differentiableAt (by simp))
    (hφ.differentiableAt (by simp)) hd hm hs hj hS (hφ.isSymmSndFDerivAt (by simp))
    (isMetricChristoffelAt_metricChristoffel (metricMap_isInvertible hi))
    (isMetricChristoffelAt_metricChristoffel (metricMap_isInvertible hj))
  rw [tangentChange_sprayInChart _ (hφ.differentiableAt (by simp)) hd] at hs'
  exact congrArg Prod.snd hs'

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X] {g : X → Bil E}

/-- Invariance of the spatial heat equation under changes of source chart.
The target coordinates and the time variable remain fixed. -/
theorem source_change (hg : IsSmoothRiemannianMetric E g) {x x' : X} {z : E × ℝ}
    (hz : z.1 ∈ (chartAt E x).target)
    (hz' : (chartAt E x).symm z.1 ∈ (chartAt E x').source)
    (v : E × ℝ → F) (Λ : F → F →L[ℝ] F →L[ℝ] F)
    (hv : ContDiffAt ℝ ∞ v z) (he : SpatialEquation (metricInChart g x) Λ v z) :
    SpatialEquation (metricInChart g x') Λ
      (fun w : E × ℝ => v (chartAt E x ((chartAt E x').symm w.1),w.2))
      (chartAt E x' ((chartAt E x).symm z.1),z.2) := by
  let p := (chartAt E x).symm z.1
  let t := (chartAt E x' p,z.2)
  let φ := chartAt E x ∘ (chartAt E x').symm
  have ha : p ∈ (chartAt E x').source := hz'
  have hb : p ∈ (chartAt E x).source := (chartAt E x).map_target hz
  have hφ : ContDiffAt ℝ ∞ φ t.1 := contDiffAt_chartTransition ha hb
  have hpt : timeLift φ t = z :=
    Prod.ext ((congrArg (chartAt E x) ((chartAt E x').left_inv ha)).trans
      ((chartAt E x).right_inv hz)) rfl
  have hH : ContDiffAt ℝ ∞ (metricInChart g x) (φ t.1) := by
    have e : φ t.1 = chartAt E x p := congrArg (chartAt E x) ((chartAt E x').left_inv ha)
    rw [e]
    exact metricInChart_smooth hg _ _ hb
  have hs : ∀ a b, metricInChart g x (φ t.1) a b = metricInChart g x (φ t.1) b a :=
    fun _ _ => hg.1 _ _ _
  change (φ t.1,t.2) = z at hpt
  exact source_isometry (G := metricInChart g x') (H := metricInChart g x) (φ := φ)
    (z := t) hφ (metricInChart_smooth hg _ _ ha) hH hs
    (chart_positive hg.2.1 x' ((chartAt E x').map_source ha))
    (metricInChart_change g ha hb) v Λ (by rw [hpt]; exact hv) (by rw [hpt]; exact he)

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
