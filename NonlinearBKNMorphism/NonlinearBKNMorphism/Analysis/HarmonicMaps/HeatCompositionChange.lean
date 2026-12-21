import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatCompositionEquation

/-!
# Target coordinates in the local heat equation

The contraction of the covariant second derivative and the vertical
derivative transform by the same target differential. Inverting the
latter therefore gives a correction with values in the original fibre,
independent of the target chart used for the calculation.
-/
noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff

namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
open CompactRealFormMetricDescent Parabolic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E F Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y] [ChartedSpace F Y]
    [Fintype ι] [IsManifold 𝓘(ℝ,F) ∞ Y]

/-- The lower-order term computed in the target chart centred at y. -/
def chartCorrection (h : Y → Bil F) (P : E × F → Y)
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (c : ι → E) (y : Y)
    (x : E) (w : F) (A : E →L[ℝ] F) : F :=
  composeCorrection (chartAt F y ∘ P)
    (fderiv ℝ (fun v => chartAt F y (P (x,v))) w).inverse
    Γ (metricChristoffel (metricInChart h y)) c x w A

/-- At each point choose the chart at the value of P. -/
def heatCorrection (h : Y → Bil F) (P : E × F → Y)
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (c : ι → E)
    (x : E) (w : F) (A : E →L[ℝ] F) : F :=
  chartCorrection h P Γ c (P (x,w)) x w A

private lemma cancel_vertical {L L' T : F →L[ℝ] F}
    (hi : L.IsInvertible) (hi' : L'.IsInvertible) (eq : L' = T.comp L)
    (U U' : ι → F) (hs : ∀ i, U' i = T (U i)) :
    L.inverse (∑ i, U i) = L'.inverse (∑ i, U' i) := by
  have inv {B : F →L[ℝ] F} (hb : B.IsInvertible) (b : F) : B (B.inverse b) = b := by
    rcases hb with ⟨e, rfl⟩
    rw [ContinuousLinearMap.inverse_equiv]
    exact e.apply_symm_apply b
  apply hi'.injective
  rw [inv hi', eq, ContinuousLinearMap.comp_apply, inv hi, map_sum]
  exact Finset.sum_congr rfl fun i _ => (hs i).symm

private theorem transformed_summand {D D' : F → F →L[ℝ] F →L[ℝ] F}
    {v v' : E → F} {f : F → F} {z : E}
    (hv : ContDiffAt ℝ ∞ v z) (hf : ContDiffAt ℝ ∞ f (v z))
    (he : v' =ᶠ[𝓝 z] f ∘ v)
    (hc : ∀ w, fderiv ℝ (fderiv ℝ f) (v z) w w +
      D' (f (v z)) (fderiv ℝ f (v z) w) (fderiv ℝ f (v z) w) =
      fderiv ℝ f (v z) (D (v z) w w)) (b a : E) :
    fderiv ℝ (fderiv ℝ v') z b b +
      D' (v' z) (fderiv ℝ v' z b) (fderiv ℝ v' z b) - fderiv ℝ v' z a =
    fderiv ℝ f (v z) (fderiv ℝ (fderiv ℝ v) z b b +
      D (v z) (fderiv ℝ v z b) (fderiv ℝ v z b) - fderiv ℝ v z a) := by
  have hd : fderiv ℝ v' =ᶠ[𝓝 z] (fun x => (fderiv ℝ f (v x)).comp (fderiv ℝ v x)) := by
    have hv' := (hv.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
    have hf' := (hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
    filter_upwards [he.fderiv (𝕜:=ℝ),hv',hv.continuousAt.eventually hf'] with x e h₁ h₂
    rw [e]
    exact fderiv_comp _ (h₂.differentiableAt (by simp)) (h₁.differentiableAt (by simp))
  have hdf : ContDiffAt ℝ ∞ (fderiv ℝ f) (v z) := hf.fderiv_right (by simp)
  have hdv : ContDiffAt ℝ ∞ (fderiv ℝ v) z := hv.fderiv_right (by simp)
  have d := (((hdf.differentiableAt (by simp)).hasFDerivAt.comp z
    (hv.differentiableAt (by simp)).hasFDerivAt).clm_comp
      (hdv.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hd
  have dd : fderiv ℝ (fderiv ℝ v') z b b =
      fderiv ℝ f (v z) (fderiv ℝ (fderiv ℝ v) z b b) +
      fderiv ℝ (fderiv ℝ f) (v z) (fderiv ℝ v z b) (fderiv ℝ v z b) := by
    rw [d.fderiv]
    rfl
  rw [dd,hd.self_of_nhds,he.self_of_nhds]
  simp only [Function.comp_apply,ContinuousLinearMap.comp_apply,map_sub,map_add]
  rw [add_assoc,hc]

variable [FiniteDimensional ℝ F]

private lemma transition_christoffel {h : Y → Bil F} (hh : IsSmoothRiemannianMetric F h)
    {y y' q : Y} (hy : q ∈ (chartAt F y).source) (hy' : q ∈ (chartAt F y').source) :
    let f := chartAt F y' ∘ (chartAt F y).symm
    let z := chartAt F y q
    ∀ v, fderiv ℝ (fderiv ℝ f) z v v +
      metricChristoffel (metricInChart h y') (f z) (fderiv ℝ f z v) (fderiv ℝ f z v) =
      fderiv ℝ f z (metricChristoffel (metricInChart h y) z v v) := by
  let f := chartAt F y' ∘ (chartAt F y).symm
  let z := chartAt F y q
  have hf : ContDiffAt ℝ ∞ f z := contDiffAt_chartTransition hy hy'
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) z := hf.fderiv_right (by simp)
  dsimp only
  intro v
  have e := metricSpray_change h hh.1 hh.2.1 hy hy'
    (metricInChart_smooth hh y _ hy) (metricInChart_smooth hh y' _ hy') v
  rw [tangentChange_sprayInChart _ (hf.differentiableAt (by simp))
    (hd.differentiableAt (by simp))] at e
  have eq := congrArg Prod.snd e
  change fderiv ℝ (fderiv ℝ f) z v v -
    fderiv ℝ f z (metricChristoffel (metricInChart h y) z v v) =
    -(metricChristoffel (metricInChart h y') (f z) (fderiv ℝ f z v) (fderiv ℝ f z v)) at eq
  rw [sub_eq_iff_eq_add] at eq
  change fderiv ℝ (fderiv ℝ f) z v v + _ = _
  rw [eq]
  abel

/-- Computing the correction in either target chart on an overlap
gives precisely the same element of the model fibre. -/
theorem chartCorrection_eq {h : Y → Bil F} {P : E × F → Y}
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (c : ι → E) {x : E} {w : F} {y y' : Y}
    (A : E →L[ℝ] F) (hh : IsSmoothRiemannianMetric F h)
    (hP : ContMDiffAt 𝓘(ℝ,E × F) 𝓘(ℝ,F) ∞ P (x,w))
    (hy : P (x,w) ∈ (chartAt F y).source) (hy' : P (x,w) ∈ (chartAt F y').source)
    (hi : (fderiv ℝ (fun v => chartAt F y (P (x,v))) w).IsInvertible)
    (hi' : (fderiv ℝ (fun v => chartAt F y' (P (x,v))) w).IsInvertible) :
    chartCorrection h P Γ c y x w A = chartCorrection h P Γ c y' x w A := by
  let f := chartAt F y' ∘ (chartAt F y).symm
  let V := chartAt F y ∘ P
  let V' := chartAt F y' ∘ P
  have hv : ContDiffAt ℝ ∞ V (x,w) := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffOn_chart.contMDiffAt ((chartAt F y).open_source.mem_nhds hy)).comp _ hP)
  have hf : ContDiffAt ℝ ∞ f (V (x,w)) := contDiffAt_chartTransition hy hy'
  have he : V' =ᶠ[𝓝 (x,w)] f ∘ V := by
    filter_upwards [hP.continuousAt ((chartAt F y).open_source.mem_nhds hy)] with t ht
    change P t ∈ (chartAt F y).source at ht
    exact congrArg (chartAt F y') ((chartAt F y).left_inv ht).symm
  have hc : ContDiffAt ℝ ∞ (fun u : F => (x,u)) w := contDiffAt_const.prodMk contDiffAt_id
  have he' : (fun u => V' (x,u)) =ᶠ[𝓝 w] f ∘ (fun u => V (x,u)) :=
    hc.continuousAt.eventually he
  have hd : fderiv ℝ (fun u => V' (x,u)) w =
      (fderiv ℝ f (V (x,w))).comp (fderiv ℝ (fun u => V (x,u)) w) := by
    rw [he'.fderiv_eq]
    exact fderiv_comp w (hf.differentiableAt (by simp))
      ((hv.comp w hc).differentiableAt (by simp))
  unfold chartCorrection composeCorrection
  refine cancel_vertical hi hi' hd _ _ fun i => ?_
  exact transformed_summand hv hf he (transition_christoffel hh hy hy')
    (c i, A (c i)) (Γ x (c i) (c i), A (Γ x (c i) (c i)))

/-- Smoothness of the lower-order term in position, fibre coordinate
and first spatial derivative. This uses one fixed target chart on a
neighbourhood, via chart independence. -/
theorem heatCorrection_smooth {h : Y → Bil F} {P : E × F → Y}
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {c : E → ι → E} {U : Set E} {x : E}
    (w : F) (A : E →L[ℝ] F) (hh : IsSmoothRiemannianMetric F h)
    (ho : IsOpen U) (hx : x ∈ U)
    (hP : ∀ x ∈ U, ∀ w, ContMDiffAt 𝓘(ℝ,E × F) 𝓘(ℝ,F) ∞ P (x,w))
    (hi : ∀ x ∈ U, ∀ w y, P (x,w) ∈ (chartAt F y).source →
      (fderiv ℝ (fun v => chartAt F y (P (x,v))) w).IsInvertible)
    (hΓ : ContDiffAt ℝ ∞ Γ x) (hc : ∀ i, ContDiffAt ℝ ∞ (fun t => c t i) x) :
    ContDiffAt ℝ ∞ (fun p : E × F × (E →L[ℝ] F) =>
      heatCorrection h P Γ (c p.1) p.1 p.2.1 p.2.2) (x,w,A) := by
  let : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let y := P (x,w)
  let V := chartAt F y ∘ P
  let B : E × F → F →L[ℝ] F := fun p => fderiv ℝ (fun u => chartAt F y (P (p.1,u))) p.2
  have hy : P (x,w) ∈ (chartAt F y).source := mem_chart_source F y
  have hv : ContDiffAt ℝ ∞ V (x,w) := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffOn_chart.contMDiffAt ((chartAt F y).open_source.mem_nhds hy)).comp _ (hP x hx w))
  have hb : ContDiffAt ℝ ∞ B (x,w) := by
    have ht : ContDiffAt ℝ ∞ (Function.uncurry (fun p : E × F => fun u =>
        chartAt F y (P (p.1,u)))) ((x,w),w) :=
      hv.comp ((x,w),w) (f := fun p : (E × F) × F => (p.1.1,p.2)) (g := V)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact ht.fderiv contDiffAt_snd (by simp)
  have hl : ContDiffAt ℝ ∞ (fun p => (B p).inverse) (x,w) :=
    (hi x hx w y hy).contDiffAt_map_inverse.comp (x,w) (f := B) hb
  have hΛ := contDiffAt_metricChristoffel (metricInChart_smooth hh y _ hy)
    (metricInChart_isInvertible h hh.2.1 hy)
  have hs := composeCorrection_smooth A hv hl hΓ hΛ hc
  apply hs.congr_of_eventuallyEq
  have hz : ContinuousAt (fun p : E × F × (E →L[ℝ] F) => (p.1,p.2.1)) (x,w,A) :=
    continuousAt_fst.prodMk continuousAt_snd.fst
  have hp := hz ((hP x hx w).continuousAt ((chartAt F y).open_source.mem_nhds hy))
  filter_upwards [hz.fst (ho.mem_nhds hx),hp]
    with p h₁ h₂
  change p.1 ∈ U at h₁
  change P (p.1,p.2.1) ∈ (chartAt F y).source at h₂
  exact chartCorrection_eq Γ (c p.1) p.2.2 hh (hP _ h₁ _) (mem_chart_source F _) h₂
    (hi _ h₁ _ _ (mem_chart_source F _)) (hi _ h₁ _ _ h₂)

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
