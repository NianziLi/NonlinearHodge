import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatTensionInSheets
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatSourceChange

noncomputable section
open Filter Set NonlinearHodge.PaperGeometry
open scoped Manifold Topology ContDiff
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open NzLean.NonlinearHarmonicMetrics.Definition515
open CompactRealFormMetricDescent
namespace ComplexFiberBundle.Geometry.HarmonicMetrics

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

section Trace
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem trace_basis_frame {G : E → Bil E} {x : E}
    {n m : ℕ} (b : Module.Basis (Fin n) ℝ E) (a : Fin n → Fin n → ℝ)
    (ha : ∀ i j, ∑ k, a i k * G x (b k) (b j) = if i = j then 1 else 0)
    {e : Fin m → E} (he : SpatialFrame G x e) (T : E →ₗ[ℝ] E →ₗ[ℝ] F) :
    ∑ i, ∑ k, a i k • T (b i) (b k) = ∑ j, T (e j) (e j) := by
  let d := fun i => ∑ k, a i k • b k
  have h (i : Fin n) : (G x (d i)).toLinearMap = b.coord i := by
    apply b.ext
    intro j
    change G x (d i) (b j) = b.repr (b j) i
    simp [d,map_sum,map_smul,sum_apply,ha,Finsupp.single_apply,eq_comm]
  have hd (y : E) : (∑ i, G x (d i) y • b i) = y := by
    have h' (i : Fin n) : G x (d i) y = b.repr y i := DFunLike.congr_fun (h i) y
    simp only [h']
    exact b.sum_repr y
  calc
    _ = ∑ i, T (b i) (d i) := by simp [d,map_sum]
    _ = ∑ i, ∑ j, G x (d i) (e j) • T (b i) (e j) := by
      apply Finset.sum_congr rfl
      intro i _
      conv_lhs => rw [← he.expand (d i),map_sum]
      simp only [map_smul]
    _ = ∑ j, T (e j) (e j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have h' := congrArg (fun y => T y (e j)) (hd (e j))
      simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply] using h'

private theorem koszul_unique {g : E → Bil E} {x : E}
    (hg : DifferentiableAt ℝ g x) (hi : (g x).IsInvertible)
    {q : E → E → E → ℝ} (he : ∀ᶠ z in 𝓝 x, ∀ u v, q z u v = g z u v)
    {Γ : E → E → E} (hΓ : koszulAt q x Γ) (u v : E) :
    Γ u v = metricChristoffel g x u v := by
  have hd (a b c : E) : fderiv ℝ (fun y => q y b c) x a = fderiv ℝ g x a b c := by
    have h : (fun y => q y b c) =ᶠ[𝓝 x] fun y => g y b c :=
      he.mono fun _ h => h b c
    rw [h.fderiv_eq]
    let ev : Bil E →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ c).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) b)
    exact DFunLike.congr_fun (ev.hasFDerivAt.comp x hg.hasFDerivAt).fderiv a
  apply hi.injective
  apply ContinuousLinearMap.ext
  intro w
  have h := hΓ u v w
  rw [he.self_of_nhds,hd,hd,hd] at h
  rw [isMetricChristoffelAt_metricChristoffel hi]
  linarith

private theorem trace_center {G : E → Bil E} {M : F → Bil F}
    {x : E} {u : E → F}
    (hg : DifferentiableAt ℝ G x) (hi : (G x).IsInvertible)
    (hm : DifferentiableAt ℝ M (u x)) (hj : (M (u x)).IsInvertible)
    {q : E → E → E → ℝ} (hq : ∀ᶠ z in 𝓝 x, ∀ a b, q z a b = G z a b)
    {r : F → F → F → ℝ} (hr : ∀ᶠ z in 𝓝 (u x), ∀ a b, r z a b = M z a b)
    (ht : zeroTensionInCharts q r u x) {m : ℕ} {e : Fin m → E}
    (he : SpatialFrame G x e) :
    ∑ j, covHess (metricChristoffel G) (metricChristoffel M) u x (e j) (e j) = 0 := by
  obtain ⟨_,n,b,a,Γ,Λ,ha,hΓ,hΛ,h⟩ := ht
  have hΓ' := koszul_unique hg hi hq hΓ
  have hΛ' := koszul_unique hm hj hr hΛ
  let T : E →ₗ[ℝ] E →ₗ[ℝ] F := LinearMap.mk₂ ℝ
    (covHess (metricChristoffel G) (metricChristoffel M) u x)
    (by intros; simp [covHess,map_add]; abel)
    (by intros; simp [covHess,map_smul,smul_add,smul_sub])
    (by intros; simp [covHess,map_add]; abel)
    (by intros; simp [covHess,map_smul,smul_add,smul_sub])
  change ∑ j, T (e j) (e j) = 0
  simp only [hq.self_of_nhds] at ha
  rw [← trace_basis_frame b a ha he T]
  unfold HarmonicReduction.tension HarmonicReduction.covariantHessian at h
  simp only [hΓ',hΛ'] at h
  exact h

private theorem sheet_second {φ : E → E} {u : E → F} {x : E}
    (hp : ContDiffAt ℝ ∞ φ x) (hu : ContDiffAt ℝ ∞ u (φ x)) (a : E) :
    fderiv ℝ (fderiv ℝ (u ∘ φ)) x a a =
      fderiv ℝ u (φ x) (fderiv ℝ (fderiv ℝ φ) x a a) +
      fderiv ℝ (fderiv ℝ u) (φ x) (fderiv ℝ φ x a) (fderiv ℝ φ x a) := by
  have h := ((hp.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const a x)
  have k := (((hu.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp x (hp.differentiableAt (by simp)).hasFDerivAt).clm_apply h
  have he : (fun y => fderiv ℝ (u ∘ φ) y a) =ᶠ[𝓝 x]
      fun y => fderiv ℝ u (φ y) (fderiv ℝ φ y a) := by
    filter_upwards [(hp.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp),
      hp.continuousAt.eventually ((hu.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))]
      with y hy hy'
    rw [fderiv_comp y (hy'.differentiableAt one_ne_zero) (hy.differentiableAt one_ne_zero)]
    rfl
  have h' := (((hu.comp x hp).fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const a x)
  simpa [Function.comp_def,add_comm] using
    DFunLike.congr_fun (h'.unique (k.congr_of_eventuallyEq he)) a

private theorem sheet_change [FiniteDimensional ℝ E] {G H : E → Bil E} {M : F → Bil F}
    {φ : E → E} {x : E} (hp : ContDiffAt ℝ ∞ φ x)
    (hG : ContDiffAt ℝ ∞ G x) (hH : ContDiffAt ℝ ∞ H (φ x))
    (hi : (G x).IsInvertible) (hj : (H (φ x)).IsInvertible)
    (hs : ∀ a b, H (φ x) a b = H (φ x) b a)
    (hm : ∀ᶠ y in 𝓝 x, ∀ a b, G y a b = H (φ y) (fderiv ℝ φ y a) (fderiv ℝ φ y b))
    {u v : E → F} (hu : ContDiffAt ℝ ∞ u (φ x)) (hv : v =ᶠ[𝓝 x] u ∘ φ)
    (ht : ∀ e : Fin (Module.finrank ℝ E) → E, SpatialFrame H (φ x) e →
      ∑ i, covHess (metricChristoffel H) (metricChristoffel M) u (φ x) (e i) (e i) = 0)
    (e : Fin (Module.finrank ℝ E) → E) (he : SpatialFrame G x e) :
    ∑ i, covHess (metricChristoffel G) (metricChristoffel M) v x (e i) (e i) = 0 := by
  have hinj : Function.Injective (fderiv ℝ φ x) := by
    intro a b hab
    apply hi.injective
    apply ContinuousLinearMap.ext
    intro c
    rw [hm.self_of_nhds a c,hm.self_of_nhds b c,hab]
  have hS : Function.Surjective (fderiv ℝ φ x) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ φ x).toLinearMap)).mp hinj
  let d := fun i => fderiv ℝ φ x (e i)
  have hd : SpatialFrame H (φ x) d := by
    constructor
    · intro i
      exact (hm.self_of_nhds _ _).symm.trans (he.unit i)
    · intro i j hij
      exact (hm.self_of_nhds _ _).symm.trans (he.orth i j hij)
    · intro a
      obtain ⟨b,rfl⟩ := hS a
      simpa only [d,map_sum,map_smul,hm.self_of_nhds] using
        congrArg (fderiv ℝ φ x) (he.expand b)
  refine Eq.trans (Finset.sum_congr rfl ?_) (ht d hd)
  intro i _
  have hD := (hp.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h' := tangentChange_spray_of_metric
    (g := G) (h := H) (Γ := metricChristoffel G) (Γ' := metricChristoffel H)
    (f := φ) (p := (x,e i))
    (hG.differentiableAt (by simp)) (hH.differentiableAt (by simp))
    (hp.differentiableAt (by simp)) hD hm hs hj.injective hS (hp.isSymmSndFDerivAt (by simp))
    (isMetricChristoffelAt_metricChristoffel hi)
    (isMetricChristoffelAt_metricChristoffel hj)
  rw [tangentChange_sprayInChart _ (hp.differentiableAt (by simp)) hD] at h'
  have hΓ : fderiv ℝ (fderiv ℝ φ) x (e i) (e i) =
      fderiv ℝ φ x (metricChristoffel G x (e i) (e i)) - metricChristoffel H (φ x) (d i) (d i) := by
    have hΓ' : fderiv ℝ (fderiv ℝ φ) x (e i) (e i) -
        fderiv ℝ φ x (metricChristoffel G x (e i) (e i)) =
        -(metricChristoffel H (φ x) (d i) (d i)) := congrArg Prod.snd h'
    rw [sub_eq_iff_eq_add.mp hΓ',add_comm,sub_eq_add_neg]
  have hdf : fderiv ℝ v =ᶠ[𝓝 x] fderiv ℝ (u ∘ φ) :=
    hv.eventually_nhds.mono fun _ h => Filter.EventuallyEq.fderiv_eq h
  unfold covHess
  rw [hv.self_of_nhds,hdf.fderiv_eq,hv.fderiv_eq,sheet_second hp hu,hΓ,
    fderiv_comp x (hu.differentiableAt (by simp)) (hp.differentiableAt (by simp))]
  simp only [Function.comp_apply,ContinuousLinearMap.comp_apply,map_sub,d]
  abel

end Trace

universe u

/-- The sheetwise Koszul condition gives the ordinary trace equation in
an arbitrary source chart and every orthonormal frame at the point.
No manifold structure on the covering space is needed. -/
theorem harmonic_sheet_trace (S : ComplexManifold.{u}) [NormedSpace ℝ S.model]
    [FiniteDimensional ℝ S.model] [IsManifold 𝓘(ℝ,S.model) ∞ S.carrier]
    {D : Type u} [TopologicalSpace D] {π : D → S.carrier} (hc : IsCoveringMap π)
    {ωS g : S.carrier → Bil S.model} (hg : IsSmoothRiemannianMetric S.model g)
    (he : ∀ d u v, g d u v = ωS d u (Complex.I • v))
    {W P : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace P] [ChartedSpace W P] [IsManifold 𝓘(ℝ,W) ∞ P]
    {m : P → Bil W} (hm : IsSmoothRiemannianMetric W m)
    {v : D → P} (hv : harmonicInSheets S π ωS m v)
    {p : S.carrier} {x : S.model} (hx : x ∈ (chartAt S.model p).target)
    {τ : S.model → D} (ht : ∀ᶠ z in 𝓝 x, ContinuousAt τ z ∧
      π (τ z) = (chartAt S.model p).symm z) :
    let q := v (τ x)
    let u := fun z => chartAt W q (v (τ z))
    let ΓS := metricChristoffel (metricInChart g p) x
    let ΓT := metricChristoffel (metricInChart m q) (u x)
    ContDiffAt ℝ ∞ u x ∧ ∀ e : Fin (Module.finrank ℝ S.model) → S.model,
      SpatialFrame (metricInChart g p) x e →
      ∑ i, (fderiv ℝ (fderiv ℝ u) x (e i) (e i) +
        ΓT (fderiv ℝ u x (e i)) (fderiv ℝ u x (e i)) -
        fderiv ℝ u x (ΓS (e i) (e i))) = 0 := by
  obtain ⟨y,hy,rfl⟩ : ∃ y ∈ (chartAt S.model p).source, chartAt S.model p y = x :=
    ⟨_,(chartAt S.model p).map_target hx,(chartAt S.model p).right_inv hx⟩
  let c := chartAt S.model p
  let b := chartAt S.model y
  let x := c y
  let d := τ x
  let q := v d
  let φ := b ∘ c.symm
  have hπ : π d = y := ht.self_of_nhds.2.trans (c.left_inv hy)
  have hφ : φ x = b y := congrArg b (c.left_inv hy)
  have hy' := mem_chart_source S.model y
  have hP : ContDiffAt ℝ ∞ φ x := contDiffAt_chartTransition hy hy'
  have h := hv.2 d
  dsimp only at h
  rw [hπ] at h
  obtain ⟨σ,hσ,hb,hh⟩ := h
  let u := fun z => chartAt W q (v (σ z))
  let w := fun z => chartAt W q (v (τ z))
  have hσ' : σ (φ x) = d := by rw [hφ]; exact hσ
  have hb' : ∀ᶠ z in 𝓝 (φ x), ContinuousAt σ z ∧ π (σ z) = b.symm z := by
    rw [hφ]
    exact hb
  have hw : w =ᶠ[𝓝 x] u ∘ φ := by
    obtain ⟨U,hU,hd,hinj⟩ := hc.isLocalHomeomorph.isLocallyInjective d
    have h₀ : (σ ∘ φ) x ∈ U := by rw [Function.comp_apply,hσ']; exact hd
    have h₁ : ContinuousAt (σ ∘ φ) x := hb'.self_of_nhds.1.comp hP.continuousAt
    have h₂ : c.symm x ∈ b.source := by rw [show c.symm x = y from c.left_inv hy]; exact hy'
    filter_upwards [ht,hP.continuousAt.eventually hb',
      ht.self_of_nhds.1.eventually (hU.eventually_mem hd),h₁.eventually (hU.eventually_mem h₀),
      (c.continuousAt_symm hx).eventually (b.open_source.eventually_mem h₂)]
        with z hz hz' h₃ h₄ h₅
    have heq : τ z = σ (φ z) :=
      hinj h₃ h₄ (hz.2.trans (hz'.2.trans (b.left_inv h₅)).symm)
    exact congrArg (fun a => chartAt W q (v a)) heq
  have hu : ContDiffAt ℝ ∞ u (φ x) := by rw [hφ]; exact hh.1
  refine ⟨(hu.comp x hP).congr_of_eventuallyEq hw,?_⟩
  have hH : ContDiffAt ℝ ∞ (metricInChart g y) (φ x) := by
    rw [hφ]
    exact metricInChart_at_center hg _
  have hj : (metricInChart g y (φ x)).IsInvertible := by
    rw [hφ]
    exact metricInChart_isInvertible g hg.2.1 hy'
  apply sheet_change (G := metricInChart g p) (H := metricInChart g y)
    (M := metricInChart m q) (v := w) hP (metricInChart_smooth hg _ _ hy)
    hH (metricInChart_isInvertible g hg.2.1 hy) hj (fun _ _ => hg.1 _ _ _)
    (metricInChart_change g hy hy') hu hw
  intro e he'
  have hq : u (φ x) = chartAt W q q := congrArg (fun a => chartAt W q (v a)) hσ'
  have hp := mem_chart_source W q
  have ht₁ : DifferentiableAt ℝ (metricInChart m q) (u (φ x)) := by
    rw [hq]
    exact (metricInChart_at_center hm _).differentiableAt (by simp)
  have ht₂ : (metricInChart m q (u (φ x))).IsInvertible := by
    rw [hq]
    exact metricInChart_isInvertible m hm.2.1 hp
  have hq₁ : ∀ᶠ z in 𝓝 (φ x), ∀ a b',
      chartPairing (fun r v w => ωS r v (Complex.I • w)) y z a b' =
        metricInChart g y z a b' := by
    rw [hφ]
    filter_upwards [b.open_target.eventually_mem (b.map_source hy')] with z hz
    intro a b'
    rw [← chartPairing_eq_metricInChart g y hz]
    exact (he _ _ _).symm
  have hq₂ : ∀ᶠ z in 𝓝 (u (φ x)), ∀ a b',
      chartPairing (fun r v w => m r v w) q z a b' = metricInChart m q z a b' := by
    rw [hq]
    filter_upwards [(chartAt W q).open_target.eventually_mem
      ((chartAt W q).map_source hp)] with z hz
    exact chartPairing_eq_metricInChart m q hz
  refine trace_center (hH.differentiableAt (by simp)) hj ht₁ ht₂ hq₁ hq₂ ?_ he'
  rw [hφ]
  exact hh

end ComplexFiberBundle.Geometry.HarmonicMetrics
