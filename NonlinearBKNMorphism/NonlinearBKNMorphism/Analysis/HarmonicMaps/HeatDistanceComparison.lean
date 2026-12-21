import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatMaximum
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HadamardSquaredDistanceHessian

noncomputable section
open Filter Set
open scoped ContDiff Manifold Topology
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension

namespace ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
open HeatFlow HeatFlow.Parabolic CompactRealFormMetricDescent
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

section Coordinate
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} [Fintype ι]
    {u v : E → F} {φ : F × F → ℝ} {p : E}

private lemma direction_pair (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p)
    (hf : ContDiffAt ℝ 2 φ (u p,v p)) (A : E) :
    let w := fun x => (u x,v x)
    let d := (fderiv ℝ u p A,fderiv ℝ v p A)
    fderiv ℝ (fun y => fderiv ℝ (φ ∘ w) y A) p A =
      fderiv ℝ φ (w p) (fderiv ℝ (fderiv ℝ u) p A A,fderiv ℝ (fderiv ℝ v) p A A) +
      fderiv ℝ (fderiv ℝ φ) (w p) d d := by
  intro w d
  have hw := (hu.differentiableAt (by norm_num)).hasFDerivAt.prodMk
    (hv.differentiableAt (by norm_num)).hasFDerivAt
  have hchain : (fun y => fderiv ℝ (φ ∘ w) y A) =ᶠ[𝓝 p]
      fun y => fderiv ℝ φ (w y) (fderiv ℝ u y A, fderiv ℝ v y A) := by
    filter_upwards [hu.eventually (by simp),hv.eventually (by simp),
      hw.continuousAt.eventually (hf.eventually (by simp))] with y hy hy' hφ
    have H := (hy.differentiableAt (by norm_num)).hasFDerivAt.prodMk
      (hy'.differentiableAt (by norm_num)).hasFDerivAt
    exact DFunLike.congr_fun ((hφ.differentiableAt (by norm_num)).hasFDerivAt.comp y H).fderiv A
  have hd (g : E → F) (hg : ContDiffAt ℝ 2 g p) :
      HasFDerivAt (fun y => fderiv ℝ g y A) ((fderiv ℝ (fderiv ℝ g) p).flip A) p := by
    have hc : HasFDerivAt (fun _ : E => A) (0 : E →L[ℝ] E) p := hasFDerivAt_const _ _
    simpa using (((hg.fderiv_right (m := 1) le_rfl).differentiableAt
      (by norm_num)).hasFDerivAt.clm_apply hc)
  have H := ((hf.fderiv_right (m := 1) le_rfl).differentiableAt
    (by norm_num)).hasFDerivAt.comp p hw
  rw [hchain.fderiv_eq]
  exact DFunLike.congr_fun (H.clm_apply ((hd u hu).prodMk (hd v hv))).fderiv A

private lemma pair_inequality (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p)
    (hf : ContDiffAt ℝ 2 φ (u p,v p))
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (Λ Ψ : F → F →L[ℝ] F →L[ℝ] F)
    (hc : ∀ d : F × F, fderiv ℝ φ (u p,v p) (Λ (u p) d.1 d.1,Ψ (v p) d.2 d.2) ≤
      fderiv ℝ (fderiv ℝ φ) (u p,v p) d d) (A : E) :
    let w := fun x => (u x,v x)
    fderiv ℝ φ (w p) (covHess Γ Λ u p A A,covHess Γ Ψ v p A A) ≤
      fderiv ℝ (fun q => fderiv ℝ (φ ∘ w) q A) p A -
      fderiv ℝ (φ ∘ w) p (Γ p A A) := by
  intro w
  have hw := (hu.differentiableAt (by norm_num)).hasFDerivAt.prodMk
    (hv.differentiableAt (by norm_num)).hasFDerivAt
  have hd := (hf.differentiableAt (by norm_num)).hasFDerivAt.comp p hw
  let a := (fderiv ℝ (fderiv ℝ u) p A A,fderiv ℝ (fderiv ℝ v) p A A)
  let b := (fderiv ℝ u p A,fderiv ℝ v p A)
  let c := (Λ (u p) b.1 b.1,Ψ (v p) b.2 b.2)
  let d := (fderiv ℝ u p (Γ p A A), fderiv ℝ v p (Γ p A A))
  have h₁ : fderiv ℝ (φ ∘ w) p (Γ p A A) = fderiv ℝ φ (w p) d :=
    DFunLike.congr_fun hd.fderiv _
  rw [direction_pair hu hv hf,h₁]
  change fderiv ℝ φ (w p) (a + c - d) ≤ fderiv ℝ φ (w p) a +
    fderiv ℝ (fderiv ℝ φ) (w p) b b - fderiv ℝ φ (w p) d
  rw [map_sub,map_add]
  exact sub_le_sub (add_le_add le_rfl (hc b)) le_rfl

/-- Composition of a pair of solutions with a jointly convex target function
is a scalar heat subsolution. Convexity is expressed using both Christoffel terms. -/
theorem convexPairHeat {u v : E × ℝ → F} {p : E × ℝ} (e : ι → E)
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p)
    (hf : ContDiffAt ℝ 2 φ (u p,v p))
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (Λ Ψ : F → F →L[ℝ] F →L[ℝ] F)
    (hc : ∀ d : F × F, fderiv ℝ φ (u p,v p) (Λ (u p) d.1 d.1,Ψ (v p) d.2 d.2) ≤
      fderiv ℝ (fderiv ℝ φ) (u p,v p) d d)
    (eu : fderiv ℝ u p (0,1) = ∑ i, covHess (productChristoffel Γ) Λ u p (e i,0) (e i,0))
    (ev : fderiv ℝ v p (0,1) = ∑ i, covHess (productChristoffel Γ) Ψ v p (e i,0) (e i,0)) :
    scalarHeatOperator Γ (fun y => φ (u y,v y)) p e ≤ 0 := by
  let w := fun x => (u x,v x)
  let A := fun i => (e i,(0:ℝ))
  let H := fun i => (covHess (productChristoffel Γ) Λ u p (A i) (A i),
    covHess (productChristoffel Γ) Ψ v p (A i) (A i))
  have hw := (hu.differentiableAt (by norm_num)).hasFDerivAt.prodMk
    (hv.differentiableAt (by norm_num)).hasFDerivAt
  have ht : fderiv ℝ (φ ∘ w) p (0,1) = fderiv ℝ φ (w p) (∑ i, H i) := by
    have hd := (hf.differentiableAt (by norm_num)).hasFDerivAt.comp p hw
    refine (DFunLike.congr_fun hd.fderiv _).trans (congrArg (fderiv ℝ φ (w p)) ?_)
    apply Prod.ext
    · rw [Prod.fst_sum]; exact eu
    · rw [Prod.snd_sum]; exact ev
  change scalarHeatOperator Γ (φ ∘ w) p e ≤ 0
  rw [scalarHeatOperator,sub_nonpos,ht,map_sum]
  exact Finset.sum_le_sum fun i _ => pair_inequality hu hv hf (productChristoffel Γ) Λ Ψ hc (A i)

end Coordinate

section Charts
variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    {g : X → Bil E} {h : Y → Bil F}
    {u v : X × ℝ → Y} {a b a' b' : X × ℝ → ℝ} {I : Set ℝ}

private def flowCoord (x : X) (p : E × ℝ) := ((chartAt E x).symm p.1,p.2)

private lemma smooth_in_coord (H : MetricHeatFlowOn g h u a b I)
    (ho : IsOpen I) (x : X) {p : E × ℝ} (hp : p ∈ (chartAt E x).target ×ˢ I) :
    ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,F) ∞ (u ∘ flowCoord x) p := by
  have he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x).symm p.1 :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E x).open_target.mem_nhds hp.1)
  have h₁ : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,E) ∞ Prod.fst p :=
    contMDiffAt_iff_contDiffAt.mpr contDiff_fst.contDiffAt
  have h₂ : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,ℝ) ∞ Prod.snd p :=
    contMDiffAt_iff_contDiffAt.mpr contDiff_snd.contDiffAt
  have h₃ : ContMDiffAt (𝓘(ℝ,E).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,F) ∞ u (flowCoord x p) :=
    H.smooth.contMDiffAt ((isOpen_univ.prod ho).mem_nhds ⟨mem_univ _,hp.2⟩)
  exact h₃.comp p ((he.comp p h₁).prodMk h₂)

variable [FiniteDimensional ℝ E]

private lemma eq_in_frame (hg : IsSmoothRiemannianMetric E g)
    (H : MetricHeatFlowOn g h u a b I) (ho : IsOpen I)
    (x : X) {p : E × ℝ} (hp : p ∈ (chartAt E x).target ×ˢ I)
    {e : Fin (Module.finrank ℝ E) → E} (he : SpatialFrame (metricInChart g x) p.1 e) :
    let y := u (flowCoord x p)
    let U := chartAt F y ∘ u ∘ flowCoord x
    let Γ := metricChristoffel (metricInChart g x)
    let Λ := metricChristoffel (metricInChart h y)
    ContDiffAt ℝ 2 U p ∧
      fderiv ℝ U p (0,1) = ∑ i, covHess (productChristoffel Γ) Λ U p (e i,0) (e i,0) := by
  intro y U Γ Λ
  have hy := mem_chart_source F y
  obtain ⟨c,hc,eq,_⟩ := H.equation x y p hp hy
  refine ⟨?_,eq.trans ?_⟩
  · have ha : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F y) y :=
      contMDiffOn_chart.contMDiffAt ((chartAt F y).open_source.mem_nhds hy)
    exact (contMDiffAt_iff_contDiffAt.mp (ha.comp p (smooth_in_coord H ho x hp))).of_le
      (by simp)
  · let G := metricInChart g x
    have hs : ∀ V W, G p.1 V W = G p.1 W V := (sourceOfMetric hg x).hs _ hp.1
    have hInv := he.metricInvertible hs
    let J := spatialHessian Γ Λ U
    exact (spatialTrace_eq_frame G p.1 e J p c hs he hc hInv).symm.trans
      (spatialTrace_eq_frame G p.1 e J p e hs he he hInv)

private lemma pair_chart_smooth {φ : Y × Y → ℝ}
    (hφ : ContMDiff (𝓘(ℝ,F).prod 𝓘(ℝ,F)) 𝓘(ℝ,ℝ) ∞ φ) (y z : Y) :
    ContDiffAt ℝ 2 (fun w : F × F => φ ((chartAt F y).symm w.1,(chartAt F z).symm w.2))
      (chartAt F y y,chartAt F z z) := by
  let p := (chartAt F y y,chartAt F z z)
  have he (k : Y) : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F k).symm (chartAt F k k) :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt F k).open_target.mem_nhds
      ((chartAt F k).map_source (mem_chart_source _ _)))
  have h₁ : ContMDiffAt 𝓘(ℝ,F × F) 𝓘(ℝ,F) ∞ Prod.fst p :=
    contMDiffAt_iff_contDiffAt.mpr contDiff_fst.contDiffAt
  have h₂ : ContMDiffAt 𝓘(ℝ,F × F) 𝓘(ℝ,F) ∞ Prod.snd p :=
    contMDiffAt_iff_contDiffAt.mpr contDiff_snd.contDiffAt
  have hc := ((he y).comp p h₁).prodMk ((he z).comp p h₂)
  exact (contMDiffAt_iff_contDiffAt.mp ((hφ _).comp p hc)).of_le (by simp)

private theorem chart_pair_heat (hg : IsSmoothRiemannianMetric E g)
    (H : MetricHeatFlowOn g h u a b I) (J : MetricHeatFlowOn g h v a' b' I)
    (ho : IsOpen I) {φ : Y × Y → ℝ}
    (hφ : ContMDiff (𝓘(ℝ,F).prod 𝓘(ℝ,F)) 𝓘(ℝ,ℝ) ∞ φ)
    (hc : ∀ y z : Y, ∀ d : F × F,
      let f := fun w : F × F => φ ((chartAt F y).symm w.1,(chartAt F z).symm w.2)
      let w := (chartAt F y y,chartAt F z z)
      fderiv ℝ f w (Hadamard.symbols h y w.1 d.1 d.1,Hadamard.symbols h z w.2 d.2 d.2)
        ≤ fderiv ℝ (fderiv ℝ f) w d d)
    (x : X) {p : E × ℝ} (hp : p ∈ (chartAt E x).target ×ˢ I)
    {e : Fin (Module.finrank ℝ E) → E} (he : SpatialFrame (metricInChart g x) p.1 e) :
    let B := fun w : E × ℝ => φ (u (flowCoord x w),v (flowCoord x w))
    ContDiffAt ℝ 2 B p ∧ scalarHeatOperator (metricChristoffel (metricInChart g x)) B p e ≤ 0 := by
  intro B
  let y := u (flowCoord x p)
  let z := v (flowCoord x p)
  let U := chartAt F y ∘ u ∘ flowCoord (E := E) x
  let V := chartAt F z ∘ v ∘ flowCoord (E := E) x
  let f := fun w : F × F => φ ((chartAt F y).symm w.1,(chartAt F z).symm w.2)
  have eq : B =ᶠ[𝓝 p] fun w => f (U w,V w) := by
    filter_upwards [(smooth_in_coord H ho x hp).continuousAt
      ((chartAt F y).open_source.mem_nhds (mem_chart_source F y)),
      (smooth_in_coord J ho x hp).continuousAt
      ((chartAt F z).open_source.mem_nhds (mem_chart_source F z))] with w hw hw'
    change φ (_,_) = φ ((chartAt F y).symm (chartAt F y ((u ∘ flowCoord x) w)),
      (chartAt F z).symm (chartAt F z ((v ∘ flowCoord x) w)))
    rw [(chartAt F y).left_inv hw,(chartAt F z).left_inv hw']
    rfl
  obtain ⟨hu,eu⟩ := eq_in_frame hg H ho x hp he
  obtain ⟨hv,ev⟩ := eq_in_frame hg J ho x hp he
  have hf : ContDiffAt ℝ 2 f (U p,V p) := pair_chart_smooth hφ y z
  have hdf : ContDiffAt ℝ 2 (f ∘ fun w => (U w,V w)) p := hf.comp p (hu.prodMk hv)
  exact ⟨hdf.congr_of_eventuallyEq eq,
    (scalarHeat_congr _ e eq).le.trans
      (convexPairHeat e hu hv hf _ (Hadamard.symbols h y) (Hadamard.symbols h z)
        (hc y z) eu ev)⟩

end Charts

section Densities
variable {D E Y F S : Type*} [TopologicalSpace D] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,E) ∞ D] [IsManifold 𝓘(ℝ,F) ∞ Y]
    {g : D → Bil E} {h : Y → Bil F} {I J : Set ℝ}
    {π : D → S} {u v : D × ℝ → Y}

theorem restrictHeatFlow {a b : D × ℝ → ℝ} (H : MetricHeatFlowOn g h u a b I)
    (hIJ : J ⊆ I) : MetricHeatFlowOn g h u a b J :=
  ⟨H.smooth.mono (Set.prod_mono Subset.rfl hIJ),
    fun x y z hz => H.equation x y z ⟨hz.1,hIJ hz.2⟩⟩

/-- On an open interval the map determines both densities. No smoothness of
the descended functions is assumed, and the two traces can use different frames. -/
theorem flowDensities_eq [FiniteDimensional ℝ E]
    {a b a' b' : S × ℝ → ℝ}
    (hg : IsSmoothRiemannianMetric E g) (surj : Function.Surjective π) (ho : IsOpen I)
    (H : MetricHeatFlowOn g h u (fun z => a (π z.1,z.2)) (fun z => b (π z.1,z.2)) I)
    (J : MetricHeatFlowOn g h v (fun z => a' (π z.1,z.2)) (fun z => b' (π z.1,z.2)) I)
    (eq : ∀ x t, t ∈ I → u (x,t) = v (x,t)) :
    ∀ y t, t ∈ I → a (y,t) = a' (y,t) ∧ b (y,t) = b' (y,t) := by
  intro y t ht
  obtain ⟨x,rfl⟩ := surj y
  let p := (chartAt E x x,t)
  let q := u (x,t)
  let U := chartAt F q ∘ u ∘ flowCoord (E := E) x
  let V := chartAt F q ∘ v ∘ flowCoord (E := E) x
  let G := metricInChart g x
  let D' := metricInChart h q
  have hp : p ∈ (chartAt E x).target ×ˢ I :=
    ⟨(chartAt E x).map_source (mem_chart_source _ _),ht⟩
  have hm : flowCoord x p = (x,t) := Prod.ext ((chartAt E x).left_inv (mem_chart_source _ _)) rfl
  have hu : u (flowCoord x p) ∈ (chartAt F q).source := by rw [hm];exact mem_chart_source F q
  have hv : v (flowCoord x p) ∈ (chartAt F q).source := by
    rw [hm,← eq _ _ ht]; exact mem_chart_source F q
  obtain ⟨e,he,_,ha,hb⟩ := H.equation x q p hp hu
  obtain ⟨f,hf,_,ha',hb'⟩ := J.equation x q p hp hv
  have heq : U =ᶠ[𝓝 p] V := by
    filter_upwards [(continuous_snd.tendsto p) (ho.mem_nhds (show p.2 ∈ I from ht))] with w hw
    exact congrArg (chartAt F q) (eq ((chartAt E x).symm w.1) w.2 hw)
  let M := fun A : E × ℝ → F => spatialPair D' A (spatialDifferential A)
  change a (π (flowCoord x p).1,(flowCoord x p).2) = ∑ i, M U p (e i) (e i) at ha
  change a' (π (flowCoord x p).1,(flowCoord x p).2) = ∑ i, M V p (f i) (f i) at ha'
  change b (π (flowCoord x p).1,(flowCoord x p).2) = velocitySquare D' U p at hb
  change b' (π (flowCoord x p).1,(flowCoord x p).2) = velocitySquare D' V p at hb'
  rw [hm] at ha ha' hb hb'
  have hs : ∀ v w, G p.1 v w = G p.1 w v := (sourceOfMetric hg x).hs _ hp.1
  have hinv := he.metricInvertible hs
  have hd := heq.fderiv_eq (𝕜 := ℝ)
  refine ⟨ha.trans (Eq.trans ?_ ha'.symm),hb.trans (Eq.trans ?_ hb'.symm)⟩
  · refine (spatialTrace_eq_frame G p.1 e (M U) p e hs he he hinv).symm.trans
      ((spatialTrace_eq_frame G p.1 e (M U) p f hs he hf hinv).trans ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    change D' (U p) (fderiv ℝ U p (f i,0)) (fderiv ℝ U p (f i,0)) =
      D' (V p) (fderiv ℝ V p (f i,0)) (fderiv ℝ V p (f i,0))
    rw [hd,heq.eq_of_nhds]
  · rw [velocitySquare,velocitySquare,flowVelocity,flowVelocity,hd,heq.eq_of_nhds]

end Densities

universe u
variable {S : ComplexManifold.{u}} {D : Type u} [TopologicalSpace D] {π : D → S.carrier}
  [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  {Y F : Type*} [TopologicalSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]

local instance pairFiniteDimensional : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model

/-- A scalar pair function with nonnegative joint Hessian descends to a
heat subsolution wherever its values are constant on the covering fibers.
The two solutions may arrive with different orthonormal frames. -/
theorem convexPairPointwise (hπ : IsCoveringMap π) (surj : Function.Surjective π)
    {g : D → Bil S.model} {h : Y → Bil F} {I : Set ℝ} (ho : IsOpen I)
    {u v : D × ℝ → Y} {a b a' b' : D × ℝ → ℝ}
    {φ : Y × Y → ℝ} (hφ : ContMDiff (𝓘(ℝ,F).prod 𝓘(ℝ,F)) 𝓘(ℝ,ℝ) ∞ φ)
    (hc : ∀ y z : Y, ∀ d : F × F,
      let f := fun w : F × F => φ ((chartAt F y).symm w.1,(chartAt F z).symm w.2)
      let w := (chartAt F y y,chartAt F z z)
      fderiv ℝ f w (Hadamard.symbols h y w.1 d.1 d.1,Hadamard.symbols h z w.2 d.2 d.2)
        ≤ fderiv ℝ (fderiv ℝ f) w d d)
    {w : S.carrier × ℝ → ℝ} (hw : ∀ d t, t ∈ I → w (π d,t) = φ (u (d,t),v (d,t))) :
    letI : ChartedSpace S.model D := liftedChartedSpace (S := S) hπ.isLocalHomeomorph
    letI := realManifold (S := S) hπ
    IsSmoothRiemannianMetric S.model g →
    MetricHeatFlowOn g h u a b I → MetricHeatFlowOn g h v a' b' I →
    ∀ y t, t ∈ I → ScalarHeatPoint S 0 w y t := by
  let : ChartedSpace S.model D := liftedChartedSpace (S := S) hπ.isLocalHomeomorph
  let : IsManifold 𝓘(ℝ,S.model) ∞ D := realManifold (S := S) hπ
  intro hg H J y t ht
  obtain ⟨d,rfl⟩ := surj y
  let c := chartAt S.model d
  let b := chartAt S.model (π d)
  let p := (b (π d),t)
  have hp : p ∈ c.target ×ˢ I := by
    refine ⟨?_,ht⟩
    change b (π d) ∈ c.target
    rw [show b (π d) = c d from (chart_eq (S := S) hπ d d).symm]
    exact c.map_source (mem_chart_source _ d)
  let A := sourceOfMetric hg d
  obtain ⟨e,he⟩ := A.basis p.1 hp.1
  have h := chart_pair_heat hg H J ho hφ hc d hp he
  let B := fun q : S.model × ℝ => φ (u (flowCoord d q),v (flowCoord d q))
  have hed : (fun q : S.model × ℝ => w (b.symm q.1,q.2)) =ᶠ[𝓝 p] B := by
    filter_upwards [(c.open_target.prod ho).mem_nhds hp] with q hq
    exact (congrArg (fun x => w (x,q.2)) (chart_symm (S := S) hπ d hq.1)).symm.trans
      (hw (c.symm q.1) q.2 hq.2)
  refine ⟨π d,A.Γ,e,mem_chart_source _ _,?_,?_⟩
  · exact h.1.congr_of_eventuallyEq hed
  · rw [zero_mul]
    exact (scalarHeat_congr A.Γ e hed).le.trans h.2

end ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
end
