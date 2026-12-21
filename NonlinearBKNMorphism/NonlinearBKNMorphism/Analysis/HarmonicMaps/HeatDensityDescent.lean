import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFiniteBochner

/-!
# Equivariant descent of the heat densities

A smooth equivariant solution of the coordinate equation determines
nonnegative spatial energy and squared speed on the base. The proof
compares different lifts by the differentials of the two isometries.
A time translation then restricts the solution to any sliding window.
-/
noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open CompactRealFormMetricDescent

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X E Y F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y]

/-- The equation alone in arbitrary charts on a time set. -/
def HeatEquationOn (g : X → Bil E) (h : Y → Bil F) (u : X × ℝ → Y) (I : Set ℝ) : Prop :=
  ∀ (x : X) (y : Y) (z : E × ℝ),
    z ∈ (chartAt E x).target ×ˢ I →
    u ((chartAt E x).symm z.1,z.2) ∈ (chartAt F y).source →
    let P := fun w : E × ℝ => ((chartAt E x).symm w.1,w.2)
    let v := chartAt F y ∘ u ∘ P
    let G := metricInChart g x
    let D := metricInChart h y
    ∃ c : Fin (Module.finrank ℝ E) → E, SpatialFrame G z.1 c ∧
      fderiv ℝ v z (0,1) =
        ∑ i, covHess (productChristoffel (metricChristoffel G)) (metricChristoffel D)
          v z (c i,0) (c i,0)

variable {g : X → Bil E} {h : Y → Bil F} {u : X × ℝ → Y} {I : Set ℝ}

private lemma shift_deriv (r : ℝ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : E × ℝ → V) (p : E × ℝ) :
    fderiv ℝ (fun w : E × ℝ => k (w.1,w.2+r)) p = fderiv ℝ k (p.1,p.2+r) := by
  have eq : (fun w : E × ℝ => k (w.1,w.2+r)) = fun w => k (w + (0,r)) := by
    funext w
    change _ = k (w.1 + 0,w.2+r)
    rw [add_zero]
  rw [eq, fderiv_comp_add_right]
  change fderiv ℝ k (p.1 + 0,p.2+r) = _
  rw [add_zero]

/-- Restriction to a translated unit time window. -/
theorem MetricHeatFlowOn.shift {a b : X × ℝ → ℝ}
    (H : MetricHeatFlowOn g h u a b I) (ho : IsOpen I)
    (r : ℝ) (hr : ∀ t ∈ Ioo (-1:ℝ) 1, t+r ∈ I) :
    MetricHeatFlow g h (fun z => u (z.1,z.2+r))
      (fun z => a (z.1,z.2+r)) (fun z => b (z.1,z.2+r)) := by
  refine ⟨?_,?_⟩
  · intro z hz
    have hs : ContMDiff ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) ∞
        (fun p : X × ℝ => (p.1,p.2+r)) :=
      contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const)
    exact ((H.smooth.contMDiffAt ((isOpen_univ.prod ho).mem_nhds
      ⟨mem_univ _,hr _ hz.2⟩)).comp z (hs z)).contMDiffWithinAt
  intro x y z hz hy
  let P := fun w : E × ℝ => ((chartAt E x).symm w.1,w.2)
  let v := chartAt F y ∘ u ∘ P
  let f := fun w : E × ℝ => v (w.1,w.2+r)
  let G := metricInChart g x
  let D := metricInChart h y
  let z' := (z.1,z.2+r)
  obtain ⟨c,hc,he,ha,hb⟩ := H.equation x y z' ⟨hz.1,hr _ hz.2⟩ hy
  have hd : fderiv ℝ f z = fderiv ℝ v z' := shift_deriv r v z
  have hdd : fderiv ℝ (fderiv ℝ f) z = fderiv ℝ (fderiv ℝ v) z' := by
    rw [show fderiv ℝ f = fun w : E × ℝ => fderiv ℝ v (w.1,w.2+r) from funext (shift_deriv r v)]
    exact shift_deriv r (fderiv ℝ v) z
  refine ⟨c,hc,?_,?_,?_⟩
  · change fderiv ℝ f z (0,1) = ∑ i, covHess (productChristoffel (metricChristoffel G))
      (metricChristoffel D) f z (c i,0) (c i,0)
    simp only [covHess,hd,hdd]
    exact he
  · change _ = ∑ i, D (f z) (fderiv ℝ f z (c i,0)) (fderiv ℝ f z (c i,0))
    rw [hd]
    exact ha
  · change _ = D (f z) (fderiv ℝ f z (0,1)) (fderiv ℝ f z (0,1))
    rw [hd]
    exact hb

private lemma isometry_chart (g : X → Bil E) (T : X → X)
    (hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ T)
    (hi : ∀ x v w, g (T x) (chartDifferential E E T x v) (chartDifferential E E T x w) =
      g x v w)
    {p x : X} (hx : x ∈ (chartAt E p).source) :
    let f := chartAt E (T x) ∘ T ∘ (chartAt E p).symm
    let z := chartAt E p x
    DifferentiableAt ℝ f z ∧
    ∀ v w, g (T x) (fderiv ℝ f z v) (fderiv ℝ f z w) = metricInChart g p z v w := by
  let a := chartAt E x ∘ (chartAt E p).symm
  let b := chartAt E (T x) ∘ T ∘ (chartAt E x).symm
  let f := chartAt E (T x) ∘ T ∘ (chartAt E p).symm
  let z := chartAt E p x
  have h₀ := mem_chart_source E x
  have h₁ := mem_chart_source E (T x)
  have ha : HasFDerivAt a (tangentCoordChange 𝓘(ℝ,E) p x x) z := chartChange_hasFDerivAt hx h₀
  have hb : HasFDerivAt b (chartDifferential E E T x) (a z) := by
    have eq : a z = chartAt E x x := congrArg (chartAt E x) ((chartAt E p).left_inv hx)
    rw [eq]
    have hU : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x).symm (chartAt E x x) :=
      contMDiffOn_chart_symm.contMDiffAt
        ((chartAt E x).open_target.mem_nhds ((chartAt E x).map_source h₀))
    have hm : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E (T x))
        (T ((chartAt E x).symm (chartAt E x x))) := by
      rw [(chartAt E x).left_inv h₀]
      exact contMDiffOn_chart.contMDiffAt ((chartAt E (T x)).open_source.mem_nhds h₁)
    have h : ContDiffAt ℝ ∞ b (chartAt E x x) :=
      contMDiffAt_iff_contDiffAt.mp (hm.comp (chartAt E x x) ((hs _).comp (chartAt E x x) hU))
    exact (h.differentiableAt (by simp)).hasFDerivAt
  have he : f =ᶠ[𝓝 z] b ∘ a := by
    have hn := (chartAt E p).continuousAt_symm ((chartAt E p).map_source hx)
    have hx' : (chartAt E p).symm z ∈ (chartAt E x).source := by
      rw [show (chartAt E p).symm z = x from (chartAt E p).left_inv hx]
      exact h₀
    filter_upwards [hn ((chartAt E x).open_source.mem_nhds hx')] with u hu
    change (chartAt E p).symm u ∈ (chartAt E x).source at hu
    simp only [f,b,a,Function.comp_apply,(chartAt E x).left_inv hu]
  have hd := (hb.comp z ha).congr_of_eventuallyEq he
  refine ⟨hd.differentiableAt,?_⟩
  intro v w
  change g (T x) (fderiv ℝ f z v) (fderiv ℝ f z w) = metricInChart g p (chartAt E p x) v w
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hi,
    metricInChart_apply g hx]

private lemma chart_solution_smooth (ho : IsOpen I)
    (hu : ContMDiffOn ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,F) ∞ u (univ ×ˢ I))
    {p x : X} {q : Y} {t : ℝ} (hx : x ∈ (chartAt E p).source) (ht : t ∈ I)
    (hy : u (x,t) ∈ (chartAt F q).source) :
    DifferentiableAt ℝ (fun w : E × ℝ => chartAt F q (u ((chartAt E p).symm w.1,w.2)))
      (chartAt E p x,t) := by
  let z := (chartAt E p x,t)
  let P := fun w : E × ℝ => ((chartAt E p).symm w.1,w.2)
  have he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p).symm z.1 :=
    contMDiffOn_chart_symm.contMDiffAt
      ((chartAt E p).open_target.mem_nhds ((chartAt E p).map_source hx))
  have h₁ : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,E) ∞ Prod.fst z :=
    contMDiffAt_iff_contDiffAt.mpr contDiff_fst.contDiffAt
  have h₂ : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,ℝ) ∞ Prod.snd z :=
    contMDiffAt_iff_contDiffAt.mpr contDiff_snd.contDiffAt
  have hP : ContMDiffAt 𝓘(ℝ,E × ℝ) ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) ∞ P z :=
    (he.comp z h₁).prodMk h₂
  have hU : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,F) ∞ (u ∘ P) z :=
    (hu.contMDiffAt ((isOpen_univ.prod ho).mem_nhds ⟨mem_univ _,ht⟩)).comp z hP
  have hq : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F q) ((u ∘ P) z) := by
    simp only [Function.comp_apply,P,z,(chartAt E p).left_inv hx]
    exact contMDiffOn_chart.contMDiffAt ((chartAt F q).open_source.mem_nhds hy)
  exact (contMDiffAt_iff_contDiffAt.mp (hq.comp z hU)).differentiableAt (by simp)

private def centeredMap (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace E X] [ChartedSpace F Y]
    (u : X × ℝ → Y) (x : X) (t : ℝ) (w : E × ℝ) : F :=
  chartAt F (u (x,t)) (u ((chartAt E x).symm w.1,w.2))

private lemma compare_jets (g : X → Bil E) (h : Y → Bil F)
    {T : X → X} {L : Y → Y}
    (hd : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ T)
    (hi : ∀ x v w, g (T x) (chartDifferential E E T x v) (chartDifferential E E T x w) = g x v w)
    (hl : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ L)
    (hL : ∀ y v w, h (L y) (chartDifferential F F L y v) (chartDifferential F F L y w) = h y v w)
    (ho : IsOpen I)
    (hu : ContMDiffOn ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,F) ∞ u (univ ×ˢ I))
    (he : ∀ x t, t ∈ I → u (T x,t) = L (u (x,t)))
    {p x : X} {q : Y} {t : ℝ} (hx : x ∈ (chartAt E p).source) (ht : t ∈ I)
    (hy : u (x,t) ∈ (chartAt F q).source) :
    let z := (chartAt E p x,t)
    let z' := (chartAt E (T x) (T x),t)
    let v := fun w : E × ℝ => chartAt F q (u ((chartAt E p).symm w.1,w.2))
    let v' := centeredMap E F u (T x) t
    ∃ A : E →L[ℝ] E, (∀ a b, g (T x) (A a) (A b) = metricInChart g p z.1 a b) ∧
      ∀ a b, h (u (T x,t)) (fderiv ℝ v' z' (A a,b)) (fderiv ℝ v' z' (A a,b)) =
        metricInChart h q (v z) (fderiv ℝ v z (a,b)) (fderiv ℝ v z (a,b)) := by
  let z := (chartAt E p x,t)
  let z' := (chartAt E (T x) (T x),t)
  let P := fun w : E × ℝ => ((chartAt E p).symm w.1,w.2)
  let v := fun w : E × ℝ => chartAt F q (u (P w))
  let v' := centeredMap E F u (T x) t
  let R := chartAt E (T x) ∘ T ∘ (chartAt E p).symm
  let K := fun w : E × ℝ => (R w.1,w.2)
  let S := chartAt F (L (u (x,t))) ∘ L ∘ (chartAt F q).symm
  have hz : P z = (x,t) := by simp only [z,P,(chartAt E p).left_inv hx]
  have hKz : K z = z' := by simp only [K,R,Function.comp_apply,z,z',(chartAt E p).left_inv hx]
  have hvz : v z = chartAt F q (u (x,t)) := by unfold v; rw [hz]
  have hv : DifferentiableAt ℝ v z := chart_solution_smooth ho hu hx ht hy
  have hv' : DifferentiableAt ℝ v' (K z) := by
    rw [hKz]
    exact chart_solution_smooth ho hu (mem_chart_source E _) ht (mem_chart_source F _)
  obtain ⟨hR,hg'⟩ := isometry_chart g T hd hi hx
  obtain ⟨hS,hh'⟩ := isometry_chart h L hl hL hy
  change DifferentiableAt ℝ S (chartAt F q (u (x,t))) at hS
  change ∀ a b, h (L (u (x,t))) (fderiv ℝ S (chartAt F q (u (x,t))) a)
    (fderiv ℝ S (chartAt F q (u (x,t))) b) = metricInChart h q (chartAt F q (u (x,t))) a b at hh'
  rw [← hvz] at hS hh'
  have hf : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ E ℝ) z := hasFDerivAt_fst
  have h₂ : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ E ℝ) z := hasFDerivAt_snd
  have hK : HasFDerivAt K (((fderiv ℝ R z.1).comp (ContinuousLinearMap.fst ℝ E ℝ)).prod
      (ContinuousLinearMap.snd ℝ E ℝ)) z := (hR.hasFDerivAt.comp z hf).prodMk h₂
  have heq : v' ∘ K =ᶠ[𝓝 z] S ∘ v := by
    have hP : ContinuousAt P z :=
      (((chartAt E p).continuousAt_symm ((chartAt E p).map_source hx)).comp
        (x := z) continuousAt_fst).prodMk continuousAt_snd
    have h₁ : ContinuousAt (T ∘ Prod.fst ∘ P) z :=
      (hd _).continuousAt.comp (hP.fst)
    have h₃ : ContinuousAt (u ∘ P) z :=
      (hu.contMDiffAt ((isOpen_univ.prod ho).mem_nhds ⟨mem_univ _,ht⟩)).continuousAt.comp hP
    have h₄ : (T ∘ Prod.fst ∘ P) z ∈ (chartAt E (T x)).source := by
      rw [Function.comp_apply,Function.comp_apply,hz]
      exact mem_chart_source _ _
    have h₅ : (u ∘ P) z ∈ (chartAt F q).source := by rw [Function.comp_apply,hz]; exact hy
    filter_upwards [h₁ ((chartAt E (T x)).open_source.mem_nhds h₄),
      h₃ ((chartAt F q).open_source.mem_nhds h₅),hP.snd (ho.mem_nhds ht)] with w h₆ h₇ hw
    change T ((chartAt E p).symm w.1) ∈ (chartAt E (T x)).source at h₆
    change u ((chartAt E p).symm w.1,w.2) ∈ (chartAt F q).source at h₇
    change w.2 ∈ I at hw
    simp only [Function.comp_apply,v',centeredMap,K,R,S,v,P,(chartAt E (T x)).left_inv h₆,
      (chartAt F q).left_inv h₇, he x t ht, he _ _ hw]
  have d := heq.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp z hv' hK.differentiableAt,fderiv_comp z hS hv,hK.fderiv,hKz] at d
  refine ⟨fderiv ℝ R z.1,hg',?_⟩
  intro a b
  have e : fderiv ℝ v' z' (fderiv ℝ R z.1 a,b) =
      fderiv ℝ S (v z) (fderiv ℝ v z (a,b)) := DFunLike.congr_fun d (a,b)
  change h (u (T x,t)) (fderiv ℝ v' z' (fderiv ℝ R z.1 a,b))
    (fderiv ℝ v' z' (fderiv ℝ R z.1 a,b)) =
    metricInChart h q (v z) (fderiv ℝ v z (a,b)) (fderiv ℝ v z (a,b))
  rw [e,he x t ht,hh']

variable [FiniteDimensional ℝ E]

private lemma push_frame {p x : X} (hg : IsSmoothRiemannianMetric E g)
    (hx : x ∈ (chartAt E p).source) {x' : X} {A : E →L[ℝ] E}
    (hA : ∀ a b, g x' (A a) (A b) = metricInChart g p (chartAt E p x) a b)
    {c : Fin (Module.finrank ℝ E) → E}
    (hc : SpatialFrame (metricInChart g p) (chartAt E p x) c) :
    SpatialFrame (fun _ : E => g x') (chartAt E x' x') (fun i => A (c i)) := by
  have hi : Function.Injective A := by
    intro a b he
    apply metricInChart_injective g hg.2.1 hx
    apply ContinuousLinearMap.ext
    intro w
    rw [← hA,← hA,he]
  have hs : Function.Surjective A :=
    (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hi
  refine ⟨fun i => (hA _ _).trans (hc.unit i),
    fun i j h => (hA _ _).trans (hc.orth i j h),?_⟩
  intro v
  obtain ⟨w,rfl⟩ := hs v
  simp only [hA]
  simpa only [map_sum,map_smul] using congrArg A (hc.expand w)

/-- At a fixed lift the two squared norms use only the first
derivative in the two charts centred at the evaluation points. -/
private def liftValues (h : Y → Bil F) (u : X × ℝ → Y) (x : X) (t : ℝ)
    (d : Fin (Module.finrank ℝ E) → E) : ℝ × ℝ :=
  let V := fderiv ℝ (centeredMap E F u x t) (chartAt E x x,t)
  let H := h (u (x,t))
  (∑ i, H (V (d i,0)) (V (d i,0)), H (V (0,1)) (V (0,1)))

omit [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y] [FiniteDimensional ℝ E] in
private lemma value_nonneg (hh : IsSmoothRiemannianMetric F h) (u : X × ℝ → Y)
    (x : X) (t : ℝ) (d : Fin (Module.finrank ℝ E) → E) :
    0 ≤ (liftValues h u x t d).1 ∧ 0 ≤ (liftValues h u x t d).2 := by
  have hp (v : F) : 0 ≤ h (u (x,t)) v v := by
    by_cases hv : v = 0
    · simp [hv]
    exact (hh.2.1 _ _ hv).le
  dsimp only [liftValues]
  exact ⟨Finset.sum_nonneg fun _ _ => hp _,hp _⟩

private lemma value_eq (hg : IsSmoothRiemannianMetric E g) (h : Y → Bil F)
    {T : X → X} {L : Y → Y}
    (hd : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ T)
    (hi : ∀ x v w, g (T x) (chartDifferential E E T x v) (chartDifferential E E T x w) = g x v w)
    (hl : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ L)
    (hL : ∀ y v w, h (L y) (chartDifferential F F L y v) (chartDifferential F F L y w) = h y v w)
    (ho : IsOpen I)
    (hu : ContMDiffOn ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,F) ∞ u (univ ×ˢ I))
    (he : ∀ x t, t ∈ I → u (T x,t) = L (u (x,t)))
    {p x : X} {q : Y} {t : ℝ} (hx : x ∈ (chartAt E p).source) (ht : t ∈ I)
    (hy : u (x,t) ∈ (chartAt F q).source)
    {c d : Fin (Module.finrank ℝ E) → E}
    (hc : SpatialFrame (metricInChart g p) (chartAt E p x) c)
    (hd' : SpatialFrame (fun _ : E => g (T x)) (chartAt E (T x) (T x)) d) :
    let z := (chartAt E p x,t)
    let v := fun w : E × ℝ => chartAt F q (u ((chartAt E p).symm w.1,w.2))
    let H := metricInChart h q
    liftValues h u (T x) t d =
      (∑ i, H (v z) (fderiv ℝ v z (c i,0)) (fderiv ℝ v z (c i,0)),velocitySquare H v z) := by
  obtain ⟨A,hA,hv⟩ := compare_jets g h hd hi hl hL ho hu he hx ht hy
  have hf := push_frame hg hx hA hc
  let G := fun _ : E => g (T x)
  let z' := (chartAt E (T x) (T x),t)
  let v' := centeredMap E F u (T x) t
  let H' := fun _ : F => h (u (T x,t))
  let B := spatialPair H' v' (spatialDifferential v')
  have hs : ∀ a b, G z'.1 a b = G z'.1 b a := hg.1 _
  have hinv := hd'.metricInvertible hs
  have htrace := (spatialTrace_eq_frame G z'.1 d B z' d hs hd' hd' hinv).symm.trans
    (spatialTrace_eq_frame G z'.1 d B z' (fun i => A (c i)) hs hd' hf hinv)
  refine Prod.ext (htrace.trans (Finset.sum_congr rfl fun i _ => hv (c i) 0)) ?_
  have ht' := hv 0 1
  rw [map_zero] at ht'
  exact ht'

/-- The spatial and temporal squared norms descend to the base of
the equivariant problem. Transitivity on each fibre suffices. No
topology, choice of local sections or surjectivity is required on S. -/
theorem descendedHeatFlowOn {S Γ : Type*} [SMul Γ X] (π : X → S) (L : Γ → Y → Y)
    (hg : IsSmoothRiemannianMetric E g) (hh : IsSmoothRiemannianMetric F h)
    (ht : ∀ a b, π b = π a → ∃ γ : Γ, γ • a = b)
    (hd : ∀ γ : Γ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun x : X => γ • x))
    (hi : ∀ (γ : Γ) x v w, g (γ • x) (chartDifferential E E (fun x : X => γ • x) x v)
      (chartDifferential E E (fun x : X => γ • x) x w) = g x v w)
    (hl : ∀ γ, ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (L γ))
    (hL : ∀ γ y v w, h (L γ y) (chartDifferential F F (L γ) y v)
      (chartDifferential F F (L γ) y w) = h y v w)
    (ho : IsOpen I)
    (hu : ContMDiffOn ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,F) ∞ u (univ ×ˢ I))
    (he : ∀ (γ : Γ) x t, t ∈ I → u (γ • x,t) = L γ (u (x,t)))
    (hp : HeatEquationOn g h u I) :
    ∃ e q : S × ℝ → ℝ,
      MetricHeatFlowOn g h u (fun z => e (π z.1,z.2)) (fun z => q (π z.1,z.2)) I ∧
      (∀ z, 0 ≤ e z) ∧ (∀ z, 0 ≤ q z) := by
  classical
  have frames (x : X) : ∃ d : Fin (Module.finrank ℝ E) → E,
      SpatialFrame (fun _ : E => g x) (chartAt E x x) d :=
    spatialFrame_exists (hg.1 x) (hg.2.1 x)
  choose d hd' using frames
  let v : S × ℝ → ℝ × ℝ := fun z =>
    if hz : z.1 ∈ range π then
      liftValues h u (Classical.choose hz) z.2 (d (Classical.choose hz))
    else (0,0)
  have hn (z : S × ℝ) : 0 ≤ (v z).1 ∧ 0 ≤ (v z).2 := by
    unfold v
    split
    · exact value_nonneg hh u _ _ _
    · simp
  refine ⟨fun z => (v z).1, fun z => (v z).2, ⟨hu,?_⟩,fun z => (hn z).1, fun z => (hn z).2⟩
  intro p y z hz hy
  obtain ⟨c,hc,hc'⟩ := hp p y z hz hy
  refine ⟨c,hc,hc',?_⟩
  let x := (chartAt E p).symm z.1
  have hx : x ∈ (chartAt E p).source := (chartAt E p).map_target hz.1
  have hx' : chartAt E p x = z.1 := (chartAt E p).right_inv hz.1
  have hr : π x ∈ range π := ⟨x,rfl⟩
  obtain ⟨γ,hγ⟩ := ht x (Classical.choose hr) (Classical.choose_spec hr)
  have hv : v (π x,z.2) = liftValues h u (γ • x) z.2 (d (γ • x)) := by
    dsimp only [v]
    rw [dite_eq_left hr,hγ]
  have hc₀ : SpatialFrame (metricInChart g p) (chartAt E p x) c := by rw [hx']; exact hc
  have hjet := value_eq hg h (hd γ) (hi γ) (hl γ) (hL γ) ho hu (he γ)
    hx hz.2 hy hc₀ (hd' (γ • x))
  dsimp only at hjet
  rw [hx'] at hjet
  exact ⟨congrArg Prod.fst (hv.trans hjet),congrArg Prod.snd (hv.trans hjet)⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
