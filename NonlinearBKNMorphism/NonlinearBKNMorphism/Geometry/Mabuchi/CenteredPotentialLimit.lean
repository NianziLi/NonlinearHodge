import NonlinearBKNMorphism.Geometry.Mabuchi.DistributionalHolomorphicDefect

/-! Componentwise centering in the weak potential construction in §5.
The local overlap and chart estimates still apply on a disconnected Y.
We propagate a shift only inside one connected component, then remove
it by the zero integral on that component. Compactness gives a uniform
bound even when no component or base point has been chosen in advance. -/
noncomputable section
open Filter MeasureTheory
open scoped Manifold Topology InnerProductSpace ENNReal
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/- A finite cover argument for L² estimates. This can be applied twice,
first with one fixed shift on a component, then without any shift on Y. -/
private lemma finite_estimate {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [T2Space X] {μ : Measure X} [IsFiniteMeasure μ]
    {ι : Type*} (f : ι → X → ℝ) (E : ι → ℝ) (hf : ∀ i, Continuous (f i))
    {S : Set X} (hS : IsCompact S)
    (hloc : ∀ x ∈ S, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ A : ℝ, ∀ i, (∫ y in U, (f i y)^2 ∂μ) ≤ A * E i) :
    ∃ K : ℝ, ∀ i, (∫ y in S, (f i y)^2 ∂μ) ≤ K * E i := by
  classical
  let good : Set X → Prop := fun W => ∃ B : ℝ, ∀ i,
    (∫ y in W, (f i y)^2 ∂μ) ≤ B * E i
  have hi (i : ι) (T : Set X) : Integrable (fun y => (f i y)^2) (μ.restrict T) :=
    integrableOn_univ.mp (((hf i).pow 2).continuousOn.integrableOn_compact isCompact_univ)
  have hunion {U V : Set X} (hU : good U) (hV : good V) : good (U ∪ V) := by
    obtain ⟨a,ha⟩ := hU
    obtain ⟨b,hb⟩ := hV
    have hm : μ.restrict (U ∪ V) ≤ μ.restrict U + μ.restrict V := by
      refine Measure.le_iff.mpr ?_
      intro T hT
      rw [add_apply, Measure.restrict_apply hT,Measure.restrict_apply hT,
        Measure.restrict_apply hT,Set.inter_union_distrib_left]
      exact measure_union_le _ _
    refine ⟨a+b,fun i => ?_⟩
    have he := integral_mono_measure hm (ae_of_all _ fun y => sq_nonneg (f i y))
      ((hi i U).add_measure (hi i V))
    rw [integral_add_measure (hi i U) (hi i V)] at he
    rw [add_mul]
    exact he.trans (add_le_add (ha i) (hb i))
  choose W hW hw hg using fun x : S => hloc x x.property
  obtain ⟨t,ht⟩ := hS.elim_finite_subcover W hW
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hw ⟨x,hx⟩⟩)
  have hfin (s : Finset S) : good (⋃ x ∈ s, W x) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, fun i => ?_⟩
      simp
    | insert x s _ ih =>
      have he : (⋃ y ∈ insert x s, W y) = W x ∪ ⋃ y ∈ s, W y := by
        ext z
        simp
      rw [he]
      exact hunion (hg x) ih
  obtain ⟨K,hK⟩ := hfin t
  exact ⟨K,fun i => (integral_mono_measure (Measure.restrict_mono ht (le_refl μ))
    (ae_of_all _ fun y => sq_nonneg (f i y)) (hi i _)).trans (hK i)⟩

private lemma centered_le_shift {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [T2Space X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f)
    (hz : (∫ x, f x ∂μ) = 0) (a : ℝ) :
    (∫ x, (f x)^2 ∂μ) ≤ ∫ x, (f x - a)^2 ∂μ := by
  have hi : Integrable f μ :=
    integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)
  have hc : Continuous (fun x => (f x)^2) := hf.pow 2
  have hi2 : Integrable (fun x => (f x)^2) μ :=
    integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)
  have he : (fun x => (f x - a)^2) =
      (fun x => (f x)^2 - (2 * a) * f x + a^2) := by
    funext x
    ring
  have hsub : Integrable (fun x => (f x)^2 - (2 * a) * f x) μ :=
    hi2.sub (hi.const_mul (2 * a))
  rw [he, integral_add hsub (integrable_const (a^2)),
    integral_sub hi2 (hi.const_mul (2 * a)), integral_const_mul, hz,
    mul_zero, sub_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg a)

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (Coord n) Y] [MeasurableSpace Y] [BorelSpace Y]
  [IsManifold 𝓘(ℂ, Coord n) 1 Y] [CompactSpace Y] [T2Space Y]

include n in
omit [CompactSpace Y] [T2Space Y] in
private lemma component_open (x : Y) : IsOpen (connectedComponent x) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨c,z,hz,rfl⟩ := patch_cover (n := n) y
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (c.openDom.mem_nhds hz)
  have hc : ContinuousOn c.param (Metric.ball z r) :=
    fun w hw => (c.hol w (hs hw)).continuousAt.continuousWithinAt
  have hi : IsPreconnected (c.param '' Metric.ball z r) :=
    (convex_ball z r).isPreconnected.image c.param hc
  have hsub := hi.subset_connectedComponent ⟨z,Metric.mem_ball_self hr,rfl⟩
  rw [connectedComponent_eq hy]
  exact mem_of_superset (param_nhds c hz (Metric.ball_mem_nhds z hr)) hsub

private lemma component_estimate {ω : Forms n Y} (hω : Kahler ω)
    {ι : Type*} (f : ι → Y → ℝ) (E : ι → ℝ)
    (hf : ∀ i, Continuous (f i)) (hE : ∀ i, 0 ≤ E i)
    (hloc : ∀ x : Y, ∃ U : Set Y, IsOpen U ∧ x ∈ U ∧
      ∃ A : ℝ, ∀ i, ∃ a : ℝ,
        (∫ y in U, (f i y - a)^2 ∂(kahlerVolume ω)) ≤ A * E i)
    (hz : ∀ i, ∀ x, (∫ y in connectedComponent x, f i y ∂kahlerVolume ω) = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ i, (∫ y, (f i y)^2 ∂kahlerVolume ω) ≤ K * E i := by
  classical
  let μ := kahlerVolume ω
  let : IsFiniteMeasure μ := volume_finite hω
  have hcomponent (p : Y) : ∃ K : ℝ, ∀ i,
      (∫ y in connectedComponent p, (f i y)^2 ∂μ) ≤ K * E i := by
    obtain ⟨U,hU,hp,A,hA⟩ := hloc p
    let a (i : ι) : ℝ := (hA i).choose
    let good : Set Y → Prop := fun W => ∃ B : ℝ, ∀ i,
      (∫ y in W, (f i y - a i)^2 ∂μ) ≤ B * E i
    have hbase : good U := ⟨A, fun i => (hA i).choose_spec⟩
    let S : Set Y := {x | ∃ W : Set Y, IsOpen W ∧ x ∈ W ∧ good W}
    have hs : IsOpen S := by
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      obtain ⟨W,hW,hxW,hgood⟩ := hx
      exact mem_of_superset (hW.mem_nhds hxW) (fun _ hy => ⟨W,hW,hy,hgood⟩)
    have hsc : IsOpen Sᶜ := by
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      change x ∉ S at hx
      obtain ⟨W,hW,hxW,B,hB⟩ := hloc x
      refine mem_of_superset (hW.mem_nhds hxW) ?_
      intro y hy
      change y ∉ S
      rintro ⟨V,hV,hyV,C,hC⟩
      apply hx
      refine ⟨W,hW,hxW,2 * B + 2 * (μ W).toReal *
        ((2 * C + 2 * B) / (μ (V ∩ W)).toReal),?_⟩
      intro i
      obtain ⟨b,hb⟩ := hB i
      exact transferSquaredDeviation hω hV hW ⟨y,hyV,hy⟩ (hf i) (hC i) hb

    have hpS : p ∈ S := ⟨U,hU,hp,hbase⟩
    have hsub : connectedComponent p ⊆ S :=
      isPreconnected_connectedComponent.subset_isClopen
        ⟨isOpen_compl_iff.mp hsc,hs⟩ ⟨p,mem_connectedComponent,hpS⟩
    obtain ⟨D,hD⟩ := finite_estimate (μ := μ) (fun i y => f i y - a i) E
      (fun i => (hf i).sub continuous_const) (isClosed_connectedComponent (x := p)).isCompact
      (fun _ hx => hsub hx)
    exact ⟨D,fun i => (centered_le_shift (μ := μ.restrict (connectedComponent p))
      (hf i) (hz i p) (a i)).trans (hD i)⟩
  obtain ⟨K,hK⟩ := finite_estimate (μ := μ) f E hf isCompact_univ
    (fun x _ => ⟨connectedComponent x,component_open (n := n) x,
      mem_connectedComponent,hcomponent x⟩)
  refine ⟨max K 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro i
  have h := hK i
  rw [Measure.restrict_univ] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hE i))

/- The next local calculation adapts the private chart bounds in
WeakPoissonForDivergence to an arbitrary family of centered functions.
None of its chartwise bounds uses connectedness. -/
private lemma patch_bounds {D B : Set (Coord n)}
    {A : Coord n → Bilinear n} (hA : LocalKahler D A)
    (hB : IsCompact B) (hne : B.Nonempty) (hs : B ⊆ D) :
    ∃ L H R : ℝ, 0 < L ∧ 0 ≤ H ∧ 0 ≤ R ∧
      (∀ z ∈ B, L ≤ symplecticDensity (A z) ∧
        symplecticDensity (A z) ≤ H) ∧
      ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
        A z (y - x) (Complex.I • (y - x)) ≤ R := by
  have hd : Continuous (fun M : Bilinear n => (formMatrix M).det) := by
    have he (i j : Fin n × Bool) :
        Continuous (fun M : Bilinear n => formMatrix M i j) := by
      have h₀ : Continuous (fun M : Bilinear n => M) := continuous_id
      have h₁ : Continuous (fun M : Bilinear n => M (realFrame n j)) :=
        h₀.clm_apply continuous_const
      exact h₁.clm_apply continuous_const
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    apply continuous_finsetSum
    intro σ _
    apply Continuous.mul continuous_const
    apply continuous_finsetProd
    intro i _
    exact he _ _
  have hρ : ContinuousOn (fun z => symplecticDensity (A z)) B :=
    hd.abs.sqrt.comp_continuousOn (hA.1.continuousOn.mono hs)
  obtain ⟨z₀,hz₀,hmin⟩ := hB.exists_isMinOn hne hρ
  obtain ⟨H,hH⟩ := hB.bddAbove_image hρ
  have hL : 0 < symplecticDensity (A z₀) :=
    (kahlerGradientIn_spec ((hA.2.2 z₀ (hs hz₀)).2.2.1)
      (0 : Coord n →L[ℝ] ℝ)).1
  let T := B ×ˢ (B ×ˢ B)
  let w : Coord n × Coord n × Coord n → Coord n := fun p => p.2.2 - p.2.1
  let J : Coord n →L[ℝ] Coord n :=
    (Complex.I • ContinuousLinearMap.id ℂ (Coord n)).restrictScalars ℝ
  have hw : Continuous w := continuous_snd.snd.sub continuous_snd.fst
  have hm : Set.MapsTo
      (Prod.fst : Coord n × Coord n × Coord n → Coord n) T D :=
    fun _ h => hs h.1
  have hc : ContinuousOn (fun p => A p.1 (w p) (J (w p))) T := by
    have h₁ : ContinuousOn (fun p : Coord n × Coord n × Coord n => A p.1) T :=
      hA.1.continuousOn.comp continuous_fst.continuousOn hm
    exact (h₁.clm_apply hw.continuousOn).clm_apply
      (J.continuous.comp hw).continuousOn
  have hT : IsCompact T := hB.prod (hB.prod hB)
  obtain ⟨R,hR⟩ := hT.bddAbove_image hc
  refine ⟨symplecticDensity (A z₀), max H 0, max R 0, hL,
    le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro z hz
    exact ⟨hmin hz, (hH ⟨z,hz,rfl⟩).trans (le_max_left _ _)⟩
  · intro x hx y hy z hz
    exact (hR ⟨(z,x,y),⟨hz,hx,hy⟩,rfl⟩).trans (le_max_left _ _)

/-- The componentwise Poincaré inequality. No hypothesis on the number
of connected components, on positive dimension, or on total volume. -/
theorem component_poincare {ω : Forms n Y} (hω : Kahler ω) :
    ∃ K : ℝ, 0 < K ∧ ∀ f : Scalar n Y,
      (∀ x, (∫ y in connectedComponent x, f.val y ∂kahlerVolume ω) = 0) →
      (∫ y, (f.val y)^2 ∂kahlerVolume ω) ≤ K * ‖poissonTestGrad hω f‖^2 := by
  let P (f : Scalar n Y) := ∀ x, (∫ y in connectedComponent x, f.val y ∂kahlerVolume ω) = 0
  let F : Subtype P → Y → ℝ := fun i => i.val.val
  let G (i : Subtype P) := (poissonGrad hω i.val).val
  let e (i : Subtype P) := poissonMetric ω (G i) (G i)
  let E (i : Subtype P) := ∫ y, e i y ∂kahlerVolume ω
  let : IsFiniteMeasure (kahlerVolume ω) := volume_finite hω
  have hf (i : Subtype P) : Continuous (F i) := i.val.property.1
  have hn (i : Subtype P) (y : Y) : 0 ≤ e i y :=
    poissonMetric_self_nonneg hω (poissonGrad hω i.val).property.1 y
  have he (i : Subtype P) : Continuous (e i) :=
    continuous_poissonMetric hω (poissonGrad hω i.val).property.1 (poissonGrad hω i.val).property.1
      (poissonGrad hω i.val).property.2.1 (poissonGrad hω i.val).property.2.1
  have hpatch (i : Subtype P) (c : Patch n Y) (z) (hz : z ∈ c.dom) :
      e i (c.param z) = ω c z (poissonGradientIn ω (F i) c z)
        (Complex.I • poissonGradientIn ω (F i) c z) := by
    unfold e G
    rw [poissonMetric_in_patch hω (poissonGrad hω i.val).property.1
      (poissonGrad hω i.val).property.1 c z hz,poissonGrad_in_patch hω i.val c z hz]
  have hE (i : Subtype P) : 0 ≤ E i := integral_nonneg (hn i)
  have hloc : ∀ x : Y, ∃ U : Set Y, IsOpen U ∧ x ∈ U ∧
      ∃ A : ℝ, ∀ i : Subtype P, ∃ a : ℝ,
        (∫ y in U, (F i y - a)^2 ∂(kahlerVolume ω)) ≤ A * E i := by
    intro x
    obtain ⟨c,z,hz,rfl⟩ := patch_cover (n := n) x
    obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (c.openDom.mem_nhds hz)
    let B := Metric.closedBall z r
    let U := interior (c.param '' B)
    have hB : IsCompact B := isCompact_closedBall z r
    have hconv : Convex ℝ B := convex_closedBall z r
    have hne : B.Nonempty := ⟨z,Metric.mem_closedBall_self hr.le⟩
    have hx : c.param z ∈ U := mem_interior_iff_mem_nhds.mpr
      (param_nhds c hz (Metric.closedBall_mem_nhds z hr))
    obtain ⟨L,H,R,hL,hH,hR,hρ,hmetric⟩ :=
      patch_bounds (hω.1 c) hB hne hs
    refine ⟨U,isOpen_interior,hx,
      H * (2 * ((R / L) / ((1 / 2 : ℝ) ^ Module.finrank ℝ (Coord n)))),?_⟩
    intro i
    have hsm (w : Coord n) (hw : w ∈ B) :=
      i.val.property.2 c w (hs hw)
    have hd (w : Coord n) (hw : w ∈ B) :
        DifferentiableAt ℝ (F i ∘ c.param) w :=
      (hsm w hw).differentiableAt (by simp)
    have hdf : ContinuousOn (fderiv ℝ (F i ∘ c.param)) B := by
      intro w hw
      exact ((hsm w hw).continuousAt_fderiv (by simp)).continuousWithinAt
    have hb : ∀ u ∈ B, ∀ v ∈ B, ∀ w ∈ B,
        (fderiv ℝ (F i ∘ c.param) w (v - u))^2 ≤ R * e i (c.param w) := by
      intro u hu v hv w hw
      apply le_trans _ (mul_le_mul_of_nonneg_right
        (hmetric u hu v hv w hw) (hn i (c.param w)))
      rw [hpatch i c w (hs hw)]
      exact kahlerDifferential_sq_le (hω.1 c) (hs hw)
        (fderiv ℝ (F i ∘ c.param) w) (v - u)
    obtain ⟨a,ha⟩ := kahlerChartSquaredDeviation hω c hB hconv hs
      hL hH hR hρ (hf i) (he i) (hn i) hd hdf hb
    refine ⟨a,le_trans ?_ ha⟩
    have hc : Continuous (fun y => (F i y - a)^2) :=
      ((hf i).sub continuous_const).pow 2
    have hi : Integrable (fun y => (F i y - a)^2)
        ((kahlerVolume ω).restrict (c.param '' B)) :=
      integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)
    exact integral_mono_measure
      (Measure.restrict_mono (show U ⊆ c.param '' B from interior_subset)
        (le_refl (kahlerVolume ω)))
      (ae_of_all _ fun y => sq_nonneg (F i y - a)) hi

  obtain ⟨K,hK,hg⟩ := component_estimate hω F E hf hE hloc (fun i => i.property)
  refine ⟨K,hK,?_⟩
  intro f hz
  rw [← real_inner_self_eq_norm_sq]
  change _ ≤ K * ⟪poissonL2In hω (poissonGrad hω f),poissonL2In hω (poissonGrad hω f)⟫_ℝ
  rw [poissonL2In_inner]
  exact hg ⟨f,hz⟩

end ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
end

noncomputable section
open Filter MeasureTheory
open scoped ContDiff Manifold Topology InnerProductSpace ENNReal
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
  [CompactSpace Y] [T2Space Y] {A : Forms n Y}

/-- Normalize by the genuine primitive of the differential of u.
The primitive operator subtracts a constant on each component and
therefore preserves both first and mixed second derivatives. -/
lemma center_scalar (hA : Kahler A) (u : Scalar n Y) :
    ∃ v : Scalar n Y, (∀ x, (∫ y in connectedComponent x, v.val y ∂kahlerVolume A) = 0) ∧
      (∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, ddc v.val c z a b = ddc u.val c z a b) ∧
      poissonGrad hA v = poissonGrad hA u := by
  obtain ⟨N,hN,_⟩ := (normalizedPrimitiveNaturality A hA).1
  let g : smoothFunctions n Y := ⟨u.val,u.property.1,fun c z hz =>
    (u.property.2 c z hz).contDiffWithinAt⟩
  let w := N (realDifferential.rangeRestrict g)
  have hw : SmoothPotential (n := n) w.val := w.property
  let v : Scalar n Y := ⟨w.val,hw.1,fun c z hz => (hw.2 c).contDiffAt (c.openDom.mem_nhds hz)⟩
  have he : realDifferential w = realDifferential g :=
    (hN (realDifferential.rangeRestrict g)).1
  refine ⟨v,(hN (realDifferential.rangeRestrict g)).2,?_,?_⟩
  · intro c z hz a b
    exact congrFun (congrFun (congrFun (congrFun (ddC_congr he) c) ⟨z,hz⟩) a) b
  apply Subtype.ext
  funext c z
  by_cases hz : z ∈ c.dom
  · rw [poissonGrad_in_patch hA v c z hz,poissonGrad_in_patch hA u c z hz]
    exact congrArg (kahlerGradientIn (A c z)) (congrFun (congrFun he c) ⟨z,hz⟩)
  rw [(poissonGrad hA v).property.2.2 c z hz,(poissonGrad hA u).property.2.2 c z hz]

private lemma dist_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    dist (hf.toLp f) (hg.toLp g) ^ 2 = ∫ y, (f y - g y)^2 ∂μ := by
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g),hf.coeFn_toLp,hg.coeFn_toLp]
    with x hx hx' hx''
  rw [hx,Pi.sub_apply,hx',hx'',real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

private lemma cauchy_of_square {X Z : Type*} [MetricSpace X] [MetricSpace Z]
    {a : ℕ → X} {s : ℕ → Z} {K : ℝ} (hK : 0 < K) (ht : CauchySeq s)
    (hdist : ∀ i j, dist (a i) (a j) ^ 2 ≤ K * dist (s i) (s j) ^ 2) :
    CauchySeq a := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hk : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht
    (ε / Real.sqrt K) (div_pos hε hk)
  refine ⟨N,?_⟩
  intro i hi j hj
  have hlt := (lt_div_iff₀ hk).mp (hN i hi j hj)
  have hn : 0 ≤ dist (s i) (s j) * Real.sqrt K :=
    mul_nonneg dist_nonneg hk.le
  have hsq : (dist (s i) (s j) * Real.sqrt K)^2 < ε^2 := by
    rw [pow_two, pow_two]
    exact mul_self_lt_mul_self hn hlt
  rw [mul_pow, Real.sq_sqrt hK.le, mul_comm _ K] at hsq
  exact lt_of_not_ge (fun h =>
    (not_le.mpr ((hdist i j).trans_lt hsq)) (pow_le_pow_left₀ hε.le h 2))

/-- For the sequence of approximate solutions, choose componentwise mean-zero
representatives. Their gradients and ddᶜ are unchanged, and the
representatives converge in the ordinary scalar L² space for the
Kähler volume on Y. No change of subsequence is needed. -/
theorem centeredPotentialLimit (hA : Kahler A) (u : ℕ → Scalar n Y)
    (h : CauchySeq (fun i => poissonTestGrad hA (u i))) :
    ∃ (v : ℕ → Scalar n Y) (f : Y → ℝ),
      (∀ i, (∀ x, (∫ y in connectedComponent x, (v i).val y ∂kahlerVolume A) = 0) ∧
        (∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
          ddc (v i).val c z a b = ddc (u i).val c z a b) ∧
        poissonGrad hA (v i) = poissonGrad hA (u i)) ∧
      MemLp f 2 (kahlerVolume A) ∧
      Tendsto (fun i => eLpNorm ((v i).val - f) 2 (kahlerVolume A)) atTop (𝓝 0) := by
  choose v hv using fun i => center_scalar hA (u i)
  let μ := kahlerVolume A
  let : IsFiniteMeasure μ := volume_finite hA
  obtain ⟨K,hK,hP⟩ := component_poincare hA
  have hm (i) : MemLp (v i).val 2 μ :=
    (v i).property.1.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let a := fun i => (hm i).toLp (v i).val
  have hgrad (i) : poissonTestGrad hA (v i) = poissonTestGrad hA (u i) :=
    congrArg (poissonL2In hA) (hv i).2.2
  have hc : CauchySeq a := by
    apply cauchy_of_square hK h
    intro i j
    have hz (x : Y) :
        (∫ y in connectedComponent x, (v i - v j).val y ∂kahlerVolume A) = 0 := by
      change (∫ y in connectedComponent x, (v i).val y - (v j).val y ∂kahlerVolume A) = 0
      rw [integral_sub (poissonIntegrable hA (v i).property.1).integrableOn
        (poissonIntegrable hA (v j).property.1).integrableOn, (hv i).1 x,(hv j).1 x,sub_zero]
    have hb := hP (v i - v j) hz
    rw [map_sub,hgrad i,hgrad j,← dist_eq_norm] at hb
    rw [show dist (a i) (a j) ^ 2 = _ from dist_integral (hm i) (hm j)]
    exact hb
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v,f,hv,Lp.memLp f,?_⟩
  apply ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' a f).mp hf).congr'
  refine Eventually.of_forall (fun i => eLpNorm_congr_ae ?_)
  exact (hm i).coeFn_toLp.sub (Filter.EventuallyEq.rfl)

end ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
end
