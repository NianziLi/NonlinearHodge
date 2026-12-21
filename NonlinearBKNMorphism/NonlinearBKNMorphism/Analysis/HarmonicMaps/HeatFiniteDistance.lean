import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatMaximum
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HadamardSquaredDistanceHessian

noncomputable section
open Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension
namespace ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
open HeatFlow HeatFlow.Parabolic CompactRealFormMetricDescent
open Hadamard.GeodesicallyComplete

set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6

section Tracks

variable {X E Y F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y]
    {g : X → Bil E} {h : Y → Bil F} {u : X × ℝ → Y}
    {e q : X × ℝ → ℝ} {I : Set ℝ}

private theorem trackSmooth (H : MetricHeatFlowOn g h u e q I) (x : X) :
    ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,F) ∞ (fun r => u (x,r)) I := by
  have hs : ContMDiff 𝓘(ℝ,ℝ) ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) ∞ (fun r : ℝ => (x,r)) :=
    contMDiff_const.prodMk contMDiff_id
  exact H.smooth.comp hs.contMDiffOn (fun _ hr => ⟨mem_univ _,hr⟩)

/-- The chartwise velocity in the flow identities agrees with the derivative
of each time curve in the tangent space of its actual value. -/
theorem trackSpeedSquare (H : MetricHeatFlowOn g h u e q I) (x : X)
    {r : ℝ} (hr : I ∈ 𝓝 r) :
    let v : F := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,F) (fun s => u (x,s)) r 1
    q (x,r) = h (u (x,r)) v v := by
  let c := fun s : ℝ => u (x,s)
  let y := c r
  let b := chartAt E x
  let d := chartAt F y
  let z := (b x,r)
  let P := fun w : E × ℝ => (b.symm w.1,w.2)
  let f := d ∘ u ∘ P
  have bx : x ∈ b.source := mem_chart_source E x
  have byy : y ∈ d.source := mem_chart_source F y
  have hz : P z = (x,r) := by simp [P,z,b.left_inv bx]
  have hz' : u (P z) ∈ d.source := by rw [hz]; exact byy
  obtain ⟨_,_,_,_,hq⟩ := H.equation x y z ⟨b.map_source bx, mem_of_mem_nhds hr⟩ hz'
  change q (P z) = metricInChart h y (f z) (fderiv ℝ f z (0,1)) (fderiv ℝ f z (0,1)) at hq
  have hf : DifferentiableAt ℝ f z := by
    have he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ b.symm z.1 :=
      contMDiffOn_chart_symm.contMDiffAt (b.open_target.mem_nhds (b.map_source bx))
    have h₁ : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,E) ∞ Prod.fst z :=
      contMDiffAt_iff_contDiffAt.mpr contDiff_fst.contDiffAt
    have h₂ : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,ℝ) ∞ Prod.snd z :=
      contMDiffAt_iff_contDiffAt.mpr contDiff_snd.contDiffAt
    have hu : ContMDiffAt ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,F) ∞ u (P z) :=
      H.smooth.contMDiffAt (prod_mem_nhds (univ_mem) hr)
    have hd : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ d (u (P z)) :=
      contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hz')
    have hf' : ContDiffAt ℝ ∞ f z := contMDiffAt_iff_contDiffAt.mp
      (hd.comp z (hu.comp z ((he.comp z h₁).prodMk h₂)))
    exact hf'.differentiableAt (by simp)
  have hl : HasDerivAt (fun s : ℝ => (b x,s)) ((0:E),(1:ℝ)) r :=
    (hasDerivAt_const r (b x)).prodMk (hasDerivAt_id' r)
  have h₁ : HasDerivAt (d ∘ c) (fderiv ℝ f z (0,1)) r := by
    have hd := hf.hasFDerivAt.comp_hasDerivAt r hl
    have hj : f ∘ (fun s : ℝ => (b x,s)) = d ∘ c := by
      funext s
      simp [f,P,c,b.left_inv bx]
    rw [hj] at hd
    exact hd
  let v : F := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,F) c r 1
  have h₂ : HasDerivAt (d ∘ c) v r := by
    have hh := (((trackSmooth H x).contMDiffAt hr).mdifferentiableAt
      (by simp)).hasMFDerivAt.2
    have hs : Set.range 𝓘(ℝ,ℝ) = univ := Set.eq_univ_of_forall fun t => ⟨t,rfl⟩
    rw [hs,hasFDerivWithinAt_univ] at hh
    exact hh.hasDerivAt
  have hfz : f z = chartAt F y y := by
    change d (u (P z)) = _
    rw [hz]
  rw [hz,hfz,h₁.unique h₂,metricInChart_apply h byy,
    tangentCoordChange_self (mem_extChartAt_source (I := 𝓘(ℝ,F)) y)] at hq
  exact hq

/-- The estimate needs only a speed bound at interior times. No extension
of the solution beyond either endpoint is required. -/
theorem trackDistance (H : MetricHeatFlowOn g h u e q I) {a t N : ℝ}
    (hat : a ≤ t) (hi : Icc a t ⊆ I) (hq : ∀ x r, r ∈ Ioo a t → q (x,r) ≤ N)
    (x : X) : distance h (u (x,t)) (u (x,a)) ≤ Real.sqrt N * (t-a) := by
  let := metricENorm h
  have : ∀ y : Y, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ,F) y) := metricSMul h
  let c := fun s : ℝ => u (x,s)
  have hc : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,F) 1 c (Icc a t) :=
    ((trackSmooth H x).mono hi).of_le (by simp)
  have hv : pathELength 𝓘(ℝ,F) c a t ≤ ENNReal.ofReal (Real.sqrt N * (t-a)) := by
    rw [pathELength_eq_lintegral_mfderiv_Ioo]
    calc
      _ ≤ ∫⁻ _s in Ioo a t, ENNReal.ofReal (Real.sqrt N) := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro r hr
        let v : F := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,F) c r 1
        change ENNReal.ofReal (Real.sqrt (h (u (x,r)) v v)) ≤ _
        have hr' : I ∈ 𝓝 r :=
          mem_of_superset (isOpen_Ioo.mem_nhds hr) (Ioo_subset_Icc_self.trans hi)
        exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
          ((trackSpeedSquare H x hr').symm.le.trans (hq x r hr)))
      _ = _ := by rw [setLIntegral_const,Real.volume_Ioo,ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have hd := (riemannianEDist_le_pathELength hc rfl rfl hat).trans hv
  unfold distance
  change (riemannianEDist 𝓘(ℝ,F) (c t) (c a)).toReal ≤ _
  rw [riemannianEDist_comm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hd).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hat)))

end Tracks

section Reference

variable {X E Y F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [FiniteDimensional ℝ F] [T2Space Y] [SimplyConnectedSpace Y]
    {g : X → Bil E} {h : Y → Bil F} {u : X × ℝ → Y}
    {e q : X × ℝ → ℝ} {I : Set ℝ}

private theorem trackTriangle (C : Hadamard.GeodesicallyComplete h) (hn : Hadamard.NPC h)
    (a b c : Y) : distance h a c ≤ distance h a b + distance h b c := by
  let := metricENorm h
  have : ∀ y : Y, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ,F) y) := metricSMul h
  have fin (p r : Y) : riemannianEDist 𝓘(ℝ,F) p r ≠ ⊤ := by
    rw [C.radial_distance hn]
    exact ENNReal.ofReal_ne_top
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin a b,fin b c⟩)
    riemannianEDist_triangle).trans_eq (ENNReal.toReal_add (fin a b) (fin b c))

/-- A bound relative to a fixed reference map at one slice propagates
with at most linear growth in time. -/
theorem trackReferenceDistance (C : Hadamard.GeodesicallyComplete h) (hn : Hadamard.NPC h)
    (H : MetricHeatFlowOn g h u e q I) {a t N : ℝ}
    (hat : a ≤ t) (hi : Icc a t ⊆ I) (hq : ∀ x r, r ∈ Ioo a t → q (x,r) ≤ N)
    (f : X → Y) (x : X) :
    distance h (u (x,t)) (f x) ≤ Real.sqrt N * (t-a) + distance h (u (x,a)) (f x) :=
  (trackTriangle C hn _ (u (x,a)) _).trans
    (add_le_add (trackDistance H hat hi hq x) le_rfl)

private theorem trackDistanceContinuous (C : Hadamard.GeodesicallyComplete h)
    (hn : Hadamard.NPC h) : Continuous (fun z : Y × Y => distance h z.1 z.2) := by
  have hd : Continuous (fun z : Y × Y => Real.sqrt (D h z * 2)) :=
    Real.continuous_sqrt.comp ((C.D_smooth hn).continuous.mul continuous_const)
  have he (z : Y × Y) : Real.sqrt (D h z * 2) = distance h z.1 z.2 := by
    rw [D,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.sqrt_sq]
    exact ENNReal.toReal_nonneg
  simpa only [he] using hd

/-- At any existing time slice, the distance to a continuous reference
is bounded on each compact source patch. -/
theorem compactTrackInitial (C : Hadamard.GeodesicallyComplete h) (hn : Hadamard.NPC h)
    (H : MetricHeatFlowOn g h u e q I) {a : ℝ} (ha : a ∈ I)
    {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ K, distance h (u (x,a)) (f x) ≤ R := by
  have hu : Continuous (fun x : X => u (x,a)) :=
    H.smooth.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      (fun _ => ⟨mem_univ _,ha⟩)
  have hc : ContinuousOn (fun x : X => distance h (u (x,a)) (f x)) K :=
    (trackDistanceContinuous C hn).comp_continuousOn (hu.continuousOn.prodMk hf)
  obtain ⟨R,hR⟩ := hK.bddAbove_image hc
  exact ⟨max R 0, le_max_right _ _, fun x hx =>
    (hR (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩

/-- Constancy on fibres lets one use compactness of the base, even when
the total space is noncompact. -/
theorem quotientTrackInitial {B : Type*} [TopologicalSpace B] [CompactSpace B] {π : X → B}
    (hπ : IsCoveringMap π) (surj : Function.Surjective π)
    (C : Hadamard.GeodesicallyComplete h) (hn : Hadamard.NPC h)
    (H : MetricHeatFlowOn g h u e q I) {a : ℝ} (ha : a ∈ I)
    {f : X → Y} (hf : Continuous f)
    (heq : ∀ x y, π x = π y → distance h (u (x,a)) (f x) = distance h (u (y,a)) (f y)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x, distance h (u (x,a)) (f x) ≤ R := by
  choose σ hσ using surj
  let L := fun b => distance h (u (σ b,a)) (f (σ b))
  have he : L ∘ π = fun x : X => distance h (u (x,a)) (f x) :=
    funext fun x => heq _ _ (hσ (π x))
  have hu : Continuous (fun x : X => u (x,a)) :=
    H.smooth.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      (fun _ => ⟨mem_univ _,ha⟩)
  have hc : Continuous L := by
    apply (hπ.isLocalHomeomorph.isOpenMap.isQuotientMap hπ.continuous
      (fun y => ⟨σ y,hσ y⟩)).continuous_iff.mpr
    rw [he]
    exact (trackDistanceContinuous C hn).comp (hu.prodMk hf)
  obtain ⟨R,hR⟩ := isCompact_univ.bddAbove_image hc.continuousOn
  refine ⟨max R 0,le_max_right _ _,fun x => ?_⟩
  exact (congrFun he x).symm.le.trans
    ((hR (mem_image_of_mem _ (mem_univ (π x)))).trans (le_max_left _ _))

end Reference

section FiniteLifespan
universe u
variable {X : ComplexManifold.{u}} {D : Type u} [TopologicalSpace D] {π : D → X.carrier}
  [NormedSpace ℝ X.model] [IsScalarTower ℝ ℂ X.model] [CompactSpace X.carrier]
  {Y F : Type*} [TopologicalSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y] [FiniteDimensional ℝ F]
local instance finiteDistanceModelDim : FiniteDimensional ℝ X.model := FiniteDimensional.trans ℝ ℂ X.model

/-- A single early time bound for the two squared norms controls the
distance of every later slice from the early slice. -/
theorem heatFiniteDistance (hπ : IsCoveringMap π) (surj : Function.Surjective π)
    {g : D → Bil X.model} {h : Y → Bil F} :
    letI : ChartedSpace X.model D := liftedChartedSpace (S := X) hπ.isLocalHomeomorph
    letI := realManifold (S := X) hπ
    IsSmoothRiemannianMetric X.model g → Hadamard.NPC h →
    ∀ (T : ℝ) (u : D × ℝ → Y) (e q : X.carrier × ℝ → ℝ),
      MetricHeatFlowOn g h u (fun z => e (π z.1,z.2)) (fun z => q (π z.1,z.2)) (Ioo 0 T) →
      ∀ a M N : ℝ, 0 < a →
        (∀ y, e (y,a) ≤ M) → (∀ y, q (y,a) ≤ N) →
        ∀ t ∈ Ico a T, ∀ x, distance h (u (x,t)) (u (x,a)) ≤ Real.sqrt N * (t-a) := by
  let : ChartedSpace X.model D := liftedChartedSpace (S := X) hπ.isLocalHomeomorph
  let : IsManifold 𝓘(ℝ,X.model) ∞ D := realManifold (S := X) hπ
  intro hg hn T u e q H a M N ha hM hN t ht x
  obtain ⟨_,_,hm⟩ := heatFiniteMaximum (X := X) hπ surj hg hn
  refine trackDistance H ht.1 (fun r hr => ⟨ha.trans_le hr.1,hr.2.trans_lt ht.2⟩) ?_ x
  intro y r hr
  exact (hm T u e q H a r M N ha hr.1.le (hr.2.trans ht.2) hM hN (π y)).2

/-- A compact-base restart bound. Only the initial distance to the fixed
reference must descend, and the constant is uniform up to the open final time. -/
theorem heatFiniteReferenceBound [T2Space Y] [SimplyConnectedSpace Y]
    (hπ : IsCoveringMap π) (surj : Function.Surjective π)
    {g : D → Bil X.model} {h : Y → Bil F} :
    letI : ChartedSpace X.model D := liftedChartedSpace (S := X) hπ.isLocalHomeomorph
    letI := realManifold (S := X) hπ
    IsSmoothRiemannianMetric X.model g → Hadamard.GeodesicallyComplete h → Hadamard.NPC h →
    ∀ (T : ℝ) (u : D × ℝ → Y) (e q : X.carrier × ℝ → ℝ),
      MetricHeatFlowOn g h u (fun z => e (π z.1,z.2)) (fun z => q (π z.1,z.2)) (Ioo 0 T) →
      ∀ a M N : ℝ, a ∈ Ioo 0 T →
        (∀ y, e (y,a) ≤ M) → (∀ y, q (y,a) ≤ N) →
        ∀ f : D → Y, Continuous f →
        (∀ x y, π x = π y → distance h (u (x,a)) (f x) = distance h (u (y,a)) (f y)) →
        ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Ico a T, ∀ x, distance h (u (x,t)) (f x) ≤ R := by
  let : ChartedSpace X.model D := liftedChartedSpace (S := X) hπ.isLocalHomeomorph
  let : IsManifold 𝓘(ℝ,X.model) ∞ D := realManifold (S := X) hπ
  intro hg C hn T u e q H a M N ha hM hN f hf heq
  obtain ⟨R,hR,hfR⟩ := quotientTrackInitial hπ surj C hn H ha hf heq
  have hm := heatFiniteDistance (X := X) hπ surj hg hn T u e q H a M N ha.1 hM hN
  refine ⟨Real.sqrt N * (T-a) + R, add_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr ha.2.le)) hR, ?_⟩
  intro t ht x
  exact (trackTriangle C hn _ (u (x,a)) _).trans
    (add_le_add ((hm t ht x).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right ht.2.le _) (Real.sqrt_nonneg _))) (hfR x))

end FiniteLifespan

end ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
end
