import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatSliceNorms
import NonlinearBKNMorphism.Analysis.HarmonicMaps.InvariantMetricCoordinates
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HadamardSquaredDistanceHessian
import NonlinearBKNMorphism.Analysis.HarmonicMaps.CentralizerImageNormalization

noncomputable section
open Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open ComplexFiberBundle.Algebra.LieGroups.Ray
open ComplexFiberBundle.Algebra.LieGroups.FixedClassLift
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open CompactRealFormMetricDescent ImageBounds Hadamard.GeodesicallyComplete

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For a linear map the squared metric speed in any direction is
bounded by the Hilbert--Schmidt norm squared times the source speed squared. -/
private lemma directional_bound {ι : Type*} [Fintype ι]
    (A : Bil E) (B : Bil F) (L : E →L[ℝ] F) (e : ι → E)
    (hp : ∀ v, v ≠ 0 → 0 < A v v) (hq : ∀ w, w ≠ 0 → 0 < B w w)
    (he : ∀ v, (∑ i, A v (e i) • e i) = v) (v : E) :
    B (L v) (L v) ≤ A v v * ∑ i, B (L (e i)) (L (e i)) := by
  by_cases hv : v = 0
  · simp [hv]
  have hvp := hp v hv
  let a := A v v
  let b := fun i => A v (e i)
  have hL : (∑ i, b i • L (e i)) = L v := by
    simpa only [map_sum, map_smul] using congrArg L (he v)
  have h₁ : (∑ i, b i * B (L v) (L (e i))) = B (L v) (L v) := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (B (L v)) hL
  have h₂ : (∑ i, b i * B (L (e i)) (L v)) = B (L v) (L v) := by
    simpa only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul] using
      congrArg (fun w => B w (L v)) hL
  have h₃ : (∑ i, b i ^ 2) = a := by
    simpa only [b, a, map_sum, map_smul, smul_eq_mul, sq] using congrArg (A v) (he v)
  have hn (w : F) : 0 ≤ B w w := by
    by_cases hw : w = 0
    · simp [hw]
    exact (hq w hw).le
  let u := fun i => a • L (e i) - b i • L v
  have hu : (∑ i, B (u i) (u i)) =
      a ^ 2 * (∑ i, B (L (e i)) (L (e i))) -
      a * (∑ i, b i * B (L v) (L (e i))) -
      a * (∑ i, b i * B (L (e i)) (L v)) +
      (∑ i, b i ^ 2) * B (L v) (L v) := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [u, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    ring
  rw [h₁,h₂,h₃] at hu
  have ht : 0 ≤ ∑ i, B (u i) (u i) := Finset.sum_nonneg fun _ _ => hn _
  apply le_of_mul_le_mul_left _ hvp
  change a * B (L v) (L v) ≤ a * (a * ∑ i, B (L (e i)) (L (e i)))
  rw [hu] at ht
  linarith only [ht]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    {g : X → Bil E} {h' : Y → Bil F}

omit [FiniteDimensional ℝ E] in
private lemma centered_metric (g : X → Bil E) (x : X) :
    metricInChart g x (chartAt E x x) = g x := by
  ext v u
  rw [metricInChart_apply g (mem_chart_source E x), tangentCoordChange_self (mem_extChartAt_source x),
    tangentCoordChange_self (mem_extChartAt_source x)]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsManifold 𝓘(ℝ,F) ∞ Y] in
private lemma coord_derivative {f : X → Y} {p : X}
    (hf : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) f p) (v : E) :
    chartDifferential E F f p v = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p v := by
  have hd := hf.hasMFDerivAt.2
  have hr : Set.range 𝓘(ℝ,E) = univ := Set.eq_univ_of_forall fun t => ⟨t,rfl⟩
  rw [hr,hasFDerivWithinAt_univ] at hd
  exact congrArg (fun d : E →L[ℝ] F => d v) hd.fderiv

omit [FiniteDimensional ℝ F] in
private lemma slice_bound (hg : IsSmoothRiemannianMetric E g)
    (hh : IsSmoothRiemannianMetric F h') {f : X → Y}
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) (p : X) (v : E) :
    Real.sqrt (h' (f p) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p v) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p v)) ≤
      Real.sqrt (g p v v) * (metricSliceNorms hg h' f p).1 := by
  let L := chartDifferential E F f p
  let e := metricFrame hg p
  have he (w : E) : (∑ i, g p w (e i) • e i) = w := by
    simpa only [centered_metric] using (metricFrame_spec hg p).expand w
  have hp : 0 ≤ g p v v := by
    by_cases hv : v = 0
    · simp [hv]
    exact (hg.2.1 p v hv).le
  have hb := Real.sqrt_le_sqrt
    (directional_bound (g p) (h' (f p)) L e (hg.2.1 p) (hh.2.1 (f p)) he v)
  rw [Real.sqrt_mul hp] at hb
  rw [← coord_derivative ((hf p).mdifferentiableAt (by simp))]
  unfold metricSliceNorms frameNorms
  simp only [Function.comp_apply, (chartAt E p).left_inv (mem_chart_source E p), centered_metric]
  exact hb

omit [FiniteDimensional ℝ E] in
private lemma segment_speed (g : X → Bil E) (x : X) (z v : E) (s : ℝ)
    (hs : z + s • v ∈ (chartAt E x).target) :
    let c : ℝ → X := fun t => (chartAt E x).symm (z + t • v)
    let W : E := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c s 1
    g (c s) W W = metricInChart g x (z + s • v) v v := by
  let d : ℝ → E := fun t => z + t • v
  let a := chartAt E x
  have h₁ : HasDerivAt d v s := by
    simpa only [one_smul] using (((hasDerivAt_id' s).smul_const v).const_add z)
  have h₂ : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) a.symm (d s) :=
    (contMDiffOn_chart_symm.contMDiffAt (a.open_target.mem_nhds hs)).mdifferentiableAt
      (show (∞ : ℕ∞ω) ≠ 0 by simp)
  have h₃ : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) d s := h₁.differentiableAt.mdifferentiableAt
  have hv : (show E from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) d s 1) = v := by
    rw [mfderiv_eq_fderiv]
    exact h₁.deriv
  have hw : (show E from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (a.symm ∘ d) s 1) =
      tangentCoordChange 𝓘(ℝ,E) x (a.symm (d s)) (a.symm (d s)) v := by
    rw [← chartDifferential_inverseChart x hs, coord_derivative h₂, mfderiv_comp s h₂ h₃]
    exact congrArg (fun w : E => (show E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a.symm (d s) w)) hv
  exact congrArg (fun w : E => g (a.symm (d s)) w w) hw

omit [FiniteDimensional ℝ F] in
private lemma along_path (hg : IsSmoothRiemannianMetric E g)
    (hh : IsSmoothRiemannianMetric F h') {f : X → Y}
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) {x y : X} {c : ℝ → X}
    (h₀ : c 0 = x) (h₁ : c 1 = y)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ c t)
    {R : ℝ} (hR : 0 ≤ R) (hb : ∀ t ∈ Icc (0:ℝ) 1,
      let v : E := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c t 1
      Real.sqrt (g (c t) v v) * (metricSliceNorms hg h' f (c t)).1 ≤ R) :
    Hadamard.GeodesicallyComplete.distance h' (f x) (f y) ≤ R := by
  let := metricENorm h'
  have : ∀ y : Y, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ,F) y) := metricSMul h'
  have hs : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,F) 1 (f ∘ c) (Icc (0:ℝ) 1) := by
    intro t ht
    exact (((hf _).comp t (hc t ht)).of_le (by simp)).contMDiffWithinAt
  have he := riemannianEDist_le_pathELength hs (show (f ∘ c) 0 = f x from congrArg f h₀)
    (show (f ∘ c) 1 = f y from congrArg f h₁) zero_le_one
  have hl : pathELength 𝓘(ℝ,F) (f ∘ c) 0 1 ≤ ENNReal.ofReal R := by
    apply le_trans (b := ∫⁻ _t in Icc (0:ℝ) 1, ENNReal.ofReal R)
    · apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      have hd := mfderiv_comp t ((hf (c t)).mdifferentiableAt (by simp))
        ((hc t ht).mdifferentiableAt (by simp))
      rw [hd]
      exact ENNReal.ofReal_le_ofReal ((slice_bound hg hh hf (c t)
        (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c t 1)).trans (hb t ht))
    · rw [setLIntegral_const, Real.volume_Icc]
      simp
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (he.trans hl)).trans_eq
    (ENNReal.toReal_ofReal hR)

omit [FiniteDimensional ℝ F] in
/-- A uniform gradient bound on the inverse chart image of a small closed
ball controls the distances from its center along radial line segments. -/
theorem sliceLocalOscillation (hg : IsSmoothRiemannianMetric E g)
    (hh : IsSmoothRiemannianMetric F h') (w : ℕ → X → Y)
    (hs : ∀ j, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (w j))
    (hb : ∀ A : Set X, A.Nonempty → IsCompact A →
      ∃ R : ℝ, ∀ j x, x ∈ A → (metricSliceNorms hg h' (w j) x).1 ≤ R)
    (x : X) : ∃ R : ℝ, ∀ᶠ y in 𝓝 x, ∀ j,
      Hadamard.GeodesicallyComplete.distance h' (w j x) (w j y) ≤ R := by
  let a := chartAt E x
  let z := a x
  let M := ‖metricInChart g x z‖ + 1
  have hx : x ∈ a.source := mem_chart_source E x
  have hz : z ∈ a.target := a.map_source hx
  have hm : ∀ᶠ p in 𝓝 z, ‖metricInChart g x p‖ < M :=
    (metricInChart_at_center hg x).continuousAt.norm.eventually
      (gt_mem_nhds (lt_add_one _))
  obtain ⟨r, hr, hU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (a.open_target.mem_nhds hz) hm)
  let U := Metric.closedBall z r
  have hsub : U ⊆ a.target := fun p hp => (hU hp).1
  have h0 : z ∈ U := Metric.mem_closedBall_self hr.le
  have hK : IsCompact (a.symm '' U) :=
    (isCompact_closedBall z r).image_of_continuousOn (a.continuousOn_symm.mono hsub)
  obtain ⟨R,hR⟩ := hb _ ((show U.Nonempty from ⟨z,h0⟩).image a.symm) hK
  refine ⟨Real.sqrt (M * r * r) * |R|, ?_⟩
  filter_upwards [a.open_source.mem_nhds hx,
    (a.continuousAt hx) (Metric.closedBall_mem_nhds z hr)] with y hy hy'
  intro j
  let v := a y - z
  let d : ℝ → E := fun t => z + t • v
  let c : ℝ → X := a.symm ∘ d
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : d t ∈ U :=
    (convex_closedBall z r).add_smul_sub_mem h0 hy' ht
  have hv : ‖v‖ ≤ r := by
    rw [show ‖v‖ = dist (a y) z from (dist_eq_norm_sub _ _).symm]
    exact Metric.mem_closedBall.mp hy'
  have h₀ : c 0 = x := by simp [c,d,z,a.left_inv hx]
  have h₁ : c 1 = y := by simp [c,d,v,a.left_inv hy]
  have hc (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ c t := by
    have hl : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ d t := by
      rw [contMDiffAt_iff_contDiffAt]
      exact contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    exact (contMDiffOn_chart_symm.contMDiffAt
      (a.open_target.mem_nhds (hsub (hd t ht)))).comp t hl
  refine along_path hg hh (hs j) h₀ h₁ hc (by positivity) ?_
  intro t ht
  have hm' : ‖metricInChart g x (d t)‖ ≤ M := le_of_lt (hU (hd t ht)).2
  have hv' : metricInChart g x (d t) v v ≤ M * r * r := by
    let B := metricInChart g x (d t)
    calc
      B v v ≤ ‖B v v‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ ‖B v‖ * ‖v‖ := (B v).le_opNorm v
      _ ≤ ‖B‖ * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right (B.le_opNorm v) (norm_nonneg _)
      _ ≤ M * r * r := by
        have hM : 0 ≤ M := (norm_nonneg _).trans hm'
        exact mul_le_mul (mul_le_mul hm' hv (norm_nonneg _) hM) hv (norm_nonneg _)
          (mul_nonneg hM hr.le)
  have hspeed :
      let V : E := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c t 1
      g (c t) V V ≤ M * r * r :=
    (segment_speed g x z v t (hsub (hd t ht))).trans_le hv'
  exact (mul_le_mul_of_nonneg_left
    ((hR j (c t) ⟨d t,hd t ht,rfl⟩).trans (le_abs_self R)) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hspeed) (abs_nonneg R))

variable {G B V Γ : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [ConnectedSpace X]

section
variable {S : Type*} [TopologicalSpace S] [ConnectedSpace S]

/-- Propagate the uniform estimates on coordinate balls by connectedness
and reduce to a finite subcover on each compact set. -/
private theorem compactDistances {c : ExpChart G B} {K : Subgroup G}
    {h : TangentMetric c K V} (m : CartanMetric c K h)
    (f : ℕ → S → G ⧸ K) (x₀ : S)
    (loc : ∀ x, ∃ R : ℝ, ∀ᶠ y in 𝓝 x, ∀ n, m.d (f n x) (f n y) ≤ R)
    (D : Set S) (hD : IsCompact D) :
    ∃ R : ℝ, ∀ y ∈ D, ∀ n, m.d (f n x₀) (f n y) ≤ R := by
  classical
  let U := {y : S | ∃ R : ℝ, ∀ n, m.d (f n x₀) (f n y) ≤ R}
  have op : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro x hx
    obtain ⟨r,hr⟩ := hx
    obtain ⟨s,hs⟩ := loc x
    filter_upwards [hs] with y hy
    refine ⟨r+s,fun n => ?_⟩
    exact (m.triangle (f n x₀) (f n x) (f n y)).trans (add_le_add (hr n) (hy n))
  have cop : IsOpen Uᶜ := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro x hx
    obtain ⟨s,hs⟩ := loc x
    filter_upwards [hs] with y hy
    intro h
    obtain ⟨r,hr⟩ := h
    apply hx
    refine ⟨r+s,fun n => ?_⟩
    refine (m.triangle (f n x₀) (f n y) (f n x)).trans ?_
    rw [m.symmetric (f n y) (f n x)]
    exact add_le_add (hr n) (hy n)
  have cl : IsClosed U := isOpen_compl_iff.mp cop
  have hcl : IsClopen U := by constructor <;> assumption
  have hx₀ : x₀ ∈ U := ⟨0,fun n => (m.diag (f n x₀)).le⟩
  have allU : U = Set.univ := hcl.eq_univ ⟨x₀,hx₀⟩
  let W : ℝ → Set S := fun r => interior {y : S | ∀ n, m.d (f n x₀) (f n y) ≤ r}
  have cover : D ⊆ ⋃ r, W r := by
    intro x _
    have hx : x ∈ U := by rw [allU]; exact Set.mem_univ _
    obtain ⟨r,hr⟩ := hx
    obtain ⟨s,hs⟩ := loc x
    refine Set.mem_iUnion.mpr ⟨r+s,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [hs] with y hy
    intro n
    exact (m.triangle (f n x₀) (f n x) (f n y)).trans (add_le_add (hr n) (hy n))
  obtain ⟨t,ht⟩ := hD.elim_finite_subcover W (fun _ => isOpen_interior) cover
  obtain ⟨R,hR⟩ := t.finite_toSet.bddAbove
  refine ⟨R,?_⟩
  intro y hy n
  obtain ⟨r,hr⟩ := Set.mem_iUnion.mp (ht hy)
  obtain ⟨hrt,hy'⟩ := Set.mem_iUnion.mp hr
  have h : ∀ k, m.d (f k x₀) (f k y) ≤ r := interior_subset hy'
  exact (h n).trans (hR hrt)


end

omit [FiniteDimensional ℝ F] in
/-- The centralizer normalization for the genuine metric slice norms.
The same sequence of group elements works on every compact source set. -/
theorem heatImageBounds [Group Γ] [MulAction Γ X]
    (c : ExpChart G B) (K : Subgroup G)
    [ChartedSpace F (G ⧸ K)] [IsManifold 𝓘(ℝ,F) ∞ (G ⧸ K)]
    (h : TangentMetric c K V) (m : ImageBounds.CartanMetric c K h) (ρ : Γ →* G)
    (red : ReductiveLieSubgroup c (groupZariskiClosure c (Set.range ρ)))
    {h' : G ⧸ K → Bil F} (hg : IsSmoothRiemannianMetric E g)
    (hh : IsSmoothRiemannianMetric F h')
    (hd : m.d = Hadamard.GeodesicallyComplete.distance h')
    (w : ℕ → X → G ⧸ K)
    (hs : ∀ j, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (w j))
    (heq : ∀ n (γ : Γ) x, w n (γ • x) = ρ γ • w n x)
    (hb : ∀ A : Set X, A.Nonempty → IsCompact A →
      ∃ R : ℝ, ∀ j x, x ∈ A → (metricSliceNorms hg h' (w j) x).1 ≤ R) :
    ∃ z : ℕ → G, (∀ n, z n ∈ Subgroup.centralizer (Set.range ρ)) ∧
      ∀ A : Set X, A.Nonempty → IsCompact A →
        IsCompact (closure (⋃ n, (fun y => z n • w n y) '' A)) := by
  classical
  let x₀ : X := Classical.choice (inferInstance : Nonempty X)
  have loc : ∀ x, ∃ R : ℝ, ∀ᶠ y in 𝓝 x, ∀ n, m.d (w n x) (w n y) ≤ R := by
    rw [hd]
    exact sliceLocalOscillation hg hh w hs hb
  have distBound := compactDistances m w x₀ loc
  have displacements (γ : Γ) :
      ∃ R : ℝ, ∀ n : ℕ, m.d (w n x₀) (ρ γ • w n x₀) ≤ R := by
    obtain ⟨R,hR⟩ := distBound {γ • x₀} isCompact_singleton
    refine ⟨R,?_⟩
    intro n
    rw [← heq n γ x₀]
    exact hR _ (Set.mem_singleton _) n
  obtain ⟨z,hz,hbase⟩ := displacementCompactnessModuloCentralizer
    c K m.compactK m.span m.direct h ρ red m.d m.symmetric m.triangle
    m.invariant m.radial (fun n => w n x₀) displacements
  refine ⟨z,hz,?_⟩
  intro D _ hD
  obtain ⟨R,hR⟩ := distBound D hD
  let v : ℕ → G ⧸ K := fun n => z n • w n x₀
  let o : G ⧸ K := QuotientGroup.mk (1 : G)
  have hv (n : ℕ) : v n ∈ closure (Set.range v) :=
    subset_closure (Set.mem_range_self n)
  obtain ⟨q,_,hmax⟩ := hbase.exists_isMaxOn ⟨v 0,hv 0⟩ m.radiusContinuous.continuousOn
  refine (m.compactRadius (m.d o q + R)).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ (isClosed_le m.radiusContinuous continuous_const))
  intro y hy
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hy
  obtain ⟨x,hx,rfl⟩ := hn
  change m.d o (z n • w n x) ≤ m.d o q + R
  refine (m.triangle o (z n • w n x₀) (z n • w n x)).trans ?_
  rw [m.invariant]
  exact add_le_add (hmax (hv n)) (hR x hx n)

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
