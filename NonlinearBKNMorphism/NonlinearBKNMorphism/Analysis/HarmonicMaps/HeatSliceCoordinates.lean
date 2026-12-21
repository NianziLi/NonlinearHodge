import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatSliceGradientAndTension
import NonlinearBKNMorphism.Analysis.HarmonicMaps.VanishingTensionLimitRegularity

/-!
# Zero-time heat data in arbitrary intersecting charts

We calculate the spatial and tension norms of a time slice in any
orthonormal basis in any pair of charts. This is the link between
the heat estimates on the two scalar densities and the chart-uniform
jet bounds needed for elliptic compactness.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open CompactRealFormMetricDescent LocalCompactness

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    {g : X → Bil E} {h : Y → Bil F}

variable {u : X × ℝ → Y} {a b : X × ℝ → ℝ}

def timeZero (u : X × ℝ → Y) (x : X) := u (x,0)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Smoothness of the fixed time slice follows by composition with
the inclusion at t = 0. -/
theorem MetricHeatFlow.timeZero_smooth (H : MetricHeatFlow g h u a b) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (timeZero u) := by
  intro x
  have hi : ContMDiff 𝓘(ℝ,E) ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) ∞
      (fun y : X => (y,(0:ℝ))) := contMDiff_id.prodMk contMDiff_const
  exact (H.smooth.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
    (show (x,(0:ℝ)) ∈ univ ×ˢ Ioo (-1:ℝ) 1 from ⟨mem_univ _,by norm_num⟩))).comp x (hi x)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Smoothness of a coordinate representative on each overlap. -/
theorem slice_chart_smooth {w : X → Y}
    (hw : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ w) (p : X) (q : Y) (z : E)
    (hz : z ∈ (chartAt E p).target)
    (hy : w ((chartAt E p).symm z) ∈ (chartAt F q).source) :
    ContDiffAt ℝ ∞ (chartRep (chartAt E p) (chartAt F q) w) z := by
  have he : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p).symm
      (chartAt E p).target := contMDiffOn_chart_symm
  have hd : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F q)
      (chartAt F q).source := contMDiffOn_chart
  have h₁ := he.contMDiffAt ((chartAt E p).open_target.mem_nhds hz)
  have h₂ := hd.contMDiffAt ((chartAt F q).open_source.mem_nhds hy)
  exact contMDiffAt_iff_contDiffAt.mp (h₂.comp z ((hw _).comp z h₁))

omit [FiniteDimensional ℝ F] in
/-- A chart expression for both norms of a time slice, including the
identification of its spatial covariant trace with the flow velocity. -/
theorem MetricHeatFlow.frame_values (H : MetricHeatFlow g h u a b)
    (hg : IsSmoothRiemannianMetric E g)
    (p : X) (q : Y) {z : E} (hz : z ∈ (chartAt E p).target)
    (hy : timeZero u ((chartAt E p).symm z) ∈ (chartAt F q).source)
    {e : Fin (Module.finrank ℝ E) → E} (he : SpatialFrame (metricInChart g p) z e) :
    frameNorms (metricChristoffel (metricInChart g p))
      (metricChristoffel (metricInChart h q)) (metricInChart h q)
      (chartRep (chartAt E p) (chartAt F q) (timeZero u)) z e =
      (Real.sqrt (a ((chartAt E p).symm z,0)), Real.sqrt (b ((chartAt E p).symm z,0))) := by
  let P := fun w : E × ℝ => ((chartAt E p).symm w.1,w.2)
  let v := chartAt F q ∘ u ∘ P
  let G := metricInChart g p
  let D := metricInChart h q
  have hv : ContDiffAt ℝ 2 v (z,0) := by
    have he' : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p).symm
        (chartAt E p).target := contMDiffOn_chart_symm
    have hd : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F q)
        (chartAt F q).source := contMDiffOn_chart
    have hu : ContMDiffAt ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,F) ∞ u (P (z,0)) :=
      H.smooth.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        ⟨mem_univ _,show (0:ℝ) ∈ Ioo (-1:ℝ) 1 by norm_num⟩)
    have h₁ : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,E) ∞ Prod.fst (z,(0:ℝ)) :=
      contMDiffAt_iff_contDiffAt.mpr contDiff_fst.contDiffAt
    have h₂ : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,ℝ) ∞ Prod.snd (z,(0:ℝ)) :=
      contMDiffAt_iff_contDiffAt.mpr contDiff_snd.contDiffAt
    have h₃ := he'.contMDiffAt ((chartAt E p).open_target.mem_nhds hz)
    have h₄ := hd.contMDiffAt ((chartAt F q).open_source.mem_nhds hy)
    have h₅ : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,F) ∞ v (z,0) :=
      h₄.comp (z,0) (hu.comp (z,0) ((h₃.comp (z,0) h₁).prodMk h₂))
    exact (contMDiffAt_iff_contDiffAt.mp h₅).of_le (by simp)
  obtain ⟨c,hc,ht,ha,hb⟩ := H.equation p q (z,0) ⟨hz,by norm_num⟩ hy
  have hs : ∀ v w, G z v w = G z w v := (sourceOfMetric hg p).hs _ hz
  have hzv := zeroSliceIdentities G (metricChristoffel G) (metricChristoffel D) D v
    z c hc hs z e he hs hv ⟨c,hc,ht⟩
  have ht' := spatialTrace_eq_frame G z c (spatialPair D v (spatialDifferential v))
    (z,0) c hs hc hc (hc.metricInvertible hs)
  change frameNorms _ _ D (fun y => v (y,0)) z e =
    (Real.sqrt (a (P (z,0))),Real.sqrt (b (P (z,0))))
  dsimp only [frameNorms]
  rw [hzv.1,hzv.2]
  unfold spatialEnergy
  rw [ht']
  exact Prod.ext (congrArg Real.sqrt ha.symm) (congrArg Real.sqrt hb.symm)

omit [FiniteDimensional ℝ F] in
theorem MetricHeatFlow.center_values (H : MetricHeatFlow g h u a b)
    (hg : IsSmoothRiemannianMetric E g) (x : X) :
    metricSliceNorms hg h (timeZero u) x = (Real.sqrt (a (x,0)),Real.sqrt (b (x,0))) := by
  have hx := mem_chart_source E x
  have hq : timeZero u ((chartAt E x).symm (chartAt E x x)) ∈
      (chartAt F (timeZero u x)).source := by
    rw [(chartAt E x).left_inv hx]
    exact mem_chart_source _ _
  have hv := H.frame_values hg x (timeZero u x) ((chartAt E x).map_source hx) hq
    (metricFrame_spec hg x)
  rw [(chartAt E x).left_inv hx] at hv
  exact hv

/-- The covariant Hessian is bilinear in the two spatial slots. -/
private def hessianPair (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (Λ : F → F →L[ℝ] F →L[ℝ] F) (f : E → F) (x : E) :
    E →ₗ[ℝ] E →ₗ[ℝ] F :=
  LinearMap.mk₂ ℝ (fun V W => covHess Γ Λ f x V W)
    (by intros; simp only [covHess,map_add,add_apply]; abel)
    (by intros; simp only [covHess,map_smul,smul_apply,smul_add,smul_sub])
    (by intros; simp only [covHess,map_add]; abel)
    (by intros; simp only [covHess,map_smul,smul_add,smul_sub])

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem hessian_trace_eq {ι : Type*} [Fintype ι]
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (Λ : F → F →L[ℝ] F →L[ℝ] F) (f : E → F)
    {G : E → Bil E} {x : E} {e d : ι → E}
    (hs : ∀ v w, G x v w = G x w v) (he : SpatialFrame G x e) (hd : SpatialFrame G x d) :
    (∑ i, covHess Γ Λ f x (e i) (e i)) = ∑ i, covHess Γ Λ f x (d i) (d i) := by
  let B := fun _ : E × ℝ => hessianPair Γ Λ f x
  have hi := he.metricInvertible hs
  exact (spatialTrace_eq_frame G x e B (x,0) e hs he he hi).symm.trans
    (spatialTrace_eq_frame G x e B (x,0) d hs he hd hi)

/-- The trace of the covariant derivative of dv in the two charts
centered at x and v x, with the orthonormal frame from the source metric. -/
def metricTension (hg : IsSmoothRiemannianMetric E g)
    (h : Y → Bil F) (v : X → Y) (x : X) : F :=
  let f := chartRep (chartAt E x) (chartAt F (v x)) v
  let e := metricFrame hg x
  ∑ i, covHess (metricChristoffel (metricInChart g x))
    (metricChristoffel (metricInChart h (v x))) f (chartAt E x x) (e i) (e i)

def SliceControl (e q : ℕ → X × ℝ → ℝ) : Prop :=
  ∀ A : Set X, A.Nonempty → IsCompact A →
    (∃ C : ℝ, ∀ j x, x ∈ A → Real.sqrt (e j (x,0)) + Real.sqrt (q j (x,0)) ≤ C) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x ∈ A, Real.sqrt (q j (x,0)) ≤ ε

variable [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace E] [BorelSpace E] {σ : Measure X}
    {w : ℕ → X × ℝ → Y} {e q : ℕ → X × ℝ → ℝ}

/-- Extract scalar bounds shared by the solution and all its translates
under target isometries. -/
theorem sliceControl_of_heat (hg : IsSmoothRiemannianMetric E g)
    (hσ : IsRiemannianVolume σ g) (hn : Hadamard.NPC h)
    (H : ∀ j, MetricHeatFlow g h (w j) (e j) (q j))
    (hint : ∀ U : Set X, IsOpen U → IsCompact (closure U) → ∀ j,
      IntegrableOn (e j) (U ×ˢ Ioo (-1:ℝ) 1) (σ.prod volume) ∧
      IntegrableOn (q j) (U ×ˢ Ioo (-1:ℝ) 1) (σ.prod volume))
    (hbd : ∀ U : Set X, IsOpen U → IsCompact (closure U) →
      ∃ C : ℝ, ∀ j, localIntegral σ U (e j) ≤ C)
    (hdis : ∀ U : Set X, IsOpen U → IsCompact (closure U) →
      Tendsto (fun j => localIntegral σ U (q j)) atTop (𝓝 0)) :
    (∀ A : Set X, A.Nonempty → IsCompact A → ∃ C : ℝ, ∀ j x, x ∈ A →
       (metricSliceNorms hg h (timeZero (w j)) x).1 ≤ C) ∧ SliceControl e q := by
  have he := heatSlices_of_NPC hg hσ hn w e q H hint hbd hdis
  refine ⟨fun A ha hc => (he A ha hc).1,?_⟩
  intro A ha hc
  have : Nonempty A := ha.to_subtype
  let n := fun j x => metricSliceNorms hg h (timeZero (w j)) x
  obtain ⟨⟨C,hC⟩,hb,_,hl⟩ := he A ha hc
  let u := fun j => ⨆ x : A, (n j x).2
  have ht : Tendsto u atTop (𝓝 0) := hl
  have hle (j : ℕ) (x : X) (hx : x ∈ A) : Real.sqrt (q j (x,0)) ≤ u j := by
    have hh : (n j x).2 ≤ u j := le_ciSup (hb j) (⟨x,hx⟩ : A)
    rw [show n j x = _ from (H j).center_values hg x] at hh
    exact hh
  constructor
  · obtain ⟨D,hD⟩ := ht.bddAbove_range
    refine ⟨C+D,fun j x hx => add_le_add ?_ ((hle j x hx).trans (hD ⟨j,rfl⟩))⟩
    have hh : (n j x).1 ≤ C := hC j x hx
    rw [show n j x = _ from (H j).center_values hg x] at hh
    exact hh
  · intro ε hε
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with j hj
    exact fun x hx => (hle j x hx).trans (le_of_lt hj)

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
