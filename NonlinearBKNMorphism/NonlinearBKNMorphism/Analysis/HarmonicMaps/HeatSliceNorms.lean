import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatRiemannianCharts

/-!
# Gradient and tension of a spatial slice

Define the quantities being estimated directly from a map of the two
Riemannian manifolds. In particular, their definitions do not involve a
heat flow, a volume form or a choice of scalar densities.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open CompactRealFormMetricDescent

set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6

variable {E F ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] [Fintype κ]

/-- Hilbert-Schmidt norm of df, and length of the trace of its
covariant Hessian, in the given spatial frame. -/
def frameNorms (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (Λ : F → F →L[ℝ] F →L[ℝ] F) (h : F → Bil F)
    (f : E → F) (x : E) (e : ι → E) : ℝ × ℝ :=
  let v := ∑ i, covHess Γ Λ f x (e i) (e i)
  (Real.sqrt (∑ i, h (f x) (fderiv ℝ f x (e i)) (fderiv ℝ f x (e i))),
    Real.sqrt (h (f x) v v))

/-- At time zero the trace identities hold with every orthonormal
frame, independently of the frame used to express the heat equation. -/
theorem frameNorms_eq {S : Source E ι} {x : E} {b q : E × ℝ → ℝ}
    (U : FlowGerm S F κ (x,0) b q)
    {e : ι → E} (he : SpatialFrame S.g x e) :
    frameNorms S.Γ U.Λ U.h (fun z => U.u (z,0)) x e = sliceValues U := by
  have hs := S.hs _ (U.sub U.mem.1)
  have h := zeroSliceIdentities S.g S.Γ U.Λ U.h U.u x U.e U.he hs x e he hs
    ((U.hu.contDiffAt ((U.hv.prod U.hj).mem_nhds U.mem)).of_le (by simp)) (U.heat _ U.mem)
  rw [sliceValues_eq]
  dsimp only [frameNorms]
  rw [h.1,h.2,U.energy.eq_of_nhds,U.velocity.eq_of_nhds]
  rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    {g : X → Bil E} {h : Y → Bil F}

/-- A fixed orthonormal frame in the preferred chart, chosen using the
source metric alone. -/
def metricFrame (hg : IsSmoothRiemannianMetric E g) (x : X) :
    Fin (Module.finrank ℝ E) → E :=
  Classical.choose ((sourceOfMetric hg x).basis (chartAt E x x)
    ((chartAt E x).map_source (mem_chart_source E x)))

lemma metricFrame_spec (hg : IsSmoothRiemannianMetric E g) (x : X) :
    SpatialFrame (metricInChart g x) (chartAt E x x) (metricFrame hg x) :=
  Classical.choose_spec ((sourceOfMetric hg x).basis (chartAt E x x)
    ((chartAt E x).map_source (mem_chart_source E x)))

/-- The norms |df(x)| and |tr_g ∇df(x)| for a spatial map f. Both
connections are the Levi-Civita connections of the global metrics. -/
def metricSliceNorms (hg : IsSmoothRiemannianMetric E g) (h : Y → Bil F)
    (f : X → Y) (x : X) : ℝ × ℝ :=
  frameNorms (metricChristoffel (metricInChart g x))
    (metricChristoffel (metricInChart h (f x))) (metricInChart h (f x))
    (chartAt F (f x) ∘ f ∘ (chartAt E x).symm) (chartAt E x x) (metricFrame hg x)

variable [MeasurableSpace X] [MeasurableSpace E] {σ : Measure X}
    {w : ℕ → X × ℝ → Y} {e q : ℕ → X × ℝ → ℝ}

/-- Identify the estimates on local heat germs with the norms of the
time-zero maps, using the charts of the actual source and target. -/
theorem metricSliceNorms_eq
    (hg : IsSmoothRiemannianMetric E g) (hn : Hadamard.NPC h)
    (A : ∀ x : X, VolumeChart X E (Fin (Module.finrank ℝ E)) σ x)
    (H : HeatSequence A (targetOfNPC hn) w e q)
    (hc : ∀ x, (A x).c = chartAt E x)
    (hm : ∀ x, (A x).S.g = metricInChart g x)
    (hΓ : ∀ x, (A x).S.Γ = metricChristoffel (metricInChart g x))
    (j : ℕ) (x : X) :
    metricSliceNorms hg h (fun z => w j (z,0)) x = H.norms j x := by
  let U := (H.patch x j ((A x).c x,0)
    ⟨(A x).c.map_source (A x).center,by norm_num⟩).toGerm
  have he : SpatialFrame (A x).S.g ((A x).c x) (metricFrame hg x) := by
    rw [hm,hc]
    exact metricFrame_spec hg x
  refine Eq.trans ?_ (frameNorms_eq U he)
  change _ = frameNorms (A x).S.Γ
    (metricChristoffel (metricInChart h (w j ((A x).c.symm ((A x).c x),0))))
    (metricInChart h (w j ((A x).c.symm ((A x).c x),0)))
    (chartAt F (w j ((A x).c.symm ((A x).c x),0)) ∘
      (fun z => w j (z,0)) ∘ (A x).c.symm) ((A x).c x) (metricFrame hg x)
  rw [(A x).c.left_inv (A x).center,hΓ,hc]
  rfl

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
