import NonlinearBKNMorphism.Geometry.Subfibrations.Completeness
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Completeness under domination of a pullback metric

For a smooth map the inequality on tangent vectors implies the
corresponding inequality for lengths and then for Riemannian distances.
No lower bound on the rank of the differential is needed. The compactness
argument can be run either on the whole inverse image or on a single
sheet over a neighborhood of the limiting point.
-/

noncomputable section

open Bundle Filter MeasureTheory Manifold Topology Set Metric
open scoped Manifold ENNReal ContDiff

namespace NonlinearBKNMorphism.Subfibrations

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {M S : Type*}

section Lengths

variable [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace S] [ChartedSpace K S]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [RiemannianBundle (fun s : S => TangentSpace J s)]
    {p : M → S}

/-- Pointwise tensor inequality `p* gS ≤ gM`, also meaningful at branch points. -/
def DominatesPullback (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [RiemannianBundle (fun s : S => TangentSpace J s)] (p : M → S) : Prop :=
  ∀ x (v : TangentSpace I x),
    inner ℝ (mfderiv I J p x v) (mfderiv I J p x v) ≤ inner ℝ v v

namespace DominatesPullback

theorem derivative_le (h : DominatesPullback I J p) (x : M) (v : TangentSpace I x) :
    ‖mfderiv I J p x v‖ₑ ≤ ‖v‖ₑ := by
  have h' := h x v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)] at h'
  simp only [eNorm, nnNorm]
  exact_mod_cast h'

theorem length_le (h : DominatesPullback I J p) (hp : ContMDiff I J 1 p)
    {a b : ℝ} {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ,ℝ) I 1 γ (Icc a b)) :
    pathELength J (p ∘ γ) a b ≤ pathELength I γ a b := by
  rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo]
  apply setLIntegral_mono' measurableSet_Ioo
  intro t ht
  have hgt := (hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
  rw [mfderiv_comp t (hp.mdifferentiable one_ne_zero _) hgt]
  exact h.derivative_le _ _

theorem riemannianEDist_le (h : DominatesPullback I J p) (hp : ContMDiff I J 1 p)
    (x y : M) : riemannianEDist J (p x) (p y) ≤ riemannianEDist I x y := by
  by_contra! he
  obtain ⟨γ,hx,hy,hγ,hl⟩ := exists_lt_of_riemannianEDist_lt he
  have hh := riemannianEDist_le_pathELength (hp.comp_contMDiffOn hγ)
    (congrArg p hx) (congrArg p hy) zero_le_one
  exact hl.not_ge (hh.trans (h.length_le hp hγ))

end DominatesPullback
end Lengths

section Distances

variable [PseudoEMetricSpace M] [ChartedSpace H M]
    [PseudoEMetricSpace S] [ChartedSpace K S]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [RiemannianBundle (fun s : S => TangentSpace J s)]
    [IsRiemannianManifold I M] [IsRiemannianManifold J S]
    {p : M → S}

theorem DominatesPullback.lipschitz (h : DominatesPullback I J p)
    (hp : ContMDiff I J 1 p) : LipschitzWith 1 p := by
  intro x y
  rw [ENNReal.coe_one, one_mul, IsRiemannianManifold.out (I := J),
    IsRiemannianManifold.out (I := I)]
  exact h.riemannianEDist_le hp x y

/-- Global properness gives completeness even for the extended distance
on a disconnected manifold. -/
theorem DominatesPullback.complete_of_proper [CompleteSpace S]
    (h : DominatesPullback I J p) (hp : ContMDiff I J 1 p)
    (proper : IsProperMap p) : CompleteSpace M := by
  apply EMetric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨s,hs⟩ := cauchySeq_tendsto_of_complete
    ((h.lipschitz hp).uniformContinuous.comp_cauchySeq hu)
  have hk := proper.isCompact_preimage hs.isCompact_insert_range
  have he : ∀ᶠ n in atTop, u n ∈ p ⁻¹' insert s (range (p ∘ u)) :=
    Eventually.of_forall fun n => Or.inr ⟨n,rfl⟩
  obtain ⟨x,-,hx⟩ := hk.isComplete (map u atTop) hu (le_principal_iff.mpr he)
  exact ⟨x,hx⟩

end Distances

section Sheets

variable [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

/-- Every Riemannian open ball is path connected. The argument uses
an approximating path for each endpoint and requires no geodesics. -/
theorem riemannian_ball_pathConnected (I : ModelWithCorners ℝ E H)
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
    (x : M) {r : ℝ} (hr : 0 < r) : IsPathConnected (ball x r) := by
  refine ⟨x,mem_ball_self hr,?_⟩
  intro y hy
  have he : riemannianEDist I x y < ENNReal.ofReal r := by
    rw [← IsRiemannianManifold.out, edist_lt_ofReal, dist_comm]
    exact hy
  obtain ⟨γ,hx,hy,hγ,hl⟩ := exists_lt_of_riemannianEDist_lt he
  apply JoinedIn.ofLine hγ.continuousOn hx hy
  rintro _ ⟨t,ht,rfl⟩
  rw [mem_ball, dist_comm, ← edist_lt_ofReal, IsRiemannianManifold.out (I := I)]
  exact lt_of_le_of_lt (riemannianEDist_le_pathELength
    (hγ.mono (Icc_subset_Icc le_rfl ht.2)) hx rfl ht.1)
    ((pathELength_mono le_rfl ht.2).trans_lt hl)

variable [MetricSpace S] [ChartedSpace K S]
    [RiemannianBundle (fun s : S => TangentSpace J s)] [IsRiemannianManifold J S]
    {p : M → S}

theorem DominatesPullback.complete_on_sheets [CompleteSpace S]
    (h : DominatesPullback I J p) (hp : ContMDiff I J 1 p)
    (proper : LocallyProperOnSheets p) : CompleteSpace M := by
  refine complete_of_locallyProperOnSheets (h.lipschitz hp) ?_ proper
  intro ε hε
  obtain ⟨r,hr,hrε⟩ := exists_between hε
  exact ⟨r,hr,hrε,fun x => (riemannian_ball_pathConnected I x hr).isConnected.isPreconnected⟩

end Sheets

section Intrinsic

variable (I M) in
/-- Completeness of the distance constructed from the given
Riemannian bundle. It induces the original manifold topology. -/
def RiemannianComplete [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [T3Space M] : Prop :=
  let _ := EMetricSpace.ofRiemannianMetric I M
  CompleteSpace M

variable [TopologicalSpace M] [ChartedSpace H M] [T3Space M]
    [TopologicalSpace S] [ChartedSpace K S] [T3Space S]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I 1 M]
    [RiemannianBundle (fun s : S => TangentSpace J s)] [IsManifold J 1 S]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle F (fun s : S => TangentSpace J s)]
    {p : M → S}

theorem DominatesPullback.riemannianComplete_of_proper
    (h : DominatesPullback I J p) (hp : ContMDiff I J 1 p)
    (proper : IsProperMap p) (hs : RiemannianComplete J S) :
    RiemannianComplete I M := by
  let _ := EMetricSpace.ofRiemannianMetric I M
  let _ := EMetricSpace.ofRiemannianMetric J S
  let _ : CompleteSpace S := hs
  exact h.complete_of_proper hp proper


/-- On a connected manifold the intrinsic distance is finite. -/
abbrev riemannianMetricSpace (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T3Space M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [PreconnectedSpace M] : MetricSpace M := by
  let _ := EMetricSpace.ofRiemannianMetric I M
  refine EMetricSpace.toMetricSpace fun x y => ?_
  rw [edist_comm, ← lt_top_iff_ne_top, ← mem_eball]
  exact isPreconnected_univ.subset_isClopen isClopen_eball_top
    ⟨x, mem_univ _, by simp⟩ (mem_univ _)

theorem DominatesPullback.riemannianComplete_on_sheets
    [PreconnectedSpace M] [PreconnectedSpace S]
    (h : DominatesPullback I J p) (hp : ContMDiff I J 1 p)
    (proper : letI := riemannianMetricSpace I M
              letI := riemannianMetricSpace J S
              LocallyProperOnSheets p)
    (hs : RiemannianComplete J S) : RiemannianComplete I M := by
  let _ := riemannianMetricSpace I M
  let _ := riemannianMetricSpace J S
  let _ : CompleteSpace S := hs
  exact h.complete_on_sheets hp proper

end Intrinsic

section Metrics

variable [TopologicalSpace M] [ChartedSpace H M] [T3Space M] [IsManifold I 1 M]
    [TopologicalSpace S] [ChartedSpace K S] [T3Space S] [IsManifold J 1 S]
    {p : M → S}

/-- Completeness for a specified continuous metric, using its own path distance. -/
def MetricComplete (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]
    (g : ContinuousRiemannianMetric E (fun x : M => TangentSpace I x)) : Prop :=
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  RiemannianComplete I M

/-- The metric part of Lemma 5.3 for a proper map. Only the quadratic
forms are compared, including at points where the differential vanishes. -/
theorem metricComplete_of_proper
    (g : ContinuousRiemannianMetric E (fun x : M => TangentSpace I x))
    (b : ContinuousRiemannianMetric F (fun s : S => TangentSpace J s))
    (hp : ContMDiff I J 1 p) (proper : IsProperMap p)
    (dom : ∀ x v, b.inner (p x) (mfderiv I J p x v) (mfderiv I J p x v) ≤ g.inner x v v)
    (hs : MetricComplete J b) : MetricComplete I g := by
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun s : S => TangentSpace J s) := ⟨b.toRiemannianMetric⟩
  exact DominatesPullback.riemannianComplete_of_proper (p := p) (I := I) (J := J) dom hp proper hs


/-- A smooth metric can be supplied directly, with no metric-space or
distance comparison data on the source. -/
theorem smoothMetricComplete_of_proper
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (b : ContMDiffRiemannianMetric J ∞ F (fun s : S => TangentSpace J s))
    (hp : ContMDiff I J ∞ p) (proper : IsProperMap p)
    (dom : ∀ x v, b.inner (p x) (mfderiv I J p x v) (mfderiv I J p x v) ≤ g.inner x v v)
    (hs : MetricComplete J b.toContinuousRiemannianMetric) :
    MetricComplete I g.toContinuousRiemannianMetric :=
  metricComplete_of_proper g.toContinuousRiemannianMetric b.toContinuousRiemannianMetric
    (hp.of_le (by simp)) proper dom hs

end Metrics


end NonlinearBKNMorphism.Subfibrations
