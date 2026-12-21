import NonlinearBKNMorphism.Geometry.Subfibrations.RiemannianCompleteness

/-!
# Completeness from properness on each local component

A Cauchy sequence projects to a convergent sequence. A short path joins
any two terms of a sufficiently late tail inside a single component of
the inverse image. Thus one compactness argument suffices, even for
disconnected sources and infinitely many sheets.
-/

noncomputable section
open Bundle Filter Manifold Topology Set Metric
open scoped Manifold ENNReal ContDiff

namespace NonlinearBKNMorphism.Subfibrations

variable {M S : Type*}

section Topology

variable [TopologicalSpace M] [TopologicalSpace S]

/-- Properness on each sheet, stated using only the original topologies. -/
def ProperOnComponents (p : M → S) : Prop :=
  ∀ s, ∃ U ∈ 𝓝 s, ∀ x ∈ p ⁻¹' U, IsProperMap
    (fun z : connectedComponentIn (p ⁻¹' U) x =>
      (⟨p z.1,connectedComponentIn_subset (p ⁻¹' U) x z.2⟩ : U))

end Topology

theorem properOnComponents_iff [MetricSpace M] [MetricSpace S] (p : M → S) :
    ProperOnComponents p ↔ LocallyProperOnSheets p := Iff.rfl

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}

section Extended

variable [EMetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

theorem riemannian_eball_pathConnected (I : ModelWithCorners ℝ E H)
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
    (x : M) {r : ℝ≥0∞} (hr : 0 < r) : IsPathConnected (eball x r) := by
  refine ⟨x,mem_eball_self hr,?_⟩
  intro y hy
  have he : riemannianEDist I x y < r := by
    rw [← IsRiemannianManifold.out, edist_comm]
    exact hy
  obtain ⟨γ,hx,hy,hγ,hl⟩ := exists_lt_of_riemannianEDist_lt he
  apply JoinedIn.ofLine hγ.continuousOn hx hy
  rintro _ ⟨t,ht,rfl⟩
  rw [mem_eball, edist_comm, IsRiemannianManifold.out (I := I)]
  exact lt_of_le_of_lt (riemannianEDist_le_pathELength
    (hγ.mono (Icc_subset_Icc le_rfl ht.2)) hx rfl ht.1)
    ((pathELength_mono le_rfl ht.2).trans_lt hl)

variable [EMetricSpace S] [ChartedSpace K S]
    [RiemannianBundle (fun s : S => TangentSpace J s)] [IsRiemannianManifold J S]
    {p : M → S}

theorem DominatesPullback.complete_on_components [CompleteSpace S]
    (h : DominatesPullback I J p) (hp : ContMDiff I J 1 p)
    (proper : ProperOnComponents p) : CompleteSpace M := by
  apply EMetric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨s,hs⟩ := cauchySeq_tendsto_of_complete
    ((h.lipschitz hp).uniformContinuous.comp_cauchySeq hu)
  obtain ⟨U,hU,hsheets⟩ := proper s
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedEBall.mem_iff.mp hU
  have hr₂ := ENNReal.half_pos hr.ne'
  obtain ⟨N,hN⟩ := EMetric.cauchySeq_iff.mp hu (r/2) hr₂
  obtain ⟨k,hk,hd⟩ := ((eventually_ge_atTop N).and
    (hs.eventually (eball_mem_nhds s hr₂))).exists
  have hball : eball (u k) (r/2) ⊆ p ⁻¹' U := by
    intro z hz
    have hl : edist (p z) (p (u k)) ≤ edist z (u k) := by
      simpa using (h.lipschitz hp) z (u k)
    apply hsub
    change edist (p z) s ≤ r
    exact (edist_triangle _ (p (u k)) _).trans
      ((add_le_add (hl.trans (mem_eball.mp hz).le) (mem_eball.mp hd).le).trans_eq
        (ENNReal.add_halves r))
  have hcomp := (riemannian_eball_pathConnected I (u k) hr₂).isConnected.isPreconnected
  have hc : ∀ᶠ n in atTop, u n ∈ connectedComponentIn (p ⁻¹' U) (u k) :=
    (eventually_ge_atTop N).mono fun n hn =>
      hcomp.subset_connectedComponentIn (mem_eball_self hr₂) hball (hN n hn k hk)
  let A := insert s (range (p ∘ u)) ∩ closedEBall s r
  have hA : A ⊆ U := inter_subset_right.trans hsub
  have hK : IsCompact A := hs.isCompact_insert_range.inter_right isClosed_closedEBall
  have hU' : IsCompact ((Subtype.val : U → S) ⁻¹' A) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset
      (show A ⊆ range (Subtype.val : U → S) by simpa using hA)]
    exact hK
  have hh := ((hsheets (u k) (hball (mem_eball_self hr₂))).isCompact_preimage
    hU').image continuous_subtype_val
  obtain ⟨y,-,hy⟩ := hh.isComplete (map u atTop) hu (le_principal_iff.mpr (by
    rw [Filter.mem_map]
    filter_upwards [hc, hs.eventually (closedEBall_mem_nhds s hr)] with n hn hr'
    exact ⟨⟨u n,hn⟩,⟨Or.inr ⟨n,rfl⟩,hr'⟩,rfl⟩))
  exact ⟨y,hy⟩

end Extended

/-- The distance and topology are those determined by the supplied
metrics. The source and the target need not be connected. -/
theorem metricComplete_on_components
    [TopologicalSpace M] [ChartedSpace H M] [T3Space M] [IsManifold I 1 M]
    [TopologicalSpace S] [ChartedSpace K S] [T3Space S] [IsManifold J 1 S]
    {p : M → S}
    (g : ContinuousRiemannianMetric E (fun x : M => TangentSpace I x))
    (b : ContinuousRiemannianMetric F (fun s : S => TangentSpace J s))
    (hp : ContMDiff I J 1 p) (proper : ProperOnComponents p)
    (dom : ∀ x v, b.inner (p x) (mfderiv I J p x v) (mfderiv I J p x v) ≤ g.inner x v v)
    (hs : MetricComplete J b) : MetricComplete I g := by
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun s : S => TangentSpace J s) := ⟨b.toRiemannianMetric⟩
  let _ := EMetricSpace.ofRiemannianMetric I M
  let _ := EMetricSpace.ofRiemannianMetric J S
  let _ : CompleteSpace S := hs
  exact DominatesPullback.complete_on_components (p := p) (I := I) (J := J) dom hp proper

end NonlinearBKNMorphism.Subfibrations
