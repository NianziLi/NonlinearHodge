import NonlinearBKNMorphism.Analysis.Bochner.MetricVolume

/-!
# Smooth volume atlases subordinate to open covers

We construct a continuous positive metric by patching Euclidean metrics
in finitely many tangent trivializations. For any continuous positive
metric the local volume formula survives restriction to smaller open
sets. This allows one to impose any local condition on chart sources
which is preserved under passing to subsets.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner
open Bundle FiberBundle Filter Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X]

section Coordinates

variable [MeasurableSpace E] [MeasurableSpace X]
    {μ : Measure X} {ν : Measure E}

namespace DensityChart

/-- A continuous test with support in the smaller range automatically
vanishes at images of points removed from the source. -/
def restrictOpen (p : DensityChart μ ν) (U : Set X) (hu : IsOpen U) :
    DensityChart μ ν where
  chart := p.chart.restrOpen U hu
  jac := U.indicator p.jac
  outside x hx := by
    by_cases h : x ∈ U
    · rw [indicator_of_mem h]
      exact p.outside x fun t => hx ⟨t,h⟩
    · exact indicator_of_notMem h _
  positive x hx := by
    rw [indicator_of_mem hx.2]
    exact p.positive x hx.1
  transfer f hf hc hs := by
    have eq : (fun x => U.indicator p.jac x * f (p.chart.restrOpen U hu x)) =
        (fun x => p.jac x * f (p.chart x)) := by
      funext x
      by_cases h : x ∈ U
      · rw [indicator_of_mem h]
        rfl
      rw [indicator_of_notMem h, zero_mul]
      by_cases hx : x ∈ p.chart.source
      · have hz : f (p.chart x) = 0 := by
          by_contra hn
          have ht := (p.chart.restrOpen U hu).map_target (hs (subset_tsupport f hn))
          exact h (by simpa only [p.chart.left_inv hx] using
            (show p.chart.symm (p.chart x) ∈ U from ht.2))
        rw [hz, mul_zero]
      · rw [p.outside _ hx, zero_mul]
    rw [eq]
    exact p.transfer f hf hc (fun _ ht => (hs ht).1)

end DensityChart

/-- Smooth chart maps in both directions and a continuous positive
inverse density in the interior. Positivity is part of DensityChart. -/
structure VolumeAtlas.Regular [ChartedSpace E X] (A : VolumeAtlas μ ν) : Prop where
  forward : ∀ i, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (A.patch i).chart (A.patch i).chart.source
  inverse : ∀ i, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (A.patch i).chart.symm (A.patch i).chart.target
  jac : ∀ i, ContinuousOn (A.patch i).jac (A.patch i).chart.source

end Coordinates

variable [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [FiniteDimensional ℝ E] [CompactSpace X] [T2Space X]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace MetricTensor

local notation "TS" => TangentBundle 𝓘(ℝ,E) X

/-- Pull a Euclidean inner product back through one tangent trivialization.
Away from its base set the value is immaterial. -/
private def coord (a x : X) : E →ₗ[ℝ] E :=
  ((trivializationAt E (TangentSpace 𝓘(ℝ,E)) a).continuousLinearMapAt ℝ x).toLinearMap

private def euclidean (b : Module.Basis ι ℝ E) (a x : X) : LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (fun v w => ∑ i, b.coord i (coord a x v) * b.coord i (coord a x w))
    (by intros; simp [add_mul, Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum, mul_assoc])
    (by intros; simp [mul_add, Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum, mul_left_comm])

omit [FiniteDimensional ℝ E] [CompactSpace X] [T2Space X] [DecidableEq ι] in
private theorem euclidean_apply (b : Module.Basis ι ℝ E) (a x : X) (v w : E) :
    euclidean b a x v w = ∑ i, b.coord i (coord a x v) * b.coord i (coord a x w) := rfl

omit [FiniteDimensional ℝ E] [CompactSpace X] [T2Space X] [DecidableEq ι] in
private theorem euclidean_pos (b : Module.Basis ι ℝ E) (a x : X)
    (h : x ∈ (chartAt E a).source) (v : E) (hv : v ≠ 0) :
    0 < euclidean b a x v v := by
  let T := trivializationAt E (TangentSpace 𝓘(ℝ,E)) a
  have hn : coord a x v ≠ 0 := by
    intro he
    have h₀ : T.continuousLinearMapAt ℝ x v = 0 := he
    have hx : x ∈ T.baseSet := h
    have ht := T.symmL_continuousLinearMapAt (R := ℝ) hx v
    rw [h₀, map_zero] at ht
    exact hv ht.symm
  have hi : ∃ i, b.coord i (coord a x v) ≠ 0 := by
    by_contra! hz
    apply hn
    apply b.ext_elem
    intro i
    simpa only [map_zero, Finsupp.zero_apply, Module.Basis.coord_apply] using hz i
  obtain ⟨i,hi⟩ := hi
  rw [euclidean_apply]
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

omit [CompactSpace X] [T2Space X] [DecidableEq ι] in
private theorem euclidean_regular (b : Module.Basis ι ℝ E) (a x : X)
    (hx : x ∈ (chartAt E a).source) (v w : X → E)
    (hv : ContinuousAt (fun y => (⟨y,v y⟩ : TS)) x)
    (hw : ContinuousAt (fun y => (⟨y,w y⟩ : TS)) x) :
    ContinuousAt (fun y => euclidean b a y (v y) (w y)) x := by
  let T := trivializationAt E (TangentSpace 𝓘(ℝ,E)) a
  have ht : x ∈ T.baseSet := hx
  have co (p : X → E) (hp : ContinuousAt (fun y => (⟨y,p y⟩ : TS)) x) :
      ContinuousAt (fun y => coord a y (p y)) x := by
    have hmem : (⟨x,p x⟩ : TS) ∈ T.source := T.mem_source.mpr ht
    have hc := T.continuousOn.continuousAt (T.open_source.mem_nhds hmem)
    apply (hc.comp (f := fun y => (⟨y,p y⟩ : TS)) hp).snd.congr_of_eventuallyEq
    filter_upwards [T.open_baseSet.mem_nhds ht] with y hy
    exact T.continuousLinearMapAt_apply_of_mem ℝ hy (p y)
  simp_rw [euclidean_apply]
  unfold ContinuousAt
  refine tendsto_finsetSum _ fun i _ => ?_
  have c := (b.coord i).toContinuousLinearMap.continuous
  exact (c.continuousAt.comp (co v hv)).mul (c.continuousAt.comp (co w hw))

omit [DecidableEq ι] in
/-- A compact manifold admits a positive continuous metric on its real
tangent bundle. Compactness gives a finite set of local frames. -/
theorem exists_continuous (b : Module.Basis ι ℝ E) : Nonempty (MetricTensor E X) := by
  classical
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => (chartAt E x).source) (fun x => (chartAt E x).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source E x⟩)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E) isClosed_univ
    (fun i : ↥t => (chartAt E i.val).source) (fun i => (chartAt E i.val).open_source)
    (fun x _ => by
      obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩)
  let G (x : X) : LinearMap.BilinForm ℝ E := ∑ i : ↥t, ρ i x • euclidean b i.val x
  refine ⟨G, ?_, ?_, ?_⟩
  · intro x v w
    simp only [G, LinearMap.sum_apply, LinearMap.smul_apply, euclidean_apply]
    simp_rw [fun i (j : ι) => mul_comm (b.coord j (coord i x v)) (b.coord j (coord i x w))]
  · intro x v hv
    simp only [G, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    obtain ⟨i,hi⟩ := ρ.exists_pos_of_mem (mem_univ x)
    have hx := hρ i (subset_tsupport (ρ i) hi.ne')
    refine Finset.sum_pos' (fun j _ => mul_nonneg (ρ.nonneg _ _) ?_)
      ⟨i, Finset.mem_univ i, mul_pos hi (euclidean_pos b i.val x hx v hv)⟩
    rw [euclidean_apply]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  · intro x p q hp hq
    simp only [G, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    unfold ContinuousAt
    refine tendsto_finsetSum _ fun i _ => ?_
    change ContinuousAt (fun y => ρ i y * euclidean b i.val y (p y) (q y)) x
    by_cases hx : x ∈ tsupport (ρ i)
    · exact (ρ i).contMDiff.continuous.continuousAt.mul (euclidean_regular b i.val x (hρ i hx) p q hp hq)
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      rw [hy, Pi.zero_apply, zero_mul]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]

/-- Restrict each preferred volume chart to a permitted neighborhood
and then form a subordinate partition using a finite subcover. -/
theorem exists_subordinate [SecondCountableTopology X]
    (g : MetricTensor E X) (b : Module.Basis ι ℝ E) (n : ℕ)
    (Good : Set X → Prop) (mono : ∀ U V, U ⊆ V → Good V → Good U)
    (localGood : ∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧ Good U) :
    ∃ A : VolumeAtlas (g.volume b n) b.addHaar,
      A.Regular ∧ ∀ i, Good (A.patch i).chart.source := by
  choose U ho hm hg using localGood
  let p (x : X) := (g.inverseDensity b n x).toDensityChart.restrictOpen (U x) (ho x)
  have forward (x : X) :
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (p x).chart (p x).chart.source :=
    (contMDiffOn_chart (I := 𝓘(ℝ,E)) (x := x)).mono (fun _ hs => hs.1)
  have inverse (x : X) :
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (p x).chart.symm (p x).chart.target :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (x := x)).mono (fun _ hs => hs.1)
  have jac (x : X) : ContinuousOn (p x).jac (p x).chart.source := by
    let h := g.inverseDensity b n x
    apply (h.regular.mono (show (p x).chart.source ⊆ (chartAt E x).source from inter_subset_left)).congr
    intro z hz
    change (U x).indicator ((chartAt E x).source.indicator h.J) z = _
    rw [indicator_of_mem hz.2, indicator_of_mem (show z ∈ (chartAt E x).source from hz.1)]
  let C : VolumeCover (g.volume b n) b.addHaar X := {
    patch := p
    forward := fun x _ hx => (forward x).contMDiffAt ((p x).chart.open_source.mem_nhds hx)
    inverse := fun x _ hx => (inverse x).contMDiffAt ((p x).chart.open_target.mem_nhds hx)
    covers := fun x => ⟨x,mem_chart_source E x,hm x⟩ }
  refine ⟨C.toVolumeAtlas, ⟨fun i => forward (C.index i), fun i => inverse (C.index i),
    fun i => jac (C.index i)⟩, fun i => ?_⟩
  exact mono _ (U (C.index i)) (fun _ hx => hx.2) (hg _)

end MetricTensor

/-- A smooth volume atlas for any local hereditary condition on the
chart domains. A standard choice is containment in a trivializing open set. -/
theorem VolumeAtlas.exists_subordinate
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
    (b : Module.Basis ι ℝ E) (Good : Set X → Prop)
    (mono : ∀ U V, U ⊆ V → Good V → Good U)
    (localGood : ∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧ Good U) :
    ∃ μ : Measure X, IsLocallyFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧
      ∃ A : VolumeAtlas μ b.addHaar, A.Regular ∧ ∀ i, Good (A.patch i).chart.source := by
  let _ : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  obtain ⟨g⟩ := MetricTensor.exists_continuous (X := X) b
  exact ⟨g.volume b 0, g.locallyFinite b 0, g.openPos b 0,
    g.exists_subordinate b 0 Good mono localGood⟩

end NonlinearBKNMorphism.Bochner
