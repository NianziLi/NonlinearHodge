import NonlinearBKNMorphism.Geometry.Correspondence.SubmersionIntegral

/-!
# Finite relative atlases without a bundle trivialization

Shrink each base chart before covering the inverse image of its closure.
Compactness gives finitely many source charts with the specified first
projection. They may overlap in arbitrary open subsets of the product.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SubmersionAtlas

open MeasureTheory Filter Set Coupling.Global
open scoped Topology ContDiff Manifold

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [TopologicalSpace S] [ChartedSpace B S]
    [MeasurableSpace B] [MeasurableSpace V] [MeasurableSpace X] [MeasurableSpace S]
    [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] [BorelSpace V] [BorelSpace B] [BorelSpace X]
    [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    {μ : Measure X} {τ : Measure B} {ν : Measure V} {σ : Measure S}
    [τ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    {f : X → S} {A : VolumeAtlas σ τ}
    (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (onto : ∀ x, Function.Surjective (D (B × V) B f x))
    (inv : ∀ c : OpenPartialHomeomorph X (B × V),
      ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ c c.source →
      ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ c.symm c.target →
      Nonempty (DensityChart.InverseDensity μ (τ.prod ν) c))

include hf onto inv

theorem of_shrinking (ha : A.Regular) (i : Fin A.count)
    (U : Set S) (ho : IsOpen U) (hsub : closure U ⊆ (A.patch i).chart.source) :
    Nonempty (SubmersionAtlas μ τ ν f ((A.patch i).chart.restrOpen U ho)) := by
  classical
  let q := (A.patch i).chart
  let K := f ⁻¹' closure U
  have hc : IsClosed K := isClosed_closure.preimage hf.continuous
  choose c mem cf ci maps projects using fun x : K =>
    Graphs.GraphVolume.Projecting.submersion_chart i x.val (hsub x.property) (ha.forward i) hf (onto _)
  obtain ⟨t,ht⟩ := hc.isCompact.elim_finite_subcover
    (fun x => (c x).source) (fun x => (c x).open_source)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem _⟩)
  let e := Fintype.equivFin (↥t)
  let k (j) := (e.symm j).val
  have cov (x : X) (hx : x ∈ K) : ∃ j, x ∈ (c (k j)).source := by
    obtain ⟨j,hj,hx'⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨e ⟨j,hj⟩,by simpa [k] using hx'⟩
  obtain ⟨w,hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,B × V) hc
    (fun j => (c (k j)).source) (fun _ => (c _).open_source)
    (fun x hx => mem_iUnion.mpr (cov x hx))
  let a (j) := Classical.choice (inv (c (k j)) (cf _) (ci _))
  refine ⟨{
    count := Fintype.card (↥t)
    patch := fun j => (a j).toDensityChart
    forward := fun j => cf (k j)
    inverse := fun j => ci (k j)
    jac := fun j => (a j).regular.congr (fun _ hx => indicator_of_mem hx _)
    projects := fun j => projects (k j)
    reads := ?_
    weight := fun j => w j
    smooth := fun j => (w j).contMDiff
    support := hw
    compact := fun _ => HasCompactSupport.of_compactSpace _
    nonneg := w.nonneg
    partition := fun x hx => w.sum_finsupport' _ (show x ∈ K from subset_closure hx.2)
      (Finset.subset_univ _) }⟩
  intro j x hx hy
  have hy' : q.symm ((c (k j) x).1) ∈ U := hy.2
  rw [projects (k j) x hx, q.left_inv (maps (k j) x hx)] at hy'
  exact ⟨maps (k j) x hx,hy'⟩

variable [T2Space S] [CompactSpace S] [IsManifold 𝓘(ℝ,B) ∞ S]

/-- Find a regular atlas for the original reference measure. Over
every one of its charts the fiber integral has compactly supported
coordinate representatives in finitely many submersion charts. -/
theorem refine_base (ha : A.Regular) :
    ∃ L : VolumeAtlas σ τ, L.Regular ∧
      ∀ j, Nonempty (SubmersionAtlas μ τ ν f (L.patch j).chart) := by
  choose i hi using A.covers
  choose U ho hm hu _ using fun s =>
    exists_open_between_and_isCompact_closure (isCompact_singleton (x := s))
      (A.patch (i s)).chart.open_source (singleton_subset_iff.mpr (hi s))
  let p (s : S) := (A.patch (i s)).restrictOpen (U s) (ho s)
  have cf (s : S) : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (p s).chart (p s).chart.source :=
    (ha.forward (i s)).mono fun _ h => h.1
  have ci (s : S) : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (p s).chart.symm (p s).chart.target :=
    (ha.inverse (i s)).mono fun _ h => h.1
  have hj (s : S) : ContinuousOn (p s).jac (p s).chart.source :=
    ((ha.jac (i s)).mono (show (p s).chart.source ⊆ (A.patch (i s)).chart.source from
      fun _ h => h.1)).congr fun _ h => indicator_of_mem h.2 _
  let C : VolumeCover σ τ S := {
    patch := p
    forward := fun s _ h => (cf s).contMDiffAt ((p s).chart.open_source.mem_nhds h)
    inverse := fun s _ h => (ci s).contMDiffAt ((p s).chart.open_target.mem_nhds h)
    covers := fun s => ⟨s,hi s,hm s (mem_singleton _)⟩ }
  exact ⟨C.toVolumeAtlas,⟨fun j => cf (C.index j),fun j => ci (C.index j),
    fun j => hj (C.index j)⟩,fun j =>
    of_shrinking hf onto inv ha (i (C.index j)) _ (ho (C.index j)) (hu (C.index j))⟩

end NonlinearBKNMorphism.Bochner.SubmersionAtlas
