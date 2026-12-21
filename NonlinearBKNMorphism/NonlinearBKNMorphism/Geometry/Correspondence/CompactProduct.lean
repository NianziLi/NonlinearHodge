import NonlinearBKNMorphism.Geometry.Correspondence.ProductCoordinates
import NonlinearBKNMorphism.Geometry.Correspondence.FormContinuity
import NonlinearBKNMorphism.Analysis.Bochner.SubordinateAtlas

/-!
# Product coordinates for compact bundles

A trivialization identifies the typical fiber with the continuous
image of a closed fiber in the compact total space. We choose base
charts inside trivializing open sets and pair them with charts on the
typical fiber. No volume measure on the total space is needed here.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.ProductCoordinates

open MeasureTheory Set
open scoped Manifold ContDiff
open NzLean.ComplexGeometry.Definition21 NzLean.DifferentialGeometry.Bundle214

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    (P : ComplexFiberBundleOver B V X S Y)

/-- Each point of the model fiber gives a preimage of the chosen base
point in any trivialization over that point. -/
theorem trivialization_preimage (s : S) {U : Set S} {e : OpenPartialHomeomorph X (S × Y)}
    (hs : s ∈ U) (tr : SmoothTrivialization (B := B) (V := V) P.f U e) (y : Y) :
    P.f (e.symm (s,y)) = s ∧ (e (e.symm (s,y))).2 = y := by
  have h : (s,y) ∈ e.target := by rw [tr.target_eq]; exact ⟨hs,trivial⟩
  rw [← tr.over_base _ (e.map_target h), e.right_inv h]
  exact ⟨rfl,rfl⟩

theorem projection_surjective [Nonempty Y] : Function.Surjective P.f := by
  intro s
  obtain ⟨U,e,hs,tr⟩ := P.locallyTrivial s
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact ⟨_,(trivialization_preimage P s hs tr y).1⟩

variable [CompactSpace X]

include P in
theorem compact_base : CompactSpace S := by
  apply isCompact_univ_iff.mp
  rw [← Set.range_eq_univ.mpr P.surjective]
  exact isCompact_range P.smooth.continuous

include P in
theorem compact_fiber [Nonempty S] : CompactSpace Y := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨U,e,hs,tr⟩ := P.locallyTrivial s
  let Z := P.f ⁻¹' {s}
  have hz : IsCompact Z := (isClosed_singleton.preimage P.smooth.continuous).isCompact
  have sub : Z ⊆ e.source := by
    rw [tr.source_eq]
    exact preimage_mono (singleton_subset_iff.mpr hs)
  have hit : (fun x => (e x).2) '' Z = univ := by
    apply eq_univ_of_forall
    intro y
    have he := trivialization_preimage P s hs tr y
    exact ⟨e.symm (s,y), he.1, he.2⟩
  exact isCompact_univ_iff.mp (hit ▸ hz.image_of_continuousOn (e.continuousOn.mono sub).snd)

omit [CompactSpace X] in
include P in
theorem nonempty_fiber [Nonempty S] : Nonempty Y := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨_,e,_⟩ := P.locallyTrivial s
  obtain ⟨x,_⟩ := P.surjective s
  exact ⟨(e x).2⟩

end NonlinearBKNMorphism.Bochner.ProductCoordinates

namespace NonlinearBKNMorphism.Bochner.VolumeAtlas

open MeasureTheory

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [MeasurableSpace E] [MeasurableSpace M] [ChartedSpace E M]
    {μ : Measure M} {ν : Measure E} (A : VolumeAtlas μ ν)
    [Fintype ι] (b : Module.Basis ι ℝ E)

/-- Prescribe the basis independently of the charts and their cutoffs. -/
def inCoordinates : VolumeAtlas μ ν :=
  { A with dim := Fintype.card ι, basis := b.reindex (Fintype.equivFin ι) }

theorem regular_inCoordinates (h : A.Regular) : (A.inCoordinates b).Regular :=
  ⟨h.forward,h.inverse,h.jac⟩

/-- The specified vectors are used with their original normalization.
Only the type indexing the vectors may have changed. -/
def UsesBasis : Prop := ∃ r : ι ≃ Fin A.dim, ∀ i, A.basis (r i) = b i

theorem inCoordinates_usesBasis : (A.inCoordinates b).UsesBasis b := by
  refine ⟨Fintype.equivFin ι, fun i => ?_⟩
  change b.reindex (Fintype.equivFin ι) (Fintype.equivFin ι i) = b i
  rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]

end NonlinearBKNMorphism.Bochner.VolumeAtlas

namespace NonlinearBKNMorphism.Bochner.ProductCoordinates

open MeasureTheory Set
open scoped Manifold ContDiff
open NzLean.ComplexGeometry.Definition21 NzLean.DifferentialGeometry.Bundle214

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    (P : ComplexFiberBundleOver B V X S Y)

local instance : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

/-- This condition is inherited by restrictions of base charts. -/
def trivializing (U : Set S) : Prop :=
  ∃ (W : Set S) (e : OpenPartialHomeomorph X (S × Y)), U ⊆ W ∧
    SmoothTrivialization (B := B) (V := V) P.f W e

theorem trivializing_mono (U W : Set S) (h : U ⊆ W) (t : trivializing P W) :
    trivializing P U := by
  obtain ⟨Z,e,k,hz⟩ := t
  exact ⟨Z,e,h.trans k,hz⟩

theorem local_trivializing (s : S) : ∃ U, IsOpen U ∧ s ∈ U ∧ trivializing P U := by
  obtain ⟨U,e,hs,tr⟩ := P.locallyTrivial s
  exact ⟨U,tr.open_base,hs,U,e,Subset.rfl,tr⟩

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace X] [Nonempty S]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis ι ℝ B) (v : Module.Basis κ ℝ V)

/-- Both measures may be prescribed by continuous positive metrics,
using arbitrary bases and the chosen factorial normalizations. -/
theorem exists_metric_product (g : MetricTensor B S) (k : MetricTensor V Y)
    (m n : ℕ) :
    ∃ (A : VolumeAtlas (g.volume b m) b.addHaar) (C : VolumeAtlas (k.volume v n) v.addHaar),
      A.Regular ∧ C.Regular ∧ A.UsesBasis b ∧ C.UsesBasis v ∧
      Nonempty (ProductCoordinates A C P.f) := by
  let _ : CompactSpace S := compact_base P
  let _ : CompactSpace Y := compact_fiber P
  obtain ⟨A,hA,ht⟩ := g.exists_subordinate b m (trivializing P) (trivializing_mono P)
    (local_trivializing P)
  obtain ⟨C,hC,_⟩ := k.exists_subordinate v n (fun _ => True) (fun _ _ _ h => h)
    (fun y => ⟨univ,isOpen_univ,mem_univ y,trivial⟩)
  exact ⟨A.inCoordinates b, C.inCoordinates v, A.regular_inCoordinates b hA,
    C.regular_inCoordinates v hC, A.inCoordinates_usesBasis b, C.inCoordinates_usesBasis v,
    ⟨ofBundle P _ _ hA.forward hA.inverse hC.forward hC.inverse ht⟩⟩

/-- Choose both measures and regular volume atlases on a compact bundle.
Neither a measure on the total space nor a preferred list of
trivializations is required. -/
theorem exists_regular_product :
    ∃ (σ : Measure S) (δ : Measure Y),
      IsLocallyFiniteMeasure σ ∧ σ.IsOpenPosMeasure ∧
      IsLocallyFiniteMeasure δ ∧ δ.IsOpenPosMeasure ∧
      ∃ (A : VolumeAtlas σ b.addHaar) (C : VolumeAtlas δ v.addHaar),
        A.Regular ∧ C.Regular ∧ A.UsesBasis b ∧ C.UsesBasis v ∧
        Nonempty (ProductCoordinates A C P.f) := by
  let _ : CompactSpace S := compact_base P
  let _ : CompactSpace Y := compact_fiber P
  obtain ⟨g⟩ := MetricTensor.exists_continuous (X := S) b
  obtain ⟨k⟩ := MetricTensor.exists_continuous (X := Y) v
  exact ⟨g.volume b 0,k.volume v 0,g.locallyFinite b 0,g.openPos b 0,k.locallyFinite v 0,
    k.openPos v 0,exists_metric_product P b v g k 0 0⟩

end NonlinearBKNMorphism.Bochner.ProductCoordinates
