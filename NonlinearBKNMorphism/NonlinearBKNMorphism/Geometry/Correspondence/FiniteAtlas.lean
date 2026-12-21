import NonlinearBKNMorphism.Analysis.Integration.CoordinateVolume
import NonlinearBKNMorphism.Geometry.Correspondence.ProductCoordinates

/-!
# Finite volume covers with their original indices

A finite system of charts can encode additional structure, for example
a base chart and a fiber chart. Keep every chart, even if its weight
in the partition vanishes everywhere. Only the index set is changed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.VolumeCover

open MeasureTheory Set
open scoped Manifold ContDiff

variable {E S ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace S] [MeasurableSpace E] [MeasurableSpace S] [ChartedSpace E S]
    {μ : Measure S} {ν : Measure E} [Fintype ι] (C : VolumeCover μ ν ι)

theorem all_cover (x : S) : ∃ j, x ∈ (C.patch ((Fintype.equivFin ι).symm j)).chart.source := by
  obtain ⟨i,hi⟩ := C.covers x
  exact ⟨Fintype.equivFin ι i, by simpa using hi⟩

variable [CompactSpace S] [FiniteDimensional ℝ E] [T2Space S] [IsManifold 𝓘(ℝ,E) ∞ S]

private theorem exists_all_weights :
    ∃ f : SmoothPartitionOfUnity (Fin (Fintype.card ι)) 𝓘(ℝ,E) S univ,
      f.IsSubordinate (fun j => (C.patch ((Fintype.equivFin ι).symm j)).chart.source) :=
  SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E) isClosed_univ _
    (fun _ => (C.patch _).chart.open_source)
    (fun x _ => mem_iUnion.mpr (C.all_cover x))

def allWeights : SmoothPartitionOfUnity (Fin (Fintype.card ι)) 𝓘(ℝ,E) S univ :=
  C.exists_all_weights.choose

theorem allWeights_subordinate (j : Fin (Fintype.card ι)) :
    tsupport (C.allWeights j) ⊆ (C.patch ((Fintype.equivFin ι).symm j)).chart.source :=
  C.exists_all_weights.choose_spec j

variable {d : ℕ} (b : Module.Basis (Fin d) ℝ E)

/-- Build a volume atlas using all members of a finite cover. Both the
prescribed basis and the order given by the equivalence are retained. -/
def inBasisAll : VolumeAtlas μ ν where
  count := Fintype.card ι
  dim := d
  basis := b
  patch j := C.patch ((Fintype.equivFin ι).symm j)
  chart_diff _ _ hx := (C.forward _ _ hx).mdifferentiableAt (by simp)
  inverse_diff _ _ hy := (C.inverse _ _ hy).mdifferentiableAt (by simp)
  weight j := C.allWeights j
  nonneg := C.allWeights.nonneg
  partition x := C.allWeights.sum_finsupport' x (mem_univ _) (Finset.subset_univ _)
  subordinate := C.allWeights_subordinate
  cutoff j := ChartCutoff.extend (C.patch ((Fintype.equivFin ι).symm j)).chart (C.allWeights j)
  regular j := (ChartCutoff.smooth _ _ (C.inverse _) (HasCompactSupport.of_compactSpace _)
    (C.allWeights_subordinate j) (C.allWeights j).contMDiff).of_le (by simp)
  compact j := ChartCutoff.compact _ _ (HasCompactSupport.of_compactSpace _)
    (C.allWeights_subordinate j)
  inside j := ChartCutoff.inside _ _ (HasCompactSupport.of_compactSpace _)
    (C.allWeights_subordinate j)
  represents _ _ hx := (ChartCutoff.read _ _ hx).symm

theorem inBasisAll_patch (j : Fin (Fintype.card ι)) :
    (C.inBasisAll b).patch j = C.patch ((Fintype.equivFin ι).symm j) := rfl

theorem inBasisAll_at (i : ι) :
    (C.inBasisAll b).patch (Fintype.equivFin ι i) = C.patch i := by
  rw [C.inBasisAll_patch b, Equiv.symm_apply_apply]

theorem inBasisAll_basis : (C.inBasisAll b).basis = b := rfl

theorem inBasisAll_forward (j : Fin (Fintype.card ι)) :
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ ((C.inBasisAll b).patch j).chart
      ((C.inBasisAll b).patch j).chart.source :=
  fun _ hx => (C.forward _ _ hx).contMDiffWithinAt

theorem inBasisAll_inverse (j : Fin (Fintype.card ι)) :
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ ((C.inBasisAll b).patch j).chart.symm
      ((C.inBasisAll b).patch j).chart.target :=
  fun _ hy => (C.inverse _ _ hy).contMDiffWithinAt

theorem inBasisAll_weight (j : Fin (Fintype.card ι)) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ ((C.inBasisAll b).weight j) :=
  (C.allWeights j).contMDiff

end NonlinearBKNMorphism.Bochner.VolumeCover

namespace NonlinearBKNMorphism.Bochner.ProductCoordinates

open MeasureTheory Set
open scoped Manifold ContDiff

variable {B V S Y X : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace B S]
    [TopologicalSpace Y] [MeasurableSpace Y] [ChartedSpace V Y]
    [TopologicalSpace X] [ChartedSpace (B × V) X]
    {σ : Measure S} {τ : Measure B} {δ : Measure Y} {dV : Measure V}
    {A : VolumeAtlas σ τ} {C : VolumeAtlas δ dV} {π : X → S}
    (Q : ProductCoordinates A C π)

/-- Base coordinates followed by fiber coordinates, with no change
of scale in either set of directions. -/
def productBasis (A : VolumeAtlas σ τ) (C : VolumeAtlas δ dV) :
    Module.Basis (Fin (A.dim + C.dim)) ℝ (B × V) :=
  (A.basis.prod C.basis).reindex finSumFinEquiv

theorem productBasis_left (j : Fin A.dim) :
    productBasis A C (finSumFinEquiv (.inl j)) = (A.basis j,0) := by
  rw [productBasis, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_apply]
  rfl

theorem productBasis_right (r : Fin C.dim) :
    productBasis A C (finSumFinEquiv (.inr r)) = (0,C.basis r) := by
  rw [productBasis, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_apply]
  rfl

variable [MeasurableSpace X] [OpensMeasurableSpace X] [BorelSpace (B × V)]
    {μ : Measure X} {ν : Measure (B × V)} [IsLocallyFiniteMeasure ν]
    (J : ∀ i a, DensityChart.InverseDensity μ ν (Q.c i a))

/-- The chart measure identities are the only volume inputs. -/
def volumeCover : VolumeCover μ ν (Fin A.count × Fin C.count) where
  patch t := (J t.1 t.2).toDensityChart
  forward t _ hx := (Q.forward t.1 t.2).contMDiffAt ((Q.c t.1 t.2).open_source.mem_nhds hx)
  inverse t _ hy := (Q.inverse t.1 t.2).contMDiffAt ((Q.c t.1 t.2).open_target.mem_nhds hy)
  covers x := by
    obtain ⟨i,a,hx⟩ := Q.covers x
    exact ⟨(i,a),hx⟩

variable [CompactSpace X] [T2Space X] [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]
    [IsManifold 𝓘(ℝ,B × V) ∞ X]

/-- A partition of unity on the full product cover of the total space. -/
def totalAtlas : VolumeAtlas μ ν :=
  (Q.volumeCover J).inBasisAll (productBasis A C)

def patchEquiv : (Fin A.count × Fin C.count) ≃ Fin (Q.totalAtlas J).count :=
  Fintype.equivFin _

theorem total_patch (i : Fin A.count) (a : Fin C.count) :
    (Q.totalAtlas J).patch (Q.patchEquiv J (i,a)) = (J i a).toDensityChart :=
  (Q.volumeCover J).inBasisAll_at (productBasis A C) (i,a)

theorem total_chart (i : Fin A.count) (a : Fin C.count) :
    ((Q.totalAtlas J).patch (Q.patchEquiv J (i,a))).chart = Q.c i a := by
  rw [Q.total_patch J]
  rfl

theorem total_jac (i : Fin A.count) (a : Fin C.count) (x : X) (hx : x ∈ (Q.c i a).source) :
    ((Q.totalAtlas J).patch (Q.patchEquiv J (i,a))).jac x = (J i a).J x := by
  rw [Q.total_patch J]
  exact indicator_of_mem hx _

theorem total_basis : (Q.totalAtlas J).basis = productBasis A C := rfl

/-- The paired chart index, the projections and the two basis inclusions
are constructed, with the original parametrizations on every fiber. -/
def productCharts : ProductCharts (Q.totalAtlas J) A C π :=
  Q.toProductCharts (Q.totalAtlas J) (fun i a => Q.patchEquiv J (i,a))
    (Q.total_chart J) finSumFinEquiv productBasis_left productBasis_right

theorem product_patch (i : Fin A.count) (a : Fin C.count) :
    (Q.productCharts J).patch i a = Q.patchEquiv J (i,a) := rfl

theorem product_chart (i : Fin A.count) (a : Fin C.count) :
    ((Q.totalAtlas J).patch ((Q.productCharts J).patch i a)).chart = Q.c i a :=
  Q.total_chart J i a

theorem product_jac (i : Fin A.count) (a : Fin C.count) (x : X) (hx : x ∈ (Q.c i a).source) :
    ((Q.totalAtlas J).patch ((Q.productCharts J).patch i a)).jac x = (J i a).J x :=
  Q.total_jac J i a x hx

theorem product_fiber (i : Fin A.count) (b : B) (hb : b ∈ (A.patch i).chart.target) :
    (Q.productCharts J).fiber i b hb = Q.fiber i b hb := rfl

end NonlinearBKNMorphism.Bochner.ProductCoordinates
