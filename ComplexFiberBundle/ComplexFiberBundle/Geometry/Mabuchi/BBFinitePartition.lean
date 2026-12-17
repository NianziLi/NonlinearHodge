import ComplexFiberBundle.Geometry.Mabuchi.RoofPartition

noncomputable section
open Set
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NonlinearHodge.PaperGeometry.Submersion
namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- For an arbitrary open cover, choose finitely many subordinate
nonnegative smooth potentials summing to one. -/
theorem finite_partition {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
    {ι : Type*} (O : ι → Set Y) (hop : ∀ i, IsOpen (O i)) (hcover : ∀ y, ∃ i, y ∈ O i) :
    ∃ (s : Finset Y) (a : s → ι) (η : s → Y → ℝ),
      (∀ i, SmoothPotential (n := n) (η i)) ∧ (∀ i y, 0 ≤ η i y) ∧
      (∀ i, tsupport (η i) ⊆ O (a i)) ∧ ∀ y, ∑ i, η i y = 1 := by
  classical
  choose b hb using hcover
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun y => O (b y))
    (fun y => hop (b y)) (fun y _ => mem_iUnion.mpr ⟨y,hb y⟩)
  let a : s → ι := fun i => b i.val
  have hc : univ ⊆ ⋃ i : s, O (a i) := by
    intro y hy
    obtain ⟨x,hx⟩ := mem_iUnion.mp (hs hy)
    obtain ⟨hxs,hxy⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨x,hxs⟩,hxy⟩
  have : IsManifold 𝓘(ℝ,Coord n) ∞ Y := underlyingRealManifold
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ,Coord n)) isClosed_univ (fun i : s => O (a i)) (fun i => hop _) hc
  refine ⟨s,a,fun i => ρ i,fun i => WeakGeodesic.RoofPartition.potential (ρ i).property,
    ρ.nonneg,hρ,fun y => ?_⟩
  simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ y)


end ComplexFiberBundle.Geometry.Mabuchi.BB
end
