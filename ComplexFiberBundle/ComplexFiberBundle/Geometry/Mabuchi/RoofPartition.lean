import ComplexFiberBundle.Geometry.Mabuchi.NormalizedMabuchiPullback
import ComplexFiberBundle.Geometry.ComplexBundles.UnderlyingRealManifold
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open Filter Set Topology MeasureTheory
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

open NonlinearHodge.PaperGeometry.Submersion

namespace RoofPartition

omit [CompactSpace Y] [T2Space Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
theorem open_image (c : Patch n Y) (D : Set (Coord n)) (ho : IsOpen D) (hd : D ⊆ c.dom) :
    IsOpen (c.param '' D) := by
  obtain ⟨r,hr⟩ := c.inverse
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  have hu : r (c.param z) ∈ D := (hr _ (hd hz)).1.symm ▸ hz
  have hv : c.param z ∈ c.param '' c.dom := ⟨z,hd hz,rfl⟩
  filter_upwards [c.openImage.mem_nhds hv,(hr _ (hd hz)).2.continuousAt
    (ho.mem_nhds hu)] with y hy hy'
  obtain ⟨x,hx,rfl⟩ := hy
  change r (c.param x) ∈ D at hy'
  exact ⟨x,by rwa [(hr x hx).1] at hy',rfl⟩

omit [CompactSpace Y] [T2Space Y] [BorelSpace Y] in
theorem potential {χ : Y → ℝ}
    (h : ContMDiff 𝓘(ℝ,Coord n) 𝓘(ℝ,ℝ) ∞ χ) :
    SmoothPotential (n := n) χ := by
  refine ⟨h.continuous,fun c z hz => ?_⟩
  have hp := smoothAt_of_holomorphicCoordinate c.openDom c.hol z hz
  exact (contMDiffAt_iff_contDiffAt.mp ((h _).comp z hp)).contDiffWithinAt

omit [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [T2Space Y] [ChartedSpace (Coord n) Y] in
theorem sum_mass {ι : Type*} [Fintype ι] (χ : ι → Y → ℝ)
    (hc : ∀ i, Continuous (χ i)) (hs : ∀ y, ∑ i, χ i y = 1)
    (ρ : Measure Y) [IsFiniteMeasure ρ] :
    ∑ i, ∫ x, χ i x ∂ρ = ρ.real univ := by
  rw [← integral_finsetSum _ (fun i _ => (hc i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  simp_rw [hs]
  simp

end RoofPartition

theorem roof_open_partition (μ : ℕ → Measure Y) (ν σ : Measure Y)
    [∀ m, IsFiniteMeasure (μ m)] [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (F G : Set Y) (V : ℝ) (hm : ∀ m, (μ m).real univ = V)
    (U : Y → Set Y) (ho : ∀ y, IsOpen (U y)) (hy : ∀ y, y ∈ U y)
    (h : ∀ y (χ : Y → ℝ), SmoothPotential (n := n) χ → (∀ x, 0 ≤ χ x) →
      tsupport χ ⊆ U y → ∀ δ : ℝ, 0 < δ → ∀ᶠ m in atTop,
        (∫ x, χ x ∂μ m) ≤ (∫ x, χ x ∂ν.restrict F) + (∫ x, χ x ∂σ.restrict G) + δ) :
    V ≤ ν.real F + σ.real G := by
  classical
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,hy x⟩)
  let R : J → Set Y := fun i => U i.val
  have hR : univ ⊆ ⋃ i : J, R i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hJ hx)
    obtain ⟨hij,hi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,hij⟩,hi⟩
  have : IsManifold 𝓘(ℝ,Coord n) ∞ Y := underlyingRealManifold
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ,Coord n)) isClosed_univ R (fun i => ho _) hR
  let χ : J → Y → ℝ := fun i => ρ i
  have hc (i : J) : Continuous (χ i) := (ρ i).property.continuous
  have hs (x : Y) : ∑ i, χ i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
  by_contra! hV
  let δ := (V - (ν.real F + σ.real G)) / (Fintype.card J + 1 : ℝ)
  have hd : 0 < δ := div_pos (sub_pos.mpr hV) (by positivity)
  have he : ∀ᶠ m in atTop, ∀ i : J,
      (∫ x, χ i x ∂μ m) ≤ (∫ x, χ i x ∂ν.restrict F) + (∫ x, χ i x ∂σ.restrict G) + δ :=
    Filter.eventually_all.mpr fun i => h i.val (χ i)
      (RoofPartition.potential (ρ i).property) (ρ.nonneg i) (hρ i) δ hd
  obtain ⟨m,hm'⟩ := he.exists
  have hi := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hm' i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,RoofPartition.sum_mass χ hc hs,
    RoofPartition.sum_mass χ hc hs,RoofPartition.sum_mass χ hc hs,hm m,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hi
  have hf : (ν.restrict F).real univ = ν.real F := by simp [Measure.real]
  have hg : (σ.restrict G).real univ = σ.real G := by simp [Measure.real]
  rw [hf,hg] at hi
  have heq : δ * (Fintype.card J + 1 : ℝ) = V - (ν.real F + σ.real G) :=
    div_mul_cancel₀ _ (ne_of_gt (by positivity))
  nlinarith

theorem roof_partition (μ : ℕ → Measure Y) (ν σ : Measure Y)
    [∀ m, IsFiniteMeasure (μ m)] [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (F G : Set Y) (V : ℝ) (hm : ∀ m, (μ m).real univ = V)
    (c : Y → Patch n Y) (D : Y → Set (Coord n)) (ho : ∀ y, IsOpen (D y))
    (hd : ∀ y, D y ⊆ (c y).dom) (hy : ∀ y, y ∈ (c y).param '' D y)
    (h : ∀ y (χ : Y → ℝ), SmoothPotential (n := n) χ → (∀ x, 0 ≤ χ x) →
      tsupport χ ⊆ (c y).param '' D y → ∀ δ : ℝ, 0 < δ → ∀ᶠ m in atTop,
        (∫ x, χ x ∂μ m) ≤ (∫ x, χ x ∂ν.restrict F) + (∫ x, χ x ∂σ.restrict G) + δ) :
    V ≤ ν.real F + σ.real G := by
  exact roof_open_partition μ ν σ F G V hm (fun y => (c y).param '' D y)
    (fun y => RoofPartition.open_image _ _ (ho y) (hd y)) hy h

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
