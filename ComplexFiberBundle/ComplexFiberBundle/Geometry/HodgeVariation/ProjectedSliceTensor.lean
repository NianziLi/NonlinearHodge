import ComplexFiberBundle.Geometry.HodgeVariation.ExponentialMarkedFamily

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe v

variable {n : ℕ} {G E P ι η Z F : Type*} [Group G] [TopologicalSpace G]
    {S : Type v} [TopologicalSpace P] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {L : Atlas P E S G ι} {u : Coord n → FixedTensor ι E Z}
    {H : Charts G Z η} {e : η}

open FamilyParam
open SurfaceMarking SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas
open SurfaceMarking.MarkedClassification SurfaceMarking.MarkedPatch SurfaceMarking.RadialMark
open DiskParametrix DiskParametrix.ProductComparison DiskParametrix.DiskMotion.Cover.Embeddings
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open DeRhamCharts.DifferentialModuli.Comparison
open SliceNN
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate

variable [IsTopologicalGroup G] [FiniteDimensional ℝ E] [Nonempty P]
    [ChartedSpace ℂ S] [T2Space S] [CompactSpace S]
    {Q R ν : Type*} [TopologicalSpace Q]
    [NormedAddCommGroup R] [NormedSpace ℝ R] {g : ℕ}

local instance projectedTensorPlane : ChartedSpace SurfaceMarking.Plane S := smoothCharts S

variable {o : SurfaceOrientation S} {A : UnifiedDiskPatch.{v,v} o g}
    {B : A.R.base → Atlas Q R S G ν} {N : ComplexBase A.R.base}
    {V : Opens (Coord n)}
    {w : Coord n → Space F B (A.R.familyCharts A.m) H e}

local notation "D₀" => (Fin 2 → ℝ)

/-- The vertical tensor on the surface and the fixed principal projection,
written before any change of marking. -/
structure ProjectedTensor (a : ComplexAtlas S) (L : Atlas P E S G ι)
    (V : Opens (Coord n)) (u : Coord n → FixedTensor ι E Z)
    (j : S → Coord n × D₀ → D₀ →L[ℝ] D₀) : Prop where
  square : ∀ t ∈ (V : Set (Coord n)), ∀ x, ∀ z ∈ ((surfaceAtlas a).c x).target,
      ∀ v, j x (t,z) (j x (t,z) v) = -v
  change : ∀ t ∈ (V : Set (Coord n)), ∀ x y s,
      s ∈ ((surfaceAtlas a).c x).source → s ∈ ((surfaceAtlas a).c y).source → ∀ v,
      let L := fderiv ℝ ((surfaceAtlas a).c y ∘ ((surfaceAtlas a).c x).symm)
        ((surfaceAtlas a).c x s)
      L (j x (t,(surfaceAtlas a).c x s) v) =
        j y (t,(surfaceAtlas a).c y s) (L v)
  project : ∀ t ∈ (V : Set (Coord n)), ∀ i k x, x ∈ (L.c i).target →
      L.π ((L.c i).symm x) ∈ ((surfaceAtlas a).c k).source → ∀ v,
      fderiv ℝ (principalProjection L (surfaceAtlas a) i k) x ((u t).J i x v) =
        j k (t,principalProjection L (surfaceAtlas a) i k x)
          (fderiv ℝ (principalProjection L (surfaceAtlas a) i k) x v)

omit [IsTopologicalGroup G] [Nonempty P] [T2Space S] [CompactSpace S] in
theorem projected_block (a : ComplexAtlas S) (pr : Principal L (surfaceAtlas a) H)
    (s : TensorMap L (V : Set (Coord n)) u)
    {j : S → Coord n × D₀ → D₀ →L[ℝ] D₀}
    (h : ProjectedTensor a L V u j) :
    ∃ J : BlockStructure V S, J.J = planeFamily j := by
  obtain ⟨hd,hb⟩ := principal_planeFamily (J := fun i p => (u p.1).J i p.2)
    (j := j) a pr V.isOpen (fun i p hp => (s.smooth i p.1 hp.1 p.2 hp.2).1.contDiffWithinAt)
    (fun i p hp => ((s.exp i p.2 hp.2).cr s.op hp.1).1) h.project
  exact block_of_planeFamily a j hd hb h.square h.change

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block
end
