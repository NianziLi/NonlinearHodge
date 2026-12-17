import ComplexFiberBundle.Geometry.HodgeVariation.UniformMarkedClassification
import ComplexFiberBundle.Geometry.HodgeVariation.LocalRadialPatch

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold ContinuousMap
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open MarkedAtlas
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure
open DeRhamCharts DiskParametrix.ProductComparison
open MarkedClassification MarkedPoints MarkedSeparation MarkedGluing
open DiskParametrix
open ChartedSpace IsManifold
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
universe u v

variable {Q : Type v} [TopologicalSpace Q] [ChartedSpace Plane Q]
    {o : SurfaceOrientation Q} {g : ℕ}

/-- An arbitrary marked representative of a point of Teichmüller space.
Its atlas need not lie in any preselected disk. -/
def RealizesClass {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (m : Q ≃ₜ X) (p : ↥(smoothClasses.{u,v} o)) : Prop :=
  ∃ A : Curve.{u,v} Q, MarkedPoints.classOf o A = p.val ∧
    ∃ a : X ≃ₜ A.X, HolomorphicMap a ∧ HolomorphicMap a.symm ∧
      MarkedMaps.Respects o m A.mark a

theorem unique_class {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (m : Q ≃ₜ X) {p q : ↥(smoothClasses.{u,v} o)}
    (hp : RealizesClass m p) (hq : RealizesClass m q) : p = q := by
  obtain ⟨A,he,a,h₁,h₂,ha⟩ := hp
  obtain ⟨B,hf,b,h₃,h₄,hb⟩ := hq
  apply Subtype.ext
  rw [← he,← hf]
  exact class_eq.mpr ⟨⟨a.symm.trans b,MarkedMaps.hol_trans h₂ h₃,MarkedMaps.hol_trans h₄ h₁,
    ha.symm.trans hb⟩⟩

abbrev diskClass (A : UnifiedDiskPatch.{u,v} o g) :
    A.R.base → ↥(smoothClasses.{u,v} o) :=
  parameter A.toPatch (MarkedMaps.unitMark o)

theorem realizes_disk (A : UnifiedDiskPatch.{u,v} o g)
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {m : Q ≃ₜ X} {x : A.R.base} (k : X ≃ₜ Fiber A.R.projection x)
    (hk : HolomorphicMap k) (hi : HolomorphicMap k.symm)
    (h : MarkedMaps.Respects o m (A.R.marking A.m x) k) :
    RealizesClass m (diskClass A x) :=
  ⟨curve A.toPatch.analytic A.toPatch.m x,rfl,k,hk,hi,h⟩

theorem hol_manifold_base {U B : Type*} [TopologicalSpace U] [TopologicalSpace B]
    {m n : ℕ} [ChartedSpace (Coord m) U] [ChartedSpace (Coord n) B]
    [IsManifold 𝓘(ℂ,Coord m) 1 U] [IsManifold 𝓘(ℂ,Coord n) 1 B] {φ : U → B}
    (hφ : ContMDiff 𝓘(ℂ,Coord m) 𝓘(ℂ,Coord n) 1 φ) :
    ComplexBase.Hol (manifoldBase U m) (manifoldBase B n) φ := by
  refine ⟨hφ.continuous,?_⟩
  intro i j z hx hy
  change Coord m at z
  have hs : ContMDiffAt 𝓘(ℂ,Coord m) 𝓘(ℂ,Coord m) 1 (chartAt (Coord m) i).symm z :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (chart_mem_atlas _ i)) hx
  have ht : ContMDiffAt 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) 1 (chartAt (Coord n) j)
      (φ ((chartAt (Coord m) i).symm z)) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (chart_mem_atlas _ j)) hy
  exact (contMDiffAt_iff_contDiffAt.mp
    (ht.comp (f := φ ∘ (chartAt (Coord m) i).symm) z ((hφ _).comp z hs))).differentiableAt
    (by simp)

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
end
