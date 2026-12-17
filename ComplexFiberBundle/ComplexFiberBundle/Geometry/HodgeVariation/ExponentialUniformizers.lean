import ComplexFiberBundle.Geometry.HodgeVariation.ProjectedSliceTensor
import ComplexFiberBundle.Geometry.HodgeVariation.SingleMarkedLabels
import ComplexFiberBundle.Geometry.HodgeVariation.OriginalCenteredComparison
import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalModelRegularity

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
open DeRhamCharts Marked Marked.Block JointReal Unramified
open SurfaceMarking SurfaceMarking.RadialMark SurfaceMarking.MarkedAtlas
open DiskParametrix DiskParametrix.ProductComparison DiskParametrix.DiskMotion.Cover.Embeddings
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
open DeRhamCharts.DifferentialModuli.Comparison

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w l s v₁ v₂ v₃ v₄

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
    [T2Space S] [CompactSpace S]
    {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {g : ℕ} {H : Charts G Z η} {e : η}

local instance : ChartedSpace SurfaceMarking.Plane S := smoothCharts S

variable {o : SurfaceOrientation S} (A : UnifiedDiskPatch.{s,s} o g)
    (a : ComplexAtlas S) (hG : ComplexSemisimple H e)
    (P : Model.{u,v,w} (surfaceAtlas a) H)

local notation "A₀" => (A.R.familyCharts A.m)
local notation "F₀" => (ℂ × Z)
local notation "D₀" => (Fin 2 → ℝ)
local notation "C₀" => (fun _ : A.R.base => P.A)

abbrev slicePoints (e : η) :=
  Marked.Space F₀ (X := fun _ => S) (V := fun _ => P.Total) C₀ A₀ H e

variable (O : FiniteSlices.{l} (slicePoints A a P e)) (N : ComplexBase A.R.base)

/-- Exponential uniformizers for the marked configuration quotient, before
transport to the holomorphic family of marked curves. The labels are
specified only on single fibers. -/
structure ExponentialAtlas : Prop where
  projection : ∀ i, N.plots (O.dom i) (fun t => (O.label i t.val).1)
  uniformizer : ∀ i, let V : Opens (Coord (O.d i)) := ⟨O.U i,O.op i⟩
    ∃ (u : Coord (O.d i) → FixedTensor P.Idx P.E Z)
      (j : S → Coord (O.d i) × D₀ → D₀ →L[ℝ] D₀),
      TensorMap P.A (O.U i) u ∧ ProjectedTensor a P.A V u j ∧
      SingleLabels (B := C₀) (H := H) (e := e) (F := F₀) P.A A u (O.label i) (planeFamily j) V

include hG in
theorem center_families [Nonempty S] (hg : HasGenus S g) (h2 : 2 ≤ g)
    (hc : RelativeCoordinates N A₀)
    (h : ExponentialAtlas A a P O N) :
    O.CenterFamilies (families F₀ (X := fun _ => S) (V := fun _ => P.Total) C₀ A₀ H e N) := by
  let _ : FiniteDimensional ℝ P.E := P.pr.modelFinite
  let _ : Nonempty P.Total := by
    obtain ⟨s⟩ := (inferInstance : Nonempty S)
    obtain ⟨R⟩ := P.pr.patches s
    exact ⟨R.σ s⟩
  intro i
  obtain ⟨u,j,hs,hj,hl⟩ := h.uniformizer i
  obtain ⟨J,he⟩ := projected_block a P.pr hs hj
  rw [← he] at hl
  exact local_family_of_single (B := C₀) (A := A) (F := F₀) (w := O.label i) a P.pr hg h2 hG hc hs (O.zero i) J hl (h.projection i)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
end
