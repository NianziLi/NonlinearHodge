import ComplexFiberBundle.Geometry.HodgeVariation.MarkedJointAtlas
import ComplexFiberBundle.Geometry.HodgeVariation.ModelCenterSections
import ComplexFiberBundle.Geometry.HodgeVariation.FrameClasses


noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.Representatives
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

local notation "N₀" => (manifoldBase A.R.base (3*g-3))

variable {B κ : Type*} [TopologicalSpace B]
    (c : B → κ → OpenPartialHomeomorph S ℂ)
    (O : FiniteSlices.{l} (ambient hG c P)) (N : ComplexBase B)
    (i : B → A.R.base)
    (hc : Rechart.Change (X := fun _ => S) N c (fun b => A.R.familyCharts A.m (i b)))

/-- Express a label using the disk atlas, with the same smooth principal
bundle and the same isomorphism class on the marked surface. -/
def diskLabel (z : ambient hG c P) : AllModels.slicePoints A a P e :=
  ⟨i z.1,hc.fiber F₀ (b := z.1) P.A H e z.2⟩

/-- Exponential uniformizers for the marked configuration quotient, before
transport to the holomorphic family of marked curves. The labels are
specified only on single fibers. -/
structure DiskUniformizers : Prop where
  projection : ∀ i, N.plots (O.dom i) (fun t => (O.label i t.val).1)
  uniformizer : ∀ r, let V : Opens (Coord (O.d r)) := ⟨O.U r,O.op r⟩
    ∃ (u : Coord (O.d r) → FixedTensor P.Idx P.E Z)
      (j : S → Coord (O.d r) × D₀ → D₀ →L[ℝ] D₀),
      TensorMap P.A (O.U r) u ∧ ProjectedTensor a P.A V u j ∧
      SingleLabels (B := C₀) (H := H) (e := e) (F := F₀) P.A A u
        (diskLabel A a hG P c N i hc ∘ O.label r) (planeFamily j) V

theorem disk_center_families [Nonempty S] (hg : HasGenus S g) (h2 : 2 ≤ g)
    (hi : ∀ T p, N.plots T p ↔ (N₀).plots T (i ∘ p))
    (h : DiskUniformizers A a hG P c O N i hc) :
    O.CenterFamilies (markedFamilies hG c P N) := by
  let _ : FiniteDimensional ℝ P.E := P.pr.modelFinite
  let _ : Nonempty P.Total := by
    obtain ⟨s⟩ := (inferInstance : Nonempty S)
    obtain ⟨R⟩ := P.pr.patches s
    exact ⟨R.σ s⟩
  intro r
  obtain ⟨u,j,hs,hj,hl⟩ := h.uniformizer r
  obtain ⟨J,he⟩ := projected_block a P.pr hs hj
  rw [← he] at hl
  obtain ⟨U,ho,hz,hU,hp,hw⟩ :=
    local_family_of_single (B := C₀) (A := A) (F := F₀)
      (w := diskLabel A a hG P c N i hc ∘ O.label r) a P.pr hg h2 hG
      (A.R.relative A.m) hs (O.zero r) J hl ((hi _ _).mp (h.projection r))
  have hbase := (hi (FamilyParam.openParam U ho) (fun t => (O.label r t.val).1)).mpr hp
  exact ⟨U,ho,hz,hU,hbase,(hc.represents_iff F₀ hbase
    (fun _ => P.A) H e (fun t => (O.label r t.val).2.val)).mpr hw⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.Representatives
end
