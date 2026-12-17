import ComplexFiberBundle.Geometry.HodgeVariation.SliceTeichmuller
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedSliceLabel
import ComplexFiberBundle.Geometry.HodgeVariation.UniformMovingCoordinates

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff Classical
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
open SurfaceMarking SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas SurfaceMarking.MarkedClassification
open DiskParametrix DiskParametrix.ProductComparison
open OrbitDefect DeRhamCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u

variable {n : ℕ} {B : Opens (Coord n)} {S : Type u} [TopologicalSpace S]

open SurfaceMarking.MarkedPatch
variable [ChartedSpace SurfaceMarking.Plane S] {o : SurfaceOrientation S} {g : ℕ}


open SurfaceMarking.MarkedPoints
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
open OrbitDefect.Marked

namespace ChartLabel

variable (A : UnifiedDiskPatch.{u,u} o g) {b c : A.R.base} {a k : DirectDiffeo o}

abbrev reframe (b : A.R.base) (a : DirectDiffeo o) :=
  (motionHomeo a).trans (A.R.marking A.m b)

abbrev lifted (b c : A.R.base) (a k : DirectDiffeo o) :=
  (reframe A b a).symm.trans (reframe A c k)

abbrev d (b : A.R.base) (a : DirectDiffeo o) :=
  markedCurveCharts (motionHomeo a) (A.R.familyCharts A.m b)

theorem hol (h : InCurveCharts.Analytic (d A b a) (A.R.familyCharts A.m c) (motionHomeo k)) :
    HolomorphicMap (lifted A b c a k) := by
  intro x
  let y := lifted A b c a k x
  let i := A.P.cover.pick x.val.2
  let j := A.P.cover.pick y.val.2
  let z := (reframe A b a).symm x
  have hi : z ∈ (d A b a i).source := by
    refine ⟨mem_univ _,mem_univ _,?_⟩
    change reframe A b a z ∈ (A.R.fiberChart i b).source
    rw [show reframe A b a z = x from (reframe A b a).apply_symm_apply x]
    exact A.P.cover.pick_mem x.val.2
  have hj : motionHomeo k z ∈ (A.R.familyCharts A.m c j).source :=
    ⟨mem_univ _,A.P.cover.pick_mem y.val.2⟩
  have hd := h i j z hi hj
  have he : d A b a i z = chartAt ℂ x x :=
    congrArg (A.R.fiberChart i b) ((reframe A b a).apply_symm_apply x)
  rw [he] at hd
  exact hd

theorem inv (h : InCurveCharts.Analytic (A.R.familyCharts A.m c) (d A b a) (motionHomeo k).symm) :
    HolomorphicMap (lifted A b c a k).symm := by
  intro x
  let y := (lifted A b c a k).symm x
  let i := A.P.cover.pick x.val.2
  let j := A.P.cover.pick y.val.2
  let z := (A.R.marking A.m c).symm x
  have hi : z ∈ (A.R.familyCharts A.m c i).source := by
    refine ⟨mem_univ _,?_⟩
    change A.R.marking A.m c z ∈ (A.R.fiberChart i c).source
    rw [show A.R.marking A.m c z = x from (A.R.marking A.m c).apply_symm_apply x]
    exact A.P.cover.pick_mem x.val.2
  have hj : (motionHomeo k).symm z ∈ (d A b a j).source :=
    ⟨mem_univ _,mem_univ _,A.P.cover.pick_mem y.val.2⟩
  have hd := h i j z hi hj
  have he : A.R.familyCharts A.m c i z = chartAt ℂ x x :=
    congrArg (A.R.fiberChart i c) ((A.R.marking A.m c).apply_symm_apply x)
  rw [he] at hd
  exact hd

theorem parameter [CompactSpace S] [T2Space S] (hg : HasGenus S g) (h2 : 2 ≤ g)
    (ha : isotopyClass o a = isotopyClass o (MarkedMaps.unitMark o))
    (hk : isotopyClass o k = isotopyClass o (MarkedMaps.unitMark o))
    (hf : InCurveCharts.Analytic (d A b a) (A.R.familyCharts A.m c) (motionHomeo k))
    (hi : InCurveCharts.Analytic (A.R.familyCharts A.m c) (d A b a) (motionHomeo k).symm) :
    b = c := by
  have h₁ : MarkedMaps.Respects o (Homeomorph.refl S) (A.R.marking A.m b) (reframe A b a) :=
    ⟨a,ha,fun _ => rfl⟩
  have h₂ : MarkedMaps.Respects o (Homeomorph.refl S) (A.R.marking A.m c) (reframe A c k) :=
    ⟨k,hk,fun _ => rfl⟩
  apply parameter_injective A.toPatch hg h2 (MarkedMaps.unitMark o)
  apply Subtype.ext
  exact class_eq.mpr ⟨⟨lifted A b c a k,hol A hf,inv A hi,h₁.symm.trans h₂⟩⟩

end ChartLabel

end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end
