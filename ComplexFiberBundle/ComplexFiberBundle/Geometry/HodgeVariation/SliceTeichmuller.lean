import ComplexFiberBundle.Geometry.HodgeVariation.TrialTotalMotion
import ComplexFiberBundle.Geometry.HodgeVariation.TrialChartTransition
import ComplexFiberBundle.Geometry.HodgeVariation.BlockOrientation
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


namespace RelativeCharts

variable (H : RelativeCharts B S) (A : UnifiedDiskPatch.{u,u} o g)
variable {t : B} {b : A.R.base}


open SurfaceMarking.RadialMark
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate

theorem joint_pulled {U : Set (Coord n)} (ho : IsOpen U) {φ : Coord n → A.R.base}
    (hp : ∀ z ∈ U, ContMDiffAt 𝓘(ℂ,Coord n) 𝓘(ℂ,ProductComparison.Parameter g) 1 φ z)
    (a : Coord n → DirectDiffeo o) :
    JointChange U (pulledCharts (A.R.familyCharts A.m) φ a) := by
  apply compatible_pulled a ho (A.R.relative A.m)
  intro x hx
  refine ⟨(hp x hx).continuousAt,?_⟩
  intro i hi
  have ht : ContMDiffAt 𝓘(ℂ,Coord n) 𝓘(ℂ,ProductComparison.Parameter g) 1 (Subtype.val ∘ φ) x :=
    (contMDiff_subtype_val _).comp x (hp x hx)
  exact ht.contDiffAt.differentiableAt (by simp)

variable [CompactSpace S] [T2Space S] [PreconnectedSpace B]

/-- Reparametrize the family over an open neighborhood of the distinguished
point into the specified Teichmüller chart. Its parameter and marking equal
the prescribed ones at the center. -/
theorem to_teichmuller (hg : HasGenus S g) (h2 : 2 ≤ g)
    (hs : H.Smooth)
    (hc : ∀ s : S, letI := H.totalCharts
       ContMDiff 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n × ℂ) 1 (fun z : B => (z,s)))
    (hf : letI := H.fiberCharts t
          HolomorphicMap (matchMark A t b))
    (hi : letI := H.fiberCharts t
          HolomorphicMap (matchMark A t b).symm) :
    ∃ (φ : Coord n → A.R.base) (a : Coord n → DirectDiffeo o) (U : Set (Coord n)),
      φ t.val = b ∧ a t.val = MarkedMaps.unitMark o ∧ IsOpen U ∧ t.val ∈ U ∧
      U ⊆ (B : Set (Coord n)) ∧
      (∀ z ∈ U, ContMDiffAt 𝓘(ℂ,Coord n) 𝓘(ℂ,ProductComparison.Parameter g) 1 φ z) ∧
      MarkedMotion o U a ∧ SpatialHol U (pulledCharts (A.R.familyCharts A.m) φ a) ∧
      JointChange U (pulledCharts (A.R.familyCharts A.m) φ a) := by
  let _ := H.totalCharts
  let _ := H.fiberCharts
  have he (s : S) : matchMark A t b (mark B S t s) = A.toPatch.m b s := rfl
  have hdir : DirectMark o (A.R.marking A.m b) := A.toPatch.direct b
  let hm := H.regular_of_iso t hs hdir (matchMark A t b) hf hi he
  obtain ⟨R⟩ := A.trial_at hg h2 H.projection_holomorphic.continuous hm
    (H.regular_trial t) (matchMark A t b) hf hi
  obtain ⟨hφ,ha,U,ho,ht,hU,hu,hp,hm'⟩ := param_motion (Q := A.toPatch) R.E he
  refine ⟨R.E.base ∘ chooseParam t,R.E.motion ∘ chooseMotion R.E.U t R.E.mem,U,
    hφ,ha,ho,ht,hU,hp,hm',H.motion_coordinates A hs hc R U hU hu,?_⟩
  exact joint_pulled A ho hp _

end RelativeCharts

end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end
