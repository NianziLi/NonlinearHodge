import ComplexFiberBundle.Geometry.HodgeVariation.ExtendRegularTrial
import ComplexFiberBundle.Geometry.HodgeVariation.UnifiedDiskPatch
import ComplexFiberBundle.Geometry.HodgeVariation.MovingRegularTrial
import ComplexFiberBundle.Geometry.HodgeVariation.MovingRegularMark
import ComplexFiberBundle.Geometry.HodgeVariation.RegularClassification

noncomputable section
open Filter Topology Set TopologicalSpace
open scoped Manifold ContDiff Classical
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates SurfaceMarking
open SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas SurfaceMarking.MarkedClassification
open SurfaceMarking.MarkedSeparation
open DiskMotion DiskMotion.LocalDirections

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  {ι κ σ : Type} {D : CurveDisks X ι}
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  {W K : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
  {T : Type*} [TopologicalSpace T] [ChartedSpace W T]
  {Y : Type u} [TopologicalSpace Y] [ChartedSpace K Y]
  {p : Y → T} [∀ z, ChartedSpace ℂ (Fiber p z)] {t : T}
  {S : Type v} [TopologicalSpace S] [ChartedSpace SurfaceMarking.Plane S] {o : SurfaceOrientation S}
  {Λ : Type*} {V : Λ → Set X}
  {M : Cover D B κ}

set_option maxHeartbeats 2400000


namespace ProductComparison
open SurfaceMarking.MarkedPoints

variable {g : ℕ}

namespace UnifiedDiskPatch

def regular (A : UnifiedDiskPatch.{u,v} o g) :
    RegularMark (Parameter g) (Parameter g × ℂ) o A.toPatch.m :=
  A.R.regular_mark A.hm A.toPatch.direct

theorem regular_charts (A : UnifiedDiskPatch.{u,v} o g) (z : A.toPatch.D) :
    RegularTrial (Parameter g) (Parameter g × ℂ) A.toPatch.p z :=
  A.R.regular_trial z

variable [CompactSpace S]

theorem from_trial (h2 : 2 ≤ g) (A : UnifiedDiskPatch.{u,v} o g)
    [T2Space Y] [FiniteDimensional ℂ W] [FiniteDimensional ℂ K]
    (hp : Continuous p) {m : ∀ z, S ≃ₜ Fiber p z} (hm : RegularMark W K o m)
    (hz : RegularTrial W K p t)
    (f : Fiber p t ≃ₜ Fiber A.toPatch.p A.toPatch.center)
    (hf : HolomorphicMap f) (hi : HolomorphicMap f.symm) :
    ∃ H : TotalExtension W (Parameter g) K (Parameter g × ℂ) o m A.toPatch.m f,
      HasInverse H := by
  have hd : 3*g-3 = Module.finrank ℂ A.D.tangentAtlas.H1 := by
    have := A.D.tangent_dimension A.h A.hg h2
    omega
  exact trial_extension_dim (n := A.toPatch.m) hd A.R A.h A.hg h2 A.L A.hL hp hm hz f hf hi
    A.regular

theorem central_extensions (h2 : 2 ≤ g) :
    CentralExtensions (Parameter g × ℂ) (toPatch.{u,v} (o := o) (g := g)) := by
  intro A B x f hf hi
  exact from_trial h2 B A.holomorphic.continuous A.regular (A.regular_charts x) f hf hi

theorem induce [T2Space S] [T2Space Y] [FiniteDimensional ℂ W] [FiniteDimensional ℂ K]
    (hg : HasGenus S g) (h2 : 2 ≤ g) (hp : Continuous p) (hx : ∀ z, ComplexAtlas (Fiber p z))
    {m : ∀ z, S ≃ₜ Fiber p z} (hm : RegularMark W K o m) (hz : ∀ z, RegularTrial W K p z) :
    LocalInduction W K (Parameter g × ℂ) m (toPatch.{u,v} (o := o) (g := g)) := by
  intro t
  let _ := (m t).compactSpace
  let _ := (m t).t2Space
  obtain ⟨A,f,hf,hi⟩ := direct_centers (o := o) hg h2 _ (hx t) (m t) (hm.direct t)
  exact ⟨A,f,hf,hi,from_trial h2 A hp hm (hz t) f hf hi⟩

end UnifiedDiskPatch

universe w

/-- The Teichmüller space and its universal marked curve classify
all holomorphic families in smoothly oriented trivializations with
holomorphic submersion charts and compact fibers. -/
theorem classify_regular_trials (o : SurfaceOrientation S) [CompactSpace S] [T2Space S]
    (hg : HasGenus S g) (h2 : 2 ≤ g) : ClassifiesRegularTrials.{u,v,w} o g := by
  let F := UnifiedDiskPatch.toPatch.{u,v} (o := o) (g := g)
  obtain ⟨tb,cb,tt,ct,hb,hb',ht,ht',hp,_,_,hc⟩ :=
    family_from_direct_centers F hg h2 (UnifiedDiskPatch.direct_centers hg h2)
      (UnifiedDiskPatch.central_extensions h2) UnifiedDiskPatch.holomorphic UnifiedDiskPatch.moving
  refine ⟨tb,cb,tt,ct,hb,hb',ht,ht',hp,?_⟩
  intro W K B _ _ _ _ _ _ _ _ _ Y _ _ _ p _ hx m hp' hm hz
  exact hc W K B Y p hx m hp' (UnifiedDiskPatch.induce hg h2 hp'.continuous hx hm hz)

end ProductComparison
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
