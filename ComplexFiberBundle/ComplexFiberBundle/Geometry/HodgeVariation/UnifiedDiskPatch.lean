import ComplexFiberBundle.Geometry.HodgeVariation.MarkedDiskPatch
import ComplexFiberBundle.Geometry.HodgeVariation.TangentDimension
import ComplexFiberBundle.Geometry.HodgeVariation.ExtendFromMarkedCenters

noncomputable section
open Filter Topology Set TopologicalSpace
open scoped ContDiff Manifold
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.ProductComparison
open DiskMotion DiskMotion.LocalDirections
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates SurfaceMarking
open SurfaceMarking.MarkedSeparation SurfaceMarking.MarkedGluing SurfaceMarking.MarkedOrbit
open SurfaceMarking.MarkedPatch SurfaceMarking.MarkedAtlas SurfaceMarking.MarkedClassification

universe u v
variable {S : Type v} [TopologicalSpace S] [ChartedSpace SurfaceMarking.Plane S]
  {o : SurfaceOrientation S} {g : ℕ}

set_option maxHeartbeats 2400000

abbrev Parameter (g : ℕ) := Fin (3*g-3) → ℂ

/-- A marked disk patch with common parameter space in genus g.
The actual coordinates of the moving family and the augmented linear
isomorphism are retained after shrinking the deformation. -/
structure UnifiedDiskPatch (o : SurfaceOrientation S) (g : ℕ) where
  X : Type u
  [topo : TopologicalSpace X]
  [charts : ChartedSpace ℂ X]
  [t2 : T2Space X]
  [compact : CompactSpace X]
  h : ComplexAtlas X
  hg : HasGenus X g
  m : S ≃ₜ X
  hm : DirectMark o m
  n : ℕ
  D : CurveDisks X (Fin n)
  P : LocalDirections D (Fin (3*g-3))
  R : P.cover.Embeddings
  Q : PatchStructure R o m
  ha : ∀ b : R.base, P.cover.PreservesAreaSign b.val
  L : ((Fin n → DiskAlgebra) × Parameter g) ≃L[ℂ] ↥D.tangentAtlas.cocycles
  hL : ∀ x, L x = D.tangentAtlas.delta x.1 +
          ∑ k, x.2 k • D.cocycle (D.potential_is_primitive (P.a k))

namespace UnifiedDiskPatch

instance curve_topology (A : UnifiedDiskPatch.{u,v} o g) : TopologicalSpace A.X := A.topo

instance curve_charts (A : UnifiedDiskPatch.{u,v} o g) : ChartedSpace ℂ A.X := A.charts

instance curve_t2 (A : UnifiedDiskPatch.{u,v} o g) : T2Space A.X := A.t2

instance curve_compact (A : UnifiedDiskPatch.{u,v} o g) : CompactSpace A.X := A.compact

abbrev toPatch (A : UnifiedDiskPatch.{u,v} o g) : Patch.{u,v} (Parameter g) o :=
  A.Q.toPatch

instance total_t2 (A : UnifiedDiskPatch.{u,v} o g) : T2Space A.toPatch.X :=
  inferInstanceAs (T2Space (A.R.base × A.X))

instance total_charts (A : UnifiedDiskPatch.{u,v} o g) :
    ChartedSpace (Parameter g × ℂ) A.toPatch.X := A.Q.totalCharts

instance total_manifold (A : UnifiedDiskPatch.{u,v} o g) :
    IsManifold 𝓘(ℂ,Parameter g × ℂ) 1 A.toPatch.X := A.Q.total_manifold

theorem holomorphic (A : UnifiedDiskPatch.{u,v} o g) :
    ContMDiff 𝓘(ℂ,Parameter g × ℂ) 𝓘(ℂ,Parameter g) 1 A.toPatch.p :=
  A.Q.projection_holomorphic

theorem moving (A : UnifiedDiskPatch.{u,v} o g) : MovingCharts (family A.toPatch) :=
  A.Q.moving

theorem realize {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [CompactSpace X] [T2Space X]
    (h : ComplexAtlas X) (m : S ≃ₜ X) (hm : DirectMark o m)
    (hg : HasGenus X g) (h2 : 2 ≤ g) :
    ∃ A : UnifiedDiskPatch.{u,v} o g, ∃ f : X ≃ₜ Fiber A.toPatch.p A.toPatch.center,
      HolomorphicMap f ∧ HolomorphicMap f.symm ∧ ∀ s, f (m s) = A.toPatch.m A.toPatch.center s := by
  obtain ⟨n,D,_⟩ := tangent_disk_system h
  have hd : Module.finrank ℂ D.tangentAtlas.H1 = 3*g-3 := by
    have := D.tangent_dimension h hg h2
    omega
  have choose (k : ℕ) (hk : Module.finrank ℂ D.tangentAtlas.H1 = k) :
      ∃ (P : LocalDirections D (Fin k)) (R : P.cover.Embeddings) (_ : PatchStructure R o m),
        (∀ b : R.base, P.cover.PreservesAreaSign b.val) ∧
        ∃ L : ((Fin n → DiskAlgebra) × (Fin k → ℂ)) ≃L[ℂ] ↥D.tangentAtlas.cocycles,
          ∀ x, L x = D.tangentAtlas.delta x.1 +
            ∑ j, x.2 j • D.cocycle (D.potential_is_primitive (P.a j)) := by
    subst k
    obtain ⟨P,F,β,hβ,_,_,_,_,_,_,_,_,_,_,L,hL⟩ := marked_disk_system D h hg h2 hm
    obtain ⟨F',_,_,_,ha⟩ := F.small_ball
    obtain ⟨H⟩ := extract_germ F' (local_action F' h hg h2 L hL)
    exact ⟨P,H.model,H.patchStructure hm ha,fun b => ha (H.incl b),L,hL⟩
  obtain ⟨P,R,Q,ha,L,hL⟩ := choose _ hd
  let A : UnifiedDiskPatch.{u,v} o g :=
    { X := X, h := h, hg := hg, m := m, hm := hm, n := n,
      D := D, P := P, R := R, Q := Q, ha := ha, L := L, hL := hL }
  exact ⟨A,Q.center,Q.center_hol,Q.center_inv,fun _ => rfl⟩

theorem direct_centers (hg : HasGenus S g) (h2 : 2 ≤ g) :
    DirectCenters (toPatch.{u,v} (o := o) (g := g)) := by
  intro X _ _ _ _ h m hm
  obtain ⟨A,f,hf,hi,_⟩ := realize h m hm (periodsThroughMarking m hg) h2
  exact ⟨A,f,hf,hi⟩

/-- The family of all disk patches has common base and total-space
model spaces. Every marked Riemann surface occurs at a center. -/
theorem uniform_family (hg : HasGenus S g) (h2 : 2 ≤ g) :
    let F := toPatch.{u,v} (o := o) (g := g)
    DirectCenters F ∧
    (∀ A, T2Space (F A).X) ∧
    (∀ A, IsManifold 𝓘(ℂ,Parameter g × ℂ) 1 (F A).X) ∧
    (∀ A, ContMDiff 𝓘(ℂ,Parameter g × ℂ) 𝓘(ℂ,Parameter g) 1 (F A).p) ∧
    (∀ A, MovingCharts (family (F A))) ∧
    ∀ (A : UnifiedDiskPatch.{u,v} o g) (b : A.R.base), A.P.cover.PreservesAreaSign b.val :=
  ⟨direct_centers hg h2,total_t2,total_manifold,holomorphic,moving,fun A => A.ha⟩

end UnifiedDiskPatch
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.ProductComparison
end
