import NonlinearBKNMorphism.Geometry.HodgeVariation.CompactAutomorphismBound
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.FiniteCentralGroup
open MarkedSeparation MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  [CompactSpace S] [T2Space S] {g : ℕ}
  {V : Type*} [NormedAddCommGroup V]

theorem finite_orbit_group (hg : HasGenus S g) (h2 : 2 ≤ g)
    (A : Patch.{u,v} V o) (P : Gauge A.D S) (h : Invariant (family A) (family A) P P) :
    Finite A.G := by
  let _ := A.group
  let _ := A.base
  let _ := A.total
  let _ := A.contAction
  let _ : CompactSpace (Fiber A.p A.center) := (A.m A.center).compactSpace
  let _ : T2Space (Fiber A.p A.center) := (A.m A.center).t2Space
  let Q : Gauge Unit S := {
    d := fun _ => P.d A.center
    zero := fun _ => P.zero A.center
    cont := P.cont.comp (continuous_const.prodMk continuous_snd)
  }
  have hf := finite_automorphisms (A.analytic A.center) hg h2 (A.m A.center) Q
    (h A.center A.center)
  let act := central A.orbit.over A.orbit.fix
  apply Set.finite_univ_iff.mp
  apply Set.Finite.of_injOn (f := act) _ _ hf
  · intro a _
    have he : (act a).symm = act a⁻¹ := by
      apply Homeomorph.ext
      intro x
      apply (act a).injective
      rw [Homeomorph.apply_symm_apply]
      apply Subtype.ext
      exact (smul_inv_smul a x.val).symm
    exact ⟨A.orbit.hol a,by rw [he];exact A.orbit.hol _⟩
  · intro a _ b _ hab
    have he : b⁻¹ * a = 1 := by
      apply A.orbit.faithful
      intro y
      have hs : a • y.val = b • y.val :=
        congrArg (fun k : Fiber A.p A.center ≃ₜ Fiber A.p A.center => (k y).val) hab
      rw [mul_smul,hs,inv_smul_smul]
    exact (inv_mul_eq_one.mp he).symm

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.FiniteCentralGroup
end
