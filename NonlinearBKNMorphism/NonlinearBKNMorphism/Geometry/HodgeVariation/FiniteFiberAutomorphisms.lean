import NonlinearBKNMorphism.Geometry.HodgeVariation.CompactUnmarkedEnvelope
import NonlinearBKNMorphism.Geometry.HodgeVariation.ConstructMarkedFamily
import NonlinearBKNMorphism.Geometry.HodgeVariation.FinitenessOfCentralOrbitGroups
import NonlinearBKNMorphism.Geometry.HodgeVariation.MovingDiskCompactness
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContinuousMap unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

namespace IsomSpace

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S]
  [CompactSpace S] [T2Space S] {g : ℕ}
  {A B : Type*} [MetricSpace A] [MetricSpace B]
  (C : A → Curve.{u,v} S) (D : B → Curve.{u,v} S)

/-- The actual automorphism set of each member of a moving family is
finite by compactness of the comparison envelope and rigidity. -/
theorem finite_fiber_aut (hg : HasGenus S g) (h2 : 2 ≤ g) (hc : MovingCharts C) (x : A) :
    {f : (C x).X ≃ₜ (C x).X | HolomorphicMap f ∧ HolomorphicMap f.symm}.Finite := by
  let K : Set ((S → S) × (S → S)) := {p | ((x,x),p) ∈ closure (locus C C)}
  have hK : IsClosed K :=
    isClosed_closure.preimage (continuous_const.prodMk continuous_id)
  let _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK.isCompact
  let m := (C x).mark
  let _ := m.compactSpace
  let _ := m.t2Space
  let j : ↥K → Envelope C C := fun z => ⟨((x,x),z.val),z.property⟩
  have hj : Continuous j := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  let H : C(↥K × S,(C x).X) := ⟨fun z => m (z.1.val.1 z.2),
    m.continuous.comp ((joint C C hg h2 hc hc).1.comp
      ((hj.comp continuous_fst).prodMk continuous_snd))⟩
  apply (FiniteCentralGroup.compact_bound (C x).atlas hg h2 m
    (isCompact_range H.curry.continuous)).subset
  rintro f ⟨hf,hi⟩
  refine ⟨hf,hi,⟨_,subset_closure (encode C C x x f hf hi)⟩,?_⟩
  exact ContinuousMap.ext fun s => m.apply_symm_apply _

omit [ChartedSpace Plane S] [T2Space S] [CompactSpace S] in
theorem constant_family (C : Curve.{u,v} S) : MovingCharts (fun _ : Unit => C) := by
  intro _ s
  let x := C.mark s
  let e := chartAt ℂ x
  have hx := mem_chart_source ℂ x
  refine ⟨fun _ => e,?_,?_⟩
  · filter_upwards [(C.mark.continuous.comp continuous_snd).continuousAt
      (e.open_source.mem_nhds hx)] with z hz
    have hm : C.mark z.2 ∈ e.source := hz
    have h := mem_chart_source ℂ (C.mark z.2)
    exact ⟨⟨hm,C.atlas x _ _ hm h,C.atlas _ x _ h hm⟩,
      (e.continuousAt hm).comp (f := C.mark ∘ (Prod.snd : Unit × S → S)) (g := e) (x := z)
        (C.mark.continuous.comp continuous_snd).continuousAt⟩
  · filter_upwards [continuousAt_snd (e.open_target.mem_nhds (e.map_source hx))] with z hz
    have hm : z.2 ∈ e.target := hz
    exact ⟨hm,C.mark.symm.continuous.continuousAt.comp
      ((e.continuousAt_symm hm).comp continuousAt_snd)⟩

/-- Finiteness for a single compact curve, with no varying family as input. -/
theorem finite_biholomorphisms (hg : HasGenus S g) (h2 : 2 ≤ g) (C : Curve.{u,v} S) :
    {f : C.X ≃ₜ C.X | HolomorphicMap f ∧ HolomorphicMap f.symm}.Finite :=
  finite_fiber_aut (fun _ : Unit => C) hg h2 (constant_family C) ()

variable {V : Type*} [NormedAddCommGroup V] {o : SurfaceOrientation S}

theorem finite_group (hg : HasGenus S g) (h2 : 2 ≤ g)
    (A : Patch.{u,v} V o) : Finite A.G := by
  let _ := A.group
  let _ := A.base
  let _ := A.total
  let _ := A.contAction
  have hf : {f : Fiber A.p A.center ≃ₜ Fiber A.p A.center |
      HolomorphicMap f ∧ HolomorphicMap f.symm}.Finite :=
    finite_biholomorphisms hg h2 (family A A.center)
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

end IsomSpace
end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
end
