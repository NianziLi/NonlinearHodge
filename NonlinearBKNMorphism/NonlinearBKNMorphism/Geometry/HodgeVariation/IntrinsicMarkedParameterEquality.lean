import NonlinearBKNMorphism.Geometry.HodgeVariation.ClosedBiholomorphicFibers
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v
namespace IsomSpace

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  [CompactSpace S] [T2Space S] {g : ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A B : Patch.{u,v} V o) (hg : HasGenus S g) (h2 : 2 ≤ g)
  (hc : MovingCharts (family A)) (hd : MovingCharts (family B))

omit [NormedSpace ℂ V] in
theorem point_evaluation (s : S) :
    Continuous (fun z : ↥(closure (locus (family A) (family B))) =>
      (lift (family A) (family B) hg h2 hc hd z (A.m (fst (family A) (family B) z) s)).val) := by
  have he : Continuous (fun z : ↥(closure (locus (family A) (family B))) => induced (family A) (family B) hg h2 hc hd z s) :=
    (joint _ _ hg h2 hc hd).1.comp (continuous_id.prodMk continuous_const)
  have hb : Continuous (snd (family A) (family B)) := continuous_subtype_val.fst.snd
  have h := B.cont.comp (hb.prodMk he)
  apply h.congr
  intro z
  let a := fst (family A) (family B) z
  let b := snd (family A) (family B) z
  change (B.m b (induced (family A) (family B) hg h2 hc hd z s)).val =
    (B.m b (induced (family A) (family B) hg h2 hc hd z ((A.m a).symm (A.m a s)))).val
  rw [Homeomorph.symm_apply_apply]

theorem re_marked_closed [T2Space B.X]
    (ext : Extends V V o A.m B.m) (a b : DirectDiffeo o) :
    IsClosed (good (x := fst (family A) (family B)) (y := snd (family A) (family B))
      o (remark A.m a) (remark B.m b) (lift (family A) (family B) hg h2 hc hd)) := by
  let _ := finite_group hg h2 B
  let _ := B.group
  let _ := B.base
  let _ := B.total
  let _ := B.contAction
  have hn : Continuous (fun z : B.D × S => (remark B.m b z.1 z.2).val) :=
    B.cont.comp (continuous_fst.prodMk (b.smooth.continuous.comp continuous_snd))
  have hi : ∀ z s, b.e.symm (B.ρ (remark B.m b z s).val) = s := by
    intro z s
    change b.e.symm (B.ρ (B.m z (b.e s)).val) = s
    rw [B.inverse,b.e.symm_apply_apply]
  exact marked_closed hg h2 B.analytic hn (fun y => b.e.symm (B.ρ y))
    (b.inverse_smooth.continuous.comp B.continuous) hi B.orbit (remark_extends ext a b)
    continuous_subtype_val.fst.fst (fun s => point_evaluation A B hg h2 hc hd (a.e s))
    (forward_closed _ _ hg h2 hc hd) (backward_closed _ _ hg h2 hc hd)

include hg h2 hc hd in
theorem parameter_equality_closed [T2Space B.X]
    (ext : Extends V V o A.m B.m)
    (a b : DirectDiffeo o) :
    IsClosed {z : A.D × B.D | parameter A a z.1 = parameter B b z.2} := by
  convert closed_projection (family A) (family B) _ (re_marked_closed A B hg h2 hc hd ext a b) using 1
  ext z
  constructor
  · intro hz
    have ht : classOf o (curve A.analytic (remark A.m a) z.1) =
        classOf o (curve B.analytic (remark B.m b) z.2) := congrArg Subtype.val hz
    obtain ⟨k⟩ := class_eq.mp ht
    let w := point (family A) (family B) z.1 z.2 k.e k.hol k.inv
    refine ⟨w,?_,rfl⟩
    let f : Fiber A.p z.1 ≃ₜ Fiber B.p z.2 := lift (family A) (family B) hg h2 hc hd w
    have he : f = k.e := decode (family A) (family B) hg h2 hc hd z.1 z.2 k.e k.hol k.inv
    change HolomorphicMap f ∧ HolomorphicMap f.symm ∧
      MarkedMaps.Respects o (remark A.m a z.1) (remark B.m b z.2) f
    rw [he]
    exact ⟨k.hol,k.inv,k.marked⟩
  · rintro ⟨w,hw,rfl⟩
    apply Subtype.ext
    exact class_eq.mpr ⟨⟨lift (family A) (family B) hg h2 hc hd w,hw.1,hw.2.1,hw.2.2⟩⟩

end IsomSpace
end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
end
