import NonlinearBKNMorphism.Geometry.HodgeVariation.ClosedUnmarkedIsomorphisms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  [CompactSpace S] [T2Space S] {g : ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A B : Patch.{u,v} V o) (P : Gauge A.D S) (Q : Gauge B.D S)

def family (A : Patch V o) := curve A.analytic A.m

omit [NormedSpace ℂ V] [T2Space S] in
theorem point_evaluation (s : S) :
    Continuous (fun z : ↥(comparisons P Q) =>
      (fiberMap (family A) (family B) P Q z (A.m (leftBase P Q z) s)).val) := by
  have he : Continuous (fun z : ↥(comparisons P Q) => comparison P Q z s) :=
    (evaluation P Q).comp (continuous_id.prodMk continuous_const)
  have hb : Continuous (rightBase P Q) := continuous_subtype_val.fst.snd
  have h := B.cont.comp (hb.prodMk he)
  apply h.congr
  intro z
  let a := leftBase P Q z
  let b := rightBase P Q z
  change (B.m b (comparison P Q z s)).val =
    (B.m b (comparison P Q z ((A.m a).symm (A.m a s)))).val
  rw [Homeomorph.symm_apply_apply]

theorem re_marked_closed [T2Space B.X] [Finite B.G]
    (hg : HasGenus S g) (h2 : 2 ≤ g)
    (hc : MovingCharts (family A)) (hd : MovingCharts (family B))
    (ext : Extends V V o A.m B.m) (a b : DirectDiffeo o) :
    IsClosed (good (x := leftBase P Q) (y := rightBase P Q)
      o (remark A.m a) (remark B.m b) (fiberMap (family A) (family B) P Q)) := by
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
    continuous_subtype_val.fst.fst (fun s => point_evaluation A B P Q (a.e s))
    (forward_closed _ _ P Q hc hd) (backward_closed _ _ P Q hc hd)

theorem parameter_equality_closed [T2Space B.X] [Finite B.G]
    (hg : HasGenus S g) (h2 : 2 ≤ g)
    (hc : MovingCharts (family A)) (hd : MovingCharts (family B))
    (ext : Extends V V o A.m B.m)
    (h : Invariant (family A) (family B) P Q) (a b : DirectDiffeo o) :
    IsClosed {z : A.D × B.D | parameter A a z.1 = parameter B b z.2} := by
  convert closed_projection P Q _ (re_marked_closed A B P Q hg h2 hc hd ext a b) using 1
  ext z
  constructor
  · intro hz
    have ht : classOf o (curve A.analytic (remark A.m a) z.1) =
        classOf o (curve B.analytic (remark B.m b) z.2) := congrArg Subtype.val hz
    obtain ⟨k⟩ := class_eq.mp ht
    let w := encode (family A) (family B) P Q h z.1 z.2 k.e k.hol k.inv
    refine ⟨w,?_,rfl⟩
    let f : Fiber A.p z.1 ≃ₜ Fiber B.p z.2 := fiberMap (family A) (family B) P Q w
    have he : f = k.e := decode (family A) (family B) P Q h z.1 z.2 k.e k.hol k.inv
    change HolomorphicMap f ∧ HolomorphicMap f.symm ∧
      MarkedMaps.Respects o (remark A.m a z.1) (remark B.m b z.2) f
    rw [he]
    exact ⟨k.hol,k.inv,k.marked⟩
  · rintro ⟨w,hw,rfl⟩
    apply Subtype.ext
    exact class_eq.mpr ⟨⟨fiberMap (family A) (family B) P Q w,hw.1,hw.2.1,hw.2.2⟩⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
end
