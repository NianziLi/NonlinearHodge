import NonlinearBKNMorphism.Geometry.HodgeVariation.OpenManifoldRealization
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {ι : Type*}
  {B : Type*} {Y : Type u} [TopologicalSpace Y] {p : Y → B}
  [∀ z, ChartedSpace ℂ (Fiber p z)] {m : ∀ z, S ≃ₜ Fiber p z}

/-- Restrict the pointed quotient to precisely the smooth marked part. -/
abbrev TotalSpace (o : SurfaceOrientation S) :=
  {w : Total.{u,v} o // forget o w ∈ smoothClasses o}

def base (o : SurfaceOrientation S) (w : TotalSpace.{u,v} o) : ↥(smoothClasses o) :=
  ⟨forget o w.val,w.property⟩

def liftPoint (hx : ∀ z, ComplexAtlas (Fiber p z))
    (h : ∀ z, classifier o hx m z ∈ smoothClasses o) (y : Y) : TotalSpace.{u,v} o :=
  ⟨imagePoint o hx m y,h (p y)⟩

def chartPoint (A : Patch.{u,v} V o) (a : DirectDiffeo o) (y : A.X) : TotalSpace.{u,v} o :=
  liftPoint (m := remark A.m a) A.analytic (fun z => (parameter A a z).property) y

omit [NormedSpace ℂ V] in
theorem base_chartPoint (A : Patch.{u,v} V o) (a : DirectDiffeo o) (y : A.X) :
    base o (chartPoint A a y) = parameter A a (A.p y) := rfl

omit [NormedSpace ℂ V] in
theorem chartPoint_fiber (A : Patch.{u,v} V o) (a : DirectDiffeo o)
    (x : A.D) (y : Fiber A.p x) :
    (chartPoint A a y.val).val = pointOf o (curve A.analytic (remark A.m a) x) y :=
  congrArg Prod.snd (toPullback_fiber o A.analytic (remark A.m a) x y)

omit [NormedSpace ℂ V] in
theorem range_chartPoint (A : Patch.{u,v} V o) (a : DirectDiffeo o)
    (w : TotalSpace.{u,v} o) (x : A.D) (h : parameter A a x = base o w) :
    ∃ y : A.X, A.p y = x ∧ chartPoint A a y = w := by
  let C := curve A.analytic (remark A.m a) x
  have he : forget o w.val = classOf o C := congrArg Subtype.val h.symm
  obtain ⟨y,hy⟩ := inclusion_surjective o C ⟨w.val,he⟩
  exact ⟨(y : Fiber A.p x).val,(y : Fiber A.p x).property,
    Subtype.ext ((chartPoint_fiber A a x y).trans (congrArg Subtype.val hy))⟩

variable [CompactSpace S] [T2Space S] {g : ℕ}

omit [NormedSpace ℂ V] in
theorem chartPoint_injective (hg : HasGenus S g) (h2 : 2 ≤ g)
    (A : Patch.{u,v} V o) (a : DirectDiffeo o) :
    Function.Injective (chartPoint A a) := by
  intro y z h
  have he : A.p y = A.p z := parameter_injective A hg h2 a (congrArg (base o) h)
  apply (toPullback_bijective o A.analytic (remark A.m a) hg h2).1
  exact Subtype.ext (Prod.ext he (congrArg Subtype.val h))

omit [NormedSpace ℂ V] in
theorem chartPoint_cover (F : ι → Patch.{u,v} V o) (hc : Centers F) (w : TotalSpace.{u,v} o) :
    ∃ k : ι × DirectDiffeo o, w ∈ range (chartPoint (F k.1) k.2) := by
  obtain ⟨i,a,he⟩ := centers_cover F hc (base o w)
  obtain ⟨y,_,hy⟩ := range_chartPoint (F i) a w _ he
  exact ⟨(i,a),y,hy⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
end
