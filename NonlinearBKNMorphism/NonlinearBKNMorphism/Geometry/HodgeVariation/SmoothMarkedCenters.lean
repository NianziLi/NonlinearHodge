import NonlinearBKNMorphism.Geometry.HodgeVariation.RemarkingFamily
import NonlinearBKNMorphism.Geometry.HodgeVariation.RealizeMarkedAtlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedAtlas
open MarkedGluing MarkedPoints MarkedPatch

universe u v

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Smooth, orientation preserving part of the quotient by marked
biholomorphic isomorphism. The predicate is on the *class*. -/
def smoothClasses (o : SurfaceOrientation S) : Set (Classes.{u,v} o) :=
  {c | ∃ C : Curve.{u,v} S, DirectMark o C.mark ∧ classOf o C = c}

/-- A single local family with unmarked orbit control at its center.
No classification map or overlap data is included here. -/
structure Patch (V : Type*) [NormedAddCommGroup V] (o : SurfaceOrientation S) where
  D : Opens V
  center : D
  [paths : PathConnectedSpace D]
  X : Type u
  [topo : TopologicalSpace X]
  p : X → D
  [charts : ∀ x, ChartedSpace ℂ (Fiber p x)]
  analytic : ∀ x, ComplexAtlas (Fiber p x)
  m : ∀ x, S ≃ₜ Fiber p x
  direct : ∀ x, DirectMark o (m x)
  cont : Continuous (fun z : D × S => (m z.1 z.2).val)
  ρ : X → S
  continuous : Continuous ρ
  inverse : ∀ x s, ρ (m x s).val = s
  G : Type u
  [group : Group G]
  [base : MulAction G D]
  [total : MulAction G X]
  [contAction : ContinuousConstSMul G X]
  orbit : OrbitData p G center

instance (P : Patch V o) : TopologicalSpace P.X := P.topo
instance (P : Patch V o) (x : P.D) : ChartedSpace ℂ (Fiber P.p x) := P.charts x
instance (P : Patch V o) : PathConnectedSpace P.D := P.paths

variable (P : Patch V o)

def parameter (a : DirectDiffeo o) (x : P.D) : ↥(smoothClasses o) :=
  ⟨classifier o P.analytic (remark P.m a) x, curve P.analytic (remark P.m a) x,
    (P.direct x).precomp a,rfl⟩

omit [NormedSpace ℂ V] in
theorem parameter_injective [CompactSpace S] [T2Space S]
    {g : ℕ} (hg : HasGenus S g) (h2 : 2 ≤ g) (a : DirectDiffeo o) :
    Function.Injective (parameter P a) := by
  let _ := P.group
  let _ := P.base
  let _ := P.total
  let _ := P.contAction
  intro x y h
  exact remark_injective hg h2 P.analytic P.cont P.ρ P.continuous P.inverse P.orbit a
    (congrArg Subtype.val h)

variable {ι : Type*} (F : ι → Patch V o)

/-- Only an ordinary biholomorphism of unmarked central curves is
required. There is no condition on its mapping class. -/
def Centers (F : ι → Patch.{u,v} V o) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace ℂ X] [CompactSpace X] [T2Space X],
    ComplexAtlas X → Nonempty (S ≃ₜ X) →
      ∃ i, ∃ f : X ≃ₜ Fiber (F i).p (F i).center, HolomorphicMap f ∧ HolomorphicMap f.symm

omit [NormedSpace ℂ V] in
theorem centers_cover [CompactSpace S] [T2Space S] (hc : Centers F)
    (c : ↥(smoothClasses o)) :
    ∃ (i : ι) (a : DirectDiffeo o), parameter (F i) a (F i).center = c := by
  obtain ⟨C,hC,he⟩ := c.property
  let _ := C.mark.compactSpace
  let _ := C.mark.t2Space
  obtain ⟨i,f,hf,hi⟩ := hc C.X C.atlas ⟨C.mark⟩
  obtain ⟨a,ha⟩ := covers_center (F i).analytic ((F i).direct (F i).center) hC f hf hi
  exact ⟨i,a,Subtype.ext (ha.symm.trans he)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedAtlas
end
