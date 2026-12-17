import ComplexFiberBundle.Geometry.PeriodMaps.ActualPullbackMarkings
import ComplexFiberBundle.Geometry.PeriodMaps.RelativeAtlasMonodromy

/-! Relative and absolute connections on the pulled-back family.
The open sets, transition functions and horizontal sections live on
the actual varying curves. The marking is used only to prove the
criterion in terms of monodromy. -/

noncomputable section
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open Filter Set Topology
open scoped Manifold ContDiff unitInterval
namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

universe u v w
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

variable {S : Type v} [TopologicalSpace S] {f : X → S} {s : S}
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℂ E]

abbrev FlatFiber (f : X → S) (s : S) := FlatModuli (CurveFiber f s)

namespace ProductMark

variable (D : ProductMark f s) (u : E → ↥D.U)

/-- Pull the total-space horizontal frames to an actual curve of the family. -/
def onFiber (A : FrameCover (D.ActualPullback u)) (t : E) : FrameCover (CurveFiber f (u t).val) :=
  A.comap (D.actualInclusion u t) (D.continuous_actualInclusion u t)

/-- A single flat relative line over the total pullback realizes all the
specified fiberwise isomorphism classes over the parameter domain. -/
def realizes (A : FrameCover (D.ActualPullback u))
    (P : ∀ t, FlatFiber f (u t).val) (B : Set E) : Prop :=
  ∀ t ∈ B, ∃ h : (D.onFiber u A t).absolute, flatClass ⟨D.onFiber u A t,h⟩ = P t

def relativeFamily (P : ∀ t, FlatFiber f (u t).val) (B : Set E) : Prop :=
  ∃ A : FrameCover (D.ActualPullback u),
    A.relativeOn (D.actualProj u) B ∧ D.realizes u A P B

def absoluteFamily (P : ∀ t, FlatFiber f (u t).val) (B : Set E) : Prop :=
  ∃ A : FrameCover (D.ActualPullback u),
    A.absoluteOn (D.actualProj u ⁻¹' B) ∧ D.realizes u A P B

variable (hu : Continuous u) (d : ∀ y, FiberData (CurveFiber f y))
    (l : ∀ y, HasLocalContractions (CurveFiber f y))

def markedTransport (P : ∀ t, FlatFiber f (u t).val) : E → DR f s := fun t =>
  D.deRhamCoord (u t) (atlasEquiv (l _) (P t))

include d in
theorem realizes_iff (A : FrameCover (D.ActualPullback u)) (P : ∀ t, FlatFiber f (u t).val)
    (B : Set E) (hA : A.relativeOn (D.actualProj u) B) :
    D.realizes u A P B ↔
      presents (A.comap (D.actualHomeo u hu) (D.actualHomeo u hu).continuous)
        (D.markedTransport u l P) B := by
  let C := A.comap (D.actualHomeo u hu) (D.actualHomeo u hu).continuous
  have ht (t : E) (h : (D.onFiber u A t).absolute) :
      ∃ L : FramedLine (CurveFiber f s),
        line L = D.deRhamCoord (u t)
          (atlasEquiv (l _) (flatClass ⟨D.onFiber u A t,h⟩)) ∧
        (C.slice t).carries L := by
    let M : AbsoluteLine (CurveFiber f (u t).val) := ⟨D.onFiber u A t,h⟩
    exact ⟨(transport M).comp (chains (cm (D.homeo (u t)))),rfl,
      (carries_transport M).comap (cm (D.homeo (u t)))⟩
  constructor
  · intro h t hb
    obtain ⟨a,e⟩ := h t hb
    obtain ⟨L,eq,car⟩ := ht t a
    exact ⟨L,eq.trans (congrArg (fun m => D.deRhamCoord (u t) (atlasEquiv (l _) m)) e),car⟩
  · intro h t hb
    have a : (D.onFiber u A t).absolute :=
      A.fiberAbsolute _ (D.continuous_actualInclusion u t) hA hb (fun _ => rfl)
    obtain ⟨L,eq,car⟩ := ht t a
    obtain ⟨M,eq',car'⟩ := h t hb
    refine ⟨a,(atlasEquiv (l _)).injective ((D.dR_bijective d (u t)).1 ?_)⟩
    exact eq.symm.trans ((congrArg line (car.unique car')).trans eq')

include hu d in
theorem actualHolomorphic (P : ∀ t, FlatFiber f (u t).val) (B : Set E) (ho : IsOpen B) :
    D.relativeFamily u P B ↔ ∀ t ∈ B,
      HolCharacterAt (fun v => monodromy (D.markedTransport u l P v)) t := by
  rw [← markedHolomorphic (d s) (D.markedTransport u l P) B ho]
  let e := D.actualHomeo u hu
  constructor
  · rintro ⟨A,hA,r⟩
    exact ⟨A.comap e e.continuous,(D.relative_iff u hu A B).mpr hA,
      (D.realizes_iff u hu d l A P B hA).mp r⟩
  · rintro ⟨C,hC,r⟩
    let A := C.comap e.symm e.symm.continuous
    have eq : A.comap e e.continuous = C := C.comap_homeo_cancel e.symm
    have hA := (D.relative_iff u hu A B).mp (eq.symm ▸ hC)
    exact ⟨A,hA,(D.realizes_iff u hu d l A P B hA).mpr (eq.symm ▸ r)⟩

include hu d in
theorem actualHorizontal (P : ∀ t, FlatFiber f (u t).val) (B : Set E) (ho : IsOpen B) :
    D.absoluteFamily u P B ↔ ∀ t ∈ B,
      constantAt (fun v => monodromy (D.markedTransport u l P v)) t := by
  rw [← markedHorizontal (d s) (D.markedTransport u l P) B ho]
  let e := D.actualHomeo u hu
  have imp (A : FrameCover (D.ActualPullback u))
      (h : A.absoluteOn (D.actualProj u ⁻¹' B)) : A.relativeOn (D.actualProj u) B := by
    intro i j y hy hi hj
    exact ⟨fun _ => A.weight i y - A.weight j y,differentiableAt_const _,h i j y hy hi hj⟩
  constructor
  · rintro ⟨A,hA,r⟩
    exact ⟨A.comap e e.continuous,(D.absolute_iff u hu A B).mpr hA,
      (D.realizes_iff u hu d l A P B (imp A hA)).mp r⟩
  · rintro ⟨C,hC,r⟩
    let A := C.comap e.symm e.symm.continuous
    have eq : A.comap e e.continuous = C := C.comap_homeo_cancel e.symm
    have hA := (D.absolute_iff u hu A B).mp (eq.symm ▸ hC)
    exact ⟨A,hA,(D.realizes_iff u hu d l A P B (imp A hA)).mpr (eq.symm ▸ r)⟩

end ProductMark

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
end
