import ComplexFiberBundle.Geometry.PeriodMaps.StalkPeriods
import ComplexFiberBundle.Geometry.PeriodMaps.ImageMorphism

/-! Integral direct image on an arbitrary product chart. Restricting to
a fiber and pulling back through the chart gives the same Čech class on
the reference fiber for every nearby value of a regular section. -/
noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold TensorProduct unitInterval
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
open FlatPeriods.CechPeriod
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X C : Type} [TopologicalSpace S] [TopologicalSpace X]
  [TopologicalSpace C] {f : X → S} {s : S}

namespace IntegralFrame

variable (p : Products f) (b : FamilyChart f s C)

def homeo (t : S) (ht : t ∈ b.U) : C ≃ₜ CurveFiber f t :=
  (show FamilyChart f t C from ⟨b.U,b.openSet,ht,b.chart,b.over⟩).fiber

def coord (t : S) (ht : t ∈ b.U) (v : lattice p t) : One C ℤ :=
  restrictClass (FlatPeriods.cm (homeo b t ht)) (traceZ p t v)

theorem coord_injective (t : S) (ht : t ∈ b.U) : Function.Injective (coord p b t ht) :=
  (restrict_injective (A := ℤ) (homeo b t ht)).comp (traceZ_injective p t)

def dom : Opens S := ⟨b.U,b.openSet⟩

theorem coord_extend (a : Rep C ℤ) (t : S) (ht : t ∈ b.U) :
    coord p b t ht (openGerm p.cont (locallyZ f) (dom b) (clQ (extendZ p b a)) ht) =
      clQ a := by
  change clQ (restrictRep (FlatPeriods.cm (homeo b t ht))
    (restrictZ p (U := dom b) ht (extendZ p b a))) = clQ a
  apply (eq_classes _ _).mpr
  refine ⟨0,fun x _ => ⟨0,Eventually.of_forall fun y => ?_⟩⟩
  change a.rep x y - put b (fun i => put b (fun j => a.rep i.2 j.2)
    (back b t ht y)) (back b t ht x) - 0 = 0
  rw [put_back,put_back,sub_self,sub_zero]

/-- Every constant Čech class is represented on the whole product chart. -/
theorem fixed (u : One C ℤ) :
    ∃ x : ∀ t, lattice p t,
      ∀ t (ht : t ∈ b.U), ZReg p t x ∧ coord p b t ht (x t) = u := by
  classical
  refine Quot.inductionOn u ?_
  intro a
  let A := clQ (extendZ p b a)
  let x : ∀ t, lattice p t := fun t =>
    if h : t ∈ b.U then openGerm p.cont (locallyZ f) (dom b) A h else 0
  have hx : ∀ t (h : t ∈ b.U), x t = openGerm p.cont (locallyZ f) (dom b) A h :=
    fun t h => dite_eq_left h
  refine ⟨x,fun t ht => ⟨⟨dom b,ht,A,hx⟩,?_⟩⟩
  rw [hx t ht]
  exact coord_extend p b a t ht

theorem coord_surjective (t : S) (ht : t ∈ b.U) : Function.Surjective (coord p b t ht) := by
  intro u
  obtain ⟨x,hx⟩ := fixed p b u
  exact ⟨x t,(hx t ht).2⟩

theorem regular_iff (t : S) (ht : t ∈ b.U) (x : ∀ y, lattice p y) :
    ZReg p t x ↔ ∀ᶠ y in 𝓝 t, ∀ hy : y ∈ b.U,
      coord p b y hy (x y) = coord p b t ht (x t) := by
  obtain ⟨a,ha⟩ := fixed p b (coord p b t ht (x t))
  have h₀ : a t = x t := coord_injective p b t ht (ha t ht).2
  constructor
  · intro hx
    filter_upwards [(good_Z p).separated (ha t ht).1 hx h₀] with y hy
    intro h
    rw [← hy]
    exact (ha y h).2
  · intro h
    apply (good_Z p).congr _ (ha t ht).1
    filter_upwards [b.openSet.eventually_mem ht,h] with y hy he
    exact coord_injective p b y hy ((ha y hy).2.trans (he hy).symm)

end IntegralFrame
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
