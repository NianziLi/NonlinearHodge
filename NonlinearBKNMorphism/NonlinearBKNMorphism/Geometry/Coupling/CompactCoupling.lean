import NonlinearBKNMorphism.Geometry.Coupling.CompactFiberPush
import NonlinearBKNMorphism.Geometry.Coupling.CompactProjection
import NonlinearBKNMorphism.Geometry.Coupling.ProperMean
import NonlinearBKNMorphism.Geometry.Coupling.ProperHamiltonians

/-!
# Minimal coupling and both fiber integral formulas

The volume is constant on connected bases. The identities at each
point hold without connectedness of either the base or the typical
fiber as soon as the correction and its zero mean are given.
-/

noncomputable section
open Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Coupling.Global

open Bochner MetricTensor Graphs.Hamiltonian VectorField MeasureTheory
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]

variable (P : ComplexFiberBundleOver B V X S Y)
    (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)

local instance compactCouplingBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance compactCouplingRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance compactCouplingModelMeasure : MeasurableSpace V := borel V
local instance compactCouplingFiberMeasure : MeasurableSpace Y := borel Y
local instance compactCouplingModelBorel : BorelSpace V := ⟨rfl⟩
local instance compactCouplingFiberBorel : BorelSpace Y := ⟨rfl⟩

local notation "E" => B × V


open RealFiber

variable [CompactSpace Y] {Ω : Subfibrations.TwoForm (B × V) X}
    (ind : Induces g H (fun x => bilinear (val Ω x)))
    (hs : Subfibrations.SmoothTwo Ω) (hc : Subfibrations.ClosedTwo Ω)

local notation "m" => Module.finrank ℝ V / 2

include ind hs hc in
/-- Remark 4.7, with the common volume read at any chosen base point. -/
theorem compact_correction_integrals [PreconnectedSpace S]
    {C : X → Coupling.TwoForm B} {ζ : Subfibrations.TwoForm B S}
    (hm : MeanZero P g H C) (he : Corrects P H Ω C ζ) (s₀ : S) :
    let vol := topPush P g H Ω s₀
    0 < vol ∧ (∀ s, topPush P g H Ω s = vol) ∧
    ∀ s a b, val ζ s ![a,b] = vol⁻¹ * mixedPush P g H Ω s a b ∧
      val ζ s ![a,b] = ((((m : ℕ) : ℝ) + 1) * vol)⁻¹ * powerPush P g H Ω s a b := by
  have h (s : S) :=
    (topPush_locally_constant P g H ind hs hc).apply_eq_of_preconnectedSpace s s₀
  refine ⟨topPush_pos P g H ind s₀,h,?_⟩
  intro s a b
  rw [← h s]
  exact correction_at P g H ind hs hm he s a b

include ind hs hc in
/-- The complete normalized construction from compact connected fibers
and a closed inducing form. No choice of fiber charts, moment data or
fiber integrals is needed. -/
theorem existsUnique_compact_coupling [ConnectedSpace Y] [PreconnectedSpace S] :
    ∃! M : FiberComoment B V P.f,
      FiberNormalized P g H M ∧ LocalComomentLaws P g H M ∧ EquivariantOnFibers P g H M ∧
      ∃! C : X → Coupling.TwoForm B, M.Represents H C ∧ MeanZero P g H C ∧
        Subfibrations.SmoothTwo (couplingTwo g H C) ∧
        Subfibrations.ClosedTwo (couplingTwo g H C) ∧
        ∃! ζ : Subfibrations.TwoForm B S,
          Subfibrations.SmoothTwo ζ ∧ Subfibrations.ClosedTwo ζ ∧
          Ω - couplingTwo g H C = Subfibrations.pullTwo E P.f ζ ∧
          ∀ s₀,
            let vol := topPush P g H Ω s₀
            0 < vol ∧ (∀ s, topPush P g H Ω s = vol) ∧
            ∀ s a b, val ζ s ![a,b] = vol⁻¹ * mixedPush P g H Ω s a b ∧
              val ζ s ![a,b] = ((((m : ℕ) : ℝ) + 1) * vol)⁻¹ * powerPush P g H Ω s a b := by
  have hp := Global.proper_of_compact P
  have pres := Subfibrations.RestrictedMetric.preserves_of_closed P Ω hs hc ind
  obtain ⟨M,⟨hn,hl,he⟩,hu⟩ := existsUnique_fiber_comoment P g H hp pres
  obtain ⟨law,par,_⟩ := (local_laws_iff P g H M).mp hl
  have h := closed_curvature_in_domain P g H hp ind hs hc hn
  have hm : MeanZero P g H h.form := fun s a b =>
    (normalized_curvature_mean P g H hn h.represents s a b).2
  obtain ⟨ζ,⟨hζ,hcζ,hd⟩,hζu⟩ := h.unique_correction pres law par ind hs hc
  have corr := (h.difference_iff ind ζ).mp hd
  refine ⟨M,⟨hn,hl,he,?_⟩,fun N hN => hu N ⟨hN.1,hN.2.1,hN.2.2.1⟩⟩
  refine ⟨h.form,⟨h.represents,hm,h.smooth law,h.closed pres law par,?_⟩,fun _ h' => h.unique h'.1⟩
  exact ⟨ζ,⟨hζ,hcζ,hd,compact_correction_integrals P g H ind hs hc hm corr⟩,
    fun η hη => hζu η ⟨hη.1,hη.2.1,hη.2.2.1⟩⟩

end NonlinearBKNMorphism.Coupling.Global
