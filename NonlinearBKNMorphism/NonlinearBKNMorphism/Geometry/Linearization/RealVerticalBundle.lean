import NonlinearBKNMorphism.Geometry.Linearization.RealSectionChange
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
The real pullback bundle, constructed using all smooth patches over
preferred base charts. Its fibers are identified with the actual
vertical tangent spaces, compatibly with every chart.
-/

noncomputable section
open Filter VectorField
open scoped Manifold Topology ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Coupling.Global
open NonlinearBKNMorphism.Graphs.Hamiltonian

namespace NonlinearBKNMorphism.Linearization.RealChart

set_option maxHeartbeats 900000

universe u v w
variable {B V : Type u} {X : Type v} {S : Type w}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ, B) ∞ S]
    {f : X → S}

local notation "E" => B × V
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IV" => 𝓘(ℝ,V)
namespace Patch
variable (C C' : Patch B V f) (u : SmoothSection B V f) (H : RealConnection B V f)
    {x : X} {y : B × V} {s : S}

def change (s : S) : V →L[ℝ] V :=
  (fderiv ℝ (C.K C') (C.c (u.map s))).comp (ContinuousLinearMap.inr ℝ B V)

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] [IsManifold IX ∞ X] [IsManifold IB ∞ S] in
theorem change_smooth (hs : u.map s ∈ C.c.source) (hs' : u.map s ∈ C'.c.source) :
    ContMDiffAt IB 𝓘(ℝ,V →L[ℝ] V) ∞ (C.change C' u) s := by
  have h := (C.transition_smooth C' hs hs').fderiv_right (m := ∞) (by simp)
  exact ((h.comp_contMDiffAt (C.forward_at hs)).comp s (u.smooth s)).clm_comp
    (contMDiffAt_const (c := ContinuousLinearMap.inr ℝ B V))

end Patch

variable (u : SmoothSection B V f) (H : RealConnection B V f)

def realCore : VectorBundleCore ℝ S V (Patch B V f) where
  baseSet C := u.map ⁻¹' C.c.source
  isOpen_baseSet C := C.c.open_source.preimage u.smooth.continuous
  indexAt s := (Patch.exists_patch (u.map s) H).choose
  mem_baseSet_at s := (Patch.exists_patch (u.map s) H).choose_spec
  coordChange C C' := C.change C' u
  coordChange_self C s hs a := by
    obtain ⟨v,rfl⟩ := (C.frame H hs).surjective a
    exact C.frame_change C H hs hs v
  coordChange_comp C C' C'' s hs a := by
    obtain ⟨v,rfl⟩ := (C.frame H hs.1.1).surjective a
    exact (congrArg (C'.change C'' u s) (C.frame_change C' H hs.1.1 hs.1.2 v)).trans
      ((C'.frame_change C'' H hs.1.2 hs.2 v).trans (C.frame_change C'' H hs.1.1 hs.2 v).symm)
  continuousOn_coordChange C C' s hs :=
    (C.change_smooth C' u hs.1 hs.2).continuousAt.continuousWithinAt

instance realCore_smooth : (realCore u H).IsContMDiff IB ∞ where
  contMDiffOn_coordChange C C' _ hs :=
    (C.change_smooth C' u hs.1 hs.2).contMDiffWithinAt

theorem realBundle_smooth : ContMDiffVectorBundle ∞ V (realCore u H).Fiber IB := inferInstance

def identify (s : S) : verticalSpace B V f (u.map s) ≃ₗ[ℝ] (realCore u H).Fiber s :=
  ((realCore u H).indexAt s).frame H ((realCore u H).mem_baseSet_at s)

theorem identify_patch (C : Patch B V f) {s : S} (hs : u.map s ∈ C.c.source)
    (a : verticalSpace B V f (u.map s)) :
    (realCore u H).localTriv C ⟨s,identify u H s a⟩ = (s,C.frame H hs a) :=
  Prod.ext rfl (((realCore u H).indexAt s).frame_change C H
    ((realCore u H).mem_baseSet_at s) hs a)

end NonlinearBKNMorphism.Linearization.RealChart
