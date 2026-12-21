import NonlinearBKNMorphism.Geometry.Linearization.RealVerticalBundle
import NonlinearBKNMorphism.Geometry.Linearization.RealTransport

/-!
The covariant derivative of an actual vertical field along a horizontal
section. Its trace in any chart is computed using any fiber connection.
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
variable (u : SmoothSection B V f) (H : RealConnection B V f)

variable (σ : ∀ s, verticalSpace B V f (u.map s)) {s : S}

/-- Differentiability of the germ in projection coordinates. -/
def VerticalDiffAt (s : S) : Prop :=
  ∀ C : Patch B V f, u.map s ∈ C.c.source → DifferentiableAt ℝ (C.components u σ) (C.d s)

namespace Patch

variable (C C' : Patch B V f)

def localDerivative (s : S) (v : B) :=
  pullback (localLift H C.coords) (localSection u C.coords) 0
    (fun _ => C.velocity s v) (C.components u σ) (C.d s)

omit [FiniteDimensional ℝ V] in
theorem localDerivative_change (hs : u.map s ∈ C.c.source) (hs' : u.map s ∈ C'.c.source)
    (hf : IsFlat u H) (hσ : VerticalDiffAt u σ s) (v : B)
    (A : B × V → V →L[ℝ] V →L[ℝ] V) :
    pullback (localLift H C'.coords) (localSection u C'.coords) A
      (fun _ => C'.velocity s v) (C'.components u σ) (C'.d s) =
        C.change C' u s (C.localDerivative u H σ s v) := by
  have hk : ContDiffAt ℝ 2 (C.K C') (C.d s,localSection u C.coords (C.d s)) := by
    rw [C.point u hs]
    exact (C.transition_smooth C' hs hs').of_le (by simp)
  have hd (R : Patch B V f) (hr : u.map s ∈ R.c.source) (a : B) :
      DifferentiableAt ℝ (lift (localLift H R.coords) (fun _ => a))
        (R.d s,localSection u R.coords (R.d s)) := by
    rw [R.point u hr]
    exact ((R.axis_smooth H (R.c.map_source hr) a).snd.differentiableAt (by simp))
  have e := pullback_transition hk (C.tau_diff C' u hs hs') (C.tau_at C' u hs)
    (C.tau_velocity C' u hs hs' v) (C.graph_change C' u hs hs')
    ((smooth_localSection (C.chart u hs)).differentiableAt two_ne_zero)
    (local_horizontal hf (C.chart u hs)) (local_horizontal hf (C'.chart u hs'))
    (C.lift_change C' u H hs hs' v) (hd C hs _) (hd C' hs' _) (hσ C hs) (hσ C' hs')
    (C.components_change C' u H σ hs hs') 0 A
  rw [C.point u hs] at e
  exact e

end Patch

/-- The connection takes its values in the kernel of df itself. -/
def derivative (s : S) (v : B) : verticalSpace B V f (u.map s) :=
  let b : V := ((realCore u H).indexAt s).localDerivative u H σ s v
  (identify u H s).symm b

/-- The chart reading of the global derivative is independent of both
the chart used to define it and the auxiliary fiber connection. -/
theorem derivative_read (hf : IsFlat u H) (hσ : VerticalDiffAt u σ s)
    (C : Patch B V f) (hs : u.map s ∈ C.c.source) (v : B)
    (A : B × V → V →L[ℝ] V →L[ℝ] V) :
    C.frame H hs (derivative u H σ s v) =
      pullback (localLift H C.coords) (localSection u C.coords) A
        (fun _ => C.velocity s v) (C.components u σ) (C.d s) := by
  let R := (realCore u H).indexAt s
  have hr : u.map s ∈ R.c.source := (realCore u H).mem_baseSet_at s
  rw [R.localDerivative_change u H σ C hr hs hf hσ]
  have e : R.change C u s (identify u H s (derivative u H σ s v)) =
      C.frame H hs (derivative u H σ s v) :=
    R.frame_change C H hr hs _
  exact e.symm.trans (congrArg (R.change C u s)
    ((R.frame H hr).apply_symm_apply (R.localDerivative u H σ s v)))

theorem derivative_unique (hf : IsFlat u H) (hσ : VerticalDiffAt u σ s) (v : B) :
    ∃! a : verticalSpace B V f (u.map s),
      ∀ (C : Patch B V f) (hs : u.map s ∈ C.c.source) A,
        C.frame H hs a = pullback (localLift H C.coords) (localSection u C.coords) A
          (fun _ => C.velocity s v) (C.components u σ) (C.d s) := by
  refine ⟨derivative u H σ s v,fun C hs => derivative_read u H σ hf hσ C hs v,?_⟩
  intro b hb
  obtain ⟨C,hC⟩ := Patch.exists_patch (u.map s) H
  exact (C.frame H hC).injective ((hb C hC 0).trans (derivative_read u H σ hf hσ C hC v 0).symm)

end NonlinearBKNMorphism.Linearization.RealChart
