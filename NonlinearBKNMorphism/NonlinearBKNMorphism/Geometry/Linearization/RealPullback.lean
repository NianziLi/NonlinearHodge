import NonlinearBKNMorphism.Geometry.Linearization.RealCurvature
import NonlinearBKNMorphism.Geometry.Linearization.RealLaws

/-!
The real linearization theorem on a smooth submersion. The coordinates
are obtained from the projection and its right inverse. On a horizontal
section, every auxiliary connection computes the same global derivative.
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

/-- The complete connection laws on the pullback of the actual kernel.
No flatness hypothesis on the ambient connection is required. -/
def ConnectionLaws : Prop :=
  (∀ (σ : ∀ s, verticalSpace B V f (u.map s)) s, IsLinearMap ℝ (derivative u H σ s)) ∧
  (∀ (σ ρ : ∀ s, verticalSpace B V f (u.map s)) s,
    VerticalDiffAt u σ s → VerticalDiffAt u ρ s → ∀ v,
      derivative u H (σ + ρ) s v = derivative u H σ s v + derivative u H ρ s v) ∧
  (∀ (σ : ∀ s, verticalSpace B V f (u.map s)) s (g : S → ℝ),
    MDifferentiableAt IB 𝓘(ℝ,ℝ) g s → VerticalDiffAt u σ s → ∀ v,
      derivative u H (fun p => g p • σ p) s v =
        g s • derivative u H σ s v + D B ℝ g s v • σ s) ∧
  ∀ (σ : ∀ s, verticalSpace B V f (u.map s)) s, VerticalDiffAt u σ s →
    ∀ (C : Patch B V f) (hs : u.map s ∈ C.c.source) v A,
      C.frame H hs (derivative u H σ s v) =
        pullback (localLift H C.coords) (localSection u C.coords) A
          (fun _ => C.velocity s v) (C.components u σ) (C.d s)

theorem connection_laws (hf : IsFlat u H) : ConnectionLaws u H :=
  ⟨derivative_linear u H, fun σ ρ _ => derivative_add u H σ ρ,
    fun σ _ => derivative_smul u H σ, fun σ _ => derivative_read u H σ hf⟩

/-- Proposition 2.38. The coefficient of the curvature is the negative
vertical linearization of the curvature of the original lift. -/
theorem real_pullback (hf : IsFlat u H) :
    ContMDiffVectorBundle ∞ V (realCore u H).Fiber IB ∧
    (∀ (C : Patch B V f) s (hs : u.map s ∈ C.c.source)
        (a : verticalSpace B V f (u.map s)),
      (realCore u H).localTriv C ⟨s,identify u H s a⟩ = (s,C.frame H hs a)) ∧
    ConnectionLaws u H ∧
    ∀ (C : Patch B V f) s, u.map s ∈ C.c.source →
      let t := C.d s
      let Γ := localLift H C.coords
      let U := localSection u C.coords
      ∀ (v w : B → B) (W : B → V), ContDiffAt ℝ 2 v t → ContDiffAt ℝ 2 w t →
        ContDiffAt ℝ 2 W t →
        (∀ (A A' : B × V → V →L[ℝ] V →L[ℝ] V),
          pullback Γ U A v W t = pullback Γ U A' v W t) ∧
        curvature Γ v w (t,U t) = 0 ∧
        (∀ A, pullbackCurvature Γ U A v w W t = -linearize (curvature Γ v w) U t (W t)) ∧
        (Flat H → ∀ A, pullbackCurvature Γ U A v w W t = 0) :=
  ⟨realBundle_smooth u H, fun C _ => identify_patch u H C,
    connection_laws u H hf, fun C _ hs _ _ _ => C.linearized_curvature u H hf hs⟩

end NonlinearBKNMorphism.Linearization.RealChart
