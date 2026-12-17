import ComplexFiberBundle.Geometry.KahlerFibrations.CscKLocalTransport
import ComplexFiberBundle.Geometry.KahlerFibrations.CscKReconstructedForms

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}


variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]

open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

variable [BorelSpace Y] {ι : Type*} {H : LineAtlas n Y ι}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {B : Type*} [TopologicalSpace B] [ChartedSpace E B]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- Smooth dependence up to both endpoints, in parameter charts.
The ambient extensions of the real coefficients need not satisfy any
equations or any change-of-coordinates constraints off the interval. -/
def SmoothFormFamily (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E B] (η : B → ℝ → Forms n Y) : Prop :=
  ∀ b : B, ∃ (D : Set (E × ℝ)) (ρ : E → ℝ → Forms n Y),
    IsOpen D ∧ (chartAt E b).target ×ˢ Icc (0:ℝ) 1 ⊆ D ∧
    (∀ x ∈ (chartAt E b).target, ∀ t ∈ Icc (0:ℝ) 1, ρ x t = η ((chartAt E b).symm x) t) ∧
    ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun q : (E × ℝ) × Coord n => ρ q.1.1 q.1.2 c q.2) (D ×ˢ c.dom)

/-- Smooth polarized transport along a family of cscK forms on a compact
complex manifold. The velocity is the right-translated velocity of the
biholomorphic family. Its membership in i Lie(K) is expressed by a real
infinitesimal polarized isometry in every time slice. -/
theorem smoothCscKTransport (η : B → ℝ → Forms n Y)
    (hs : SmoothFormFamily E η)
    (ho : ∀ b t, t ∈ Icc (0:ℝ) 1 → Kahler (η b t))
    (hH : ∀ b t, t ∈ Icc (0:ℝ) 1 → InChernClass H (η b t))
    (hc : ∀ b t, t ∈ Icc (0:ℝ) 1 → ∃ S : ℝ,
      ∀ c, ∀ x ∈ c.dom, scalar (η b t c) x = S) :
    ∃ (V : B → ℝ → Patch n Y → Coord n → Coord n) (a : B → ℝ → Bihol n Y),
      (∀ b : B, SmoothIsotopy (chartAt E b).target
        (V ∘ (chartAt E b).symm) (a ∘ (chartAt E b).symm)) ∧
      (∀ b, TransportAt H (η b) (V b) (a b)) ∧
      (∀ b, ∀ y, (a b 0).e y = y) := by
  apply glue_manifold η ho (fun {_} h u v hu hv he => gradient_unique h u v hu hv he)
  intro b
  let U := (chartAt E b).target
  let p := (chartAt E b).symm
  have h0 : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  obtain ⟨D,ρ,hd,hi,he,hr⟩ := hs b
  have hρ (x) (t) (h : (x,t) ∈ U ×ˢ Icc (0:ℝ) 1) : Kahler (ρ x t) :=
    (he x h.1 t h.2).symm ▸ ho (p x) t h.2
  have hρ' (x) (t) (h : (x,t) ∈ U ×ˢ Icc (0:ℝ) 1) : InChernClass H (ρ x t) :=
    (he x h.1 t h.2).symm ▸ hH (p x) t h.2
  obtain ⟨D',σ,hd',hi',he',hs',hσ⟩ := extend_polarized_forms hd hi
    (ho b 0 h0) (hH b 0 h0) hρ hρ' hr
  have hf (x) (hx : x ∈ U) (t) (ht : t ∈ Icc (0:ℝ) 1) : σ x t = η (p x) t :=
    (he' x t ⟨hx,ht⟩).trans (he x hx t ht)
  have hh (x) (hx : x ∈ U) (t) (ht : t ∈ Icc (0:ℝ) 1) : InChernClass H (σ x t) :=
    (hf x hx t ht).symm ▸ hH (p x) t ht
  have hsc (x) (hx : x ∈ U) (t) (ht : t ∈ Icc (0:ℝ) 1) :
      ∃ S : ℝ, ∀ c, ∀ y ∈ c.dom, scalar (σ x t c) y = S := by
    rw [hf x hx t ht]
    exact hc (p x) t ht
  obtain ⟨V,a,h⟩ := local_transport (chartAt E b).open_target hd' hi' hs' hσ hh hsc
  exact ⟨V,a,h.congr hf⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
