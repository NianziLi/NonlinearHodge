import NonlinearBKNMorphism.Geometry.HarmonicMetric.FiberPotentialExtension
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernPullback

/-!
# A positive Chern representative along one prescribed fiber

The input can be any Kähler representative of the polarization class
on that fiber. No choice varying smoothly with the base point is used.
-/

noncomputable section
open Filter TopologicalSpace Set
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

variable {B E X S Y : Type}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {D : QuotientDbar P}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner

namespace VerticalDet

variable (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)
  (hD : RealizesDbar P D)

local notation "IM" => 𝓘(ℂ,B × E)
local notation "IR" => 𝓘(ℝ,B × E)

open Subfibrations Coupling.Global
open Graphs.Hamiltonian MetricChart
local notation "A" => B × E
local instance classFamilyDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

open Polarized.Potential Slices

variable [IsManifold 𝓘(ℂ,B × E) 1 X]


namespace FiberClass

local notation "F" s => Fiber C hC hD s
local notation "j" => inc C hC hD
local notation "δ" => Coupling.Global.D
variable (L : Bochner.Line.Atlas (B × E) X)

/-- Realize positivity on each fiber separately. -/
def Polarized : Prop :=
  ∀ s, ∃ ωs : TwoForm E (F s), Subfibrations.Hermitian (baseComplex E (F s)) ωs ∧
    ClosedTwo ωs ∧ ExactTwo (ωs - pullTwo E (j s) L.c₁)

/-- Positivity on the vertical tangent at one point. -/
def Positive (P : ComplexFiberBundleOver B E X S Y) (α : TwoForm A X) (x : X) : Prop :=
  ∀ v : B × E, δ A B P.f x v = 0 → v ≠ 0 → 0 < val α x ![v,Complex.I • v]

def OnFiber (P : ComplexFiberBundleOver B E X S Y) (α : TwoForm A X) (s : S) : Prop :=
  ∀ x, P.f x = s → Positive P α x

def scale (u : X → ℝ) (hu : ContMDiff 𝓘(ℝ,B × E) 𝓘(ℝ,ℝ) ∞ u) : Bochner.Line.Atlas (B × E) X where
  U := L.U
  opened := L.opened
  center := L.center
  g := L.g
  reg := L.reg
  diag := L.diag
  cocycle := L.cocycle
  h i y := L.h i y * Real.exp (-2 * Real.pi * u y)
  pos i y hy := mul_pos (L.pos i y hy) (Real.exp_pos _)
  smooth i y hy := by
    have h : ContDiff ℝ ∞ (fun t : ℝ => Real.exp (-2 * Real.pi * t)) :=
      (contDiff_const.mul contDiff_id).exp
    exact (L.smooth i y hy).mul ((h.contMDiff _).comp y (hu y))
  metric i l y hi hj := by rw [L.metric i l y hi hj]; ring


theorem evaluation (u : X → ℝ) (hu : ContMDiff IR 𝓘(ℝ,ℝ) ∞ u)
    (s : S) (x : F s) (a b : E) :
    val (pullTwo E (j s) (scale L u hu).c₁) x ![a,b] =
      val (pullTwo E (j s) L.c₁) x ![a,b] + val (ddc E (u ∘ j s)) x ![a,b] / 2 := by
  have h := inclusion_hol C hC hD s
  rw [← Bochner.Line.Atlas.c₁_pullback (j s) h,
    ← Bochner.Line.Atlas.c₁_pullback (j s) h]
  exact correct_curvature (Bochner.Line.Atlas.pullback (j s) h L) (u ∘ j s)
    (hu.comp (Slices.smooth C hC hD s)) x a b

omit [IsManifold IM 1 X] in
theorem vertical (s : S) {α : TwoForm A X}
    (h : ∀ (x : F s) (v : E), v ≠ 0 →
      0 < val (pullTwo E (j s) α) x ![v,Complex.I • v]) :
    OnFiber P α s := by
  intro x hx v hv hv'
  let z : (F s) := (⟨x,hx⟩ : {x : X // P.f x = s})
  obtain ⟨a,ha⟩ := tangent_onto C hC hD s z (⟨v,hv⟩ : verticalSpace B E P.f (j s z))
  have ht : δ E A (j s) z a = v := congrArg Subtype.val ha
  have hne : a ≠ 0 := by
    intro he
    exact hv' (ht.symm.trans (by rw [he,map_zero]))
  have hp := h z a hne
  rw [val_pull,Slices.complex C hC hD s,ht] at hp
  exact hp

theorem positive_at [CompactSpace Y] (h : Polarized C hC hD L) (s : S) :
    ∃ (u : X → ℝ) (hu : ContMDiff IR 𝓘(ℝ,ℝ) ∞ u),
      OnFiber P (scale L u hu).c₁ s := by
  obtain ⟨ωs,hωs,hc,he⟩ := h s
  have ht : TypeEleven (baseComplex E (F s)) (ωs - pullTwo E (j s) L.c₁) := by
    rw [← Bochner.Line.Atlas.c₁_pullback (j s) (inclusion_hol C hC hD s)]
    intro x a b
    simp only [Pi.sub_apply,ContinuousAlternatingMap.sub_apply,
      hωs.2.1 x a b,Bochner.Line.Atlas.type_c₁ _ x a b]
  obtain ⟨φ,hφ,hd⟩ := exact_two_ddc ωs hωs hc he ht
  obtain ⟨u,hu,he'⟩ := Slices.extend C hC hD s φ hφ
  refine ⟨u,hu,vertical C hC hD s ?_⟩
  intro x v hv
  rw [evaluation C hC hD L u hu,he',hd]
  change 0 < val (pullTwo E (j s) L.c₁) x ![v,Complex.I • v] +
    2 * (val ωs x ![v,Complex.I • v] - val (pullTwo E (j s) L.c₁) x ![v,Complex.I • v]) / 2
  linarith [show 0 < val ωs x ![v,Complex.I • v] from hωs.2.2 ⟨x,v⟩ hv]

end FiberClass
end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
