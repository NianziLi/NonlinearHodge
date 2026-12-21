import NonlinearBKNMorphism.Geometry.Subfibrations.CalabiMetric
import NonlinearBKNMorphism.Geometry.Subfibrations.CalabiProper
import NonlinearBKNMorphism.Geometry.Subfibrations.CalabiComplete
import NonlinearBKNMorphism.Geometry.Subfibrations.CalabiCurvature

/-!
# Calabi's complete Kähler metric in Remark 5.2(iv)

Given a Hermitian holomorphic vector bundle with an upper Chern
curvature bound, an explicit radial potential gives a complete Kähler
form on the total space. The proof uses only the local holomorphic
frame descriptions of the Hermitian squared norm and curvature.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Calabi

open Filter Set
open scoped Manifold ContDiff Topology

variable {B D V S T : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace T] [ChartedSpace D T]

local notation "IB" => 𝓘(ℝ,B)
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,B × V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "JB" => 𝓘(ℂ,B)
local notation "JD" => 𝓘(ℂ,D)
local notation "JE" => 𝓘(ℂ,B × V)

set_option maxHeartbeats 850000

variable {p : T → S} {r : T → ℝ} {Ω : TwoForm B S} {c : ℝ}

namespace Bounded

variable [T2Space S] [FiniteDimensional ℂ B] (h : Bounded B D V p r Ω c)

include h

/-- The pair consisting of the projection and the squared norm is proper. -/
theorem proper : IsProperMap (fun x => (p x,r x)) := by
  have : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  let _ := ChartedSpace.locallyCompactSpace B S
  apply proper_of_frames (B := B) (V := V) p r h.hol.continuous h.smooth.continuous
  intro s
  obtain ⟨e,hs,_⟩ := h s
  exact ⟨e.base,e.total,e.M,hs,e.source,e.target,e.first,e.metric,
    fun x hx => (e.smooth x hx).continuousAt,e.positive⟩

theorem radial_proper : IsProperMap (fun x => (p x,(ρ ∘ r) x)) := by
  have : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  let _ := ChartedSpace.locallyCompactSpace B S
  exact proper_radius h.proper h.nonneg
    (fun _ hx => (ρ_smooth hx).continuousAt.continuousWithinAt) ρ_top

variable [T2Space T] [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,D) 1 T]

/-- Remark 5.2(iv), with the Kähler form written explicitly and
completeness taken for its intrinsic Riemannian length distance. -/
theorem complete (hg : IsCompleteKahler Ω) (hc : 0 ≤ c) :
    IsCompleteKahler (form D p r Ω c) := by
  have : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  have : FiniteDimensional ℝ D := FiniteDimensional.trans ℝ ℂ D
  have := ChartedSpace.locallyCompactSpace B S
  have := ChartedSpace.locallyCompactSpace D T
  have := complexAtlasSmooth B S
  have := complexAtlasSmooth D T
  have := realAtlasOfComplex B S
  have := realAtlasOfComplex D T
  obtain ⟨hclosed,g,hs⟩ := hg
  obtain ⟨hmetric,hl⟩ := h.kahler g hclosed hc
  exact ⟨hl,hmetric,complete_of_radius hmetric (continuous_complexJ D T) g
    (continuous_complexJ B S) (smooth_of_complex h.hol) h.pseudo h.radial_smooth
    h.radial_proper (fun z => (h.estimate g hc z.1 z.2).1) hs⟩

/-- Existence, with domination of the base form. -/
theorem exists_complete (hg : IsCompleteKahler Ω) (hc : 0 ≤ c) :
    ∃ α : TwoForm D T, IsCompleteKahler α ∧
      ∀ z, diagonal (complexJ D T) (pullTwo D p Ω) z ≤ diagonal (complexJ D T) α z := by
  refine ⟨form D p r Ω c,h.complete hg hc,?_⟩
  have := complexAtlasSmooth D T
  have := realAtlasOfComplex D T
  obtain ⟨_,g,_⟩ := hg
  intro z
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (h.estimate g hc z.1 z.2).1

end Bounded

/-- Chern curvature, evaluated directly as the negative antiholomorphic
derivative of the connection matrix in a holomorphic frame. -/
def chernPairing (M : B → V →L[ℂ] V) (x ξ : B) (v : V) : ℝ :=
  (inner ℂ (M x (-dbar (fun y => coefficient M y ξ v) x ξ)) v).re

omit [NormedSpace ℝ D] [IsScalarTower ℝ ℂ D] in
theorem Frame.upper_iff (e : Frame B D V p r) :
    e.Upper Ω c ↔
      ∀ s ∈ e.base.source, ∀ ξ : TangentSpace IB s, ∀ v : V,
        chernPairing e.M (e.base s) (mfderiv IB IB e.base s ξ) v ≤
          c * diagonal (complexJ B S) Ω ⟨s,ξ⟩ * radius e.M (e.base s,v) := by
  unfold Frame.Upper
  refine forall_congr' fun s => forall_congr' fun hs => forall_congr' fun ξ =>
    forall_congr' fun v => ?_
  have hx := e.base.map_source hs
  exact iff_of_eq <| congrArg (fun a : ℝ => a ≤ c * diagonal (complexJ B S) Ω ⟨s,ξ⟩ * radius e.M (e.base s,v)) <| curvature_eq e.M (e.base s) (e.smooth _ hx)
    ((e.base.open_target.eventually_mem hx).mono fun z hz => ⟨e.selfadjoint z hz,e.positive z hz⟩)
      (mfderiv IB IB e.base s ξ) v

/-- Calabi's theorem as used in Remark 5.2(iv). The only curvature input
is the upper bound in holomorphic frames above a cover of the base. -/
theorem complete_kahler_of_chern_upper [FiniteDimensional ℂ B] [FiniteDimensional ℂ D]
    [T2Space S] [T2Space T] [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,D) 1 T]
    (hg : IsCompleteKahler Ω) (hc : 0 ≤ c)
    (hf : ∀ s₀ : S, ∃ e : Frame B D V p r, s₀ ∈ e.base.source ∧
      ∀ s ∈ e.base.source, ∀ ξ : TangentSpace IB s, ∀ v : V,
        chernPairing e.M (e.base s) (mfderiv IB IB e.base s ξ) v ≤
          c * diagonal (complexJ B S) Ω ⟨s,ξ⟩ * radius e.M (e.base s,v)) :
    ∃ α : TwoForm D T, IsCompleteKahler α := by
  have h : Bounded B D V p r Ω c := by
    intro s
    obtain ⟨e,hs,he⟩ := hf s
    exact ⟨e,hs,e.upper_iff.mpr he⟩
  exact ⟨form D p r Ω c,h.complete hg hc⟩

end NonlinearBKNMorphism.Subfibrations.Calabi
