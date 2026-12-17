import ComplexFiberBundle.Geometry.KahlerFibrations.LieFrameManifold
import ComplexFiberBundle.Geometry.Mabuchi.IdentityPolarizedAction
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedLieTransitions
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedAssociatedForward
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open private jointEvaluationAt from ComplexFiberBundle.Geometry.Mabuchi.IdentityPolarizedAction

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {ι : Type*} {L : LineAtlas n Y ι}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]

/-- The original action on the full group of polarized automorphisms. -/
abbrev fullAction (A : PolarizedAction L (complexFrame G)) :
    MulAction G.carrier Y where
  smul g y := (A.act g).e y
  one_smul := A.one
  mul_smul := A.mul

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]

section Action
local notation "Z" => Coord n

theorem fullActionRegular (A : PolarizedAction L (complexFrame G)) :
    ContMDiff ((𝓘(ℂ,G.model)).prod 𝓘(ℂ,Z)) 𝓘(ℂ,Z) ∞
      (fun t : G.carrier × Y => (A.act t.1).e t.2) := by
  have hm : IsManifold ((𝓘(ℂ,G.model)).prod 𝓘(ℂ,Z)) ⊤ (G.carrier × Y) := inferInstance
  let : ChartedSpace (G.model × Z) (G.carrier × Y) := prodChartedSpace G.model G.carrier Z Y
  let : IsManifold 𝓘(ℂ,G.model × Z) ⊤ (G.carrier × Y) := by
    rw [modelWithCornersSelf_prod]; exact hm
  rw [← modelWithCornersSelf_prod]
  intro x
  apply ContMDiffAt.of_le (n := ⊤) _ (by simp)
  apply analytic_of_hol_near
  apply Eventually.of_forall
  intro y
  let u := chartAt (G.model × Z) y
  have hy : y ∈ u.source := mem_chart_source _ _
  have du := (mdifferentiable_chart (I := 𝓘(ℂ,G.model × Z)) y).mdifferentiableAt_symm
    (u.map_source hy)
  have d₁ : MDifferentiableAt 𝓘(ℂ,G.model × Z) 𝓘(ℂ,G.model) Prod.fst (u.symm (u y)) := by
    rw [modelWithCornersSelf_prod]
    exact mdifferentiableAt_fst
  have d₂ : MDifferentiableAt 𝓘(ℂ,G.model × Z) 𝓘(ℂ,Z) Prod.snd (u.symm (u y)) := by
    rw [modelWithCornersSelf_prod]
    exact mdifferentiableAt_snd
  have h := jointEvaluationAt A (Prod.fst ∘ u.symm) (Prod.snd ∘ u.symm) (u y)
    (d₁.comp _ du) (d₂.comp _ du)
  apply (h.comp y ((mdifferentiable_chart (I := 𝓘(ℂ,G.model × Z)) y).mdifferentiableAt
    hy)).congr_of_eventuallyEq
  filter_upwards [u.open_source.mem_nhds hy] with z hz
  change (A.act z.1).e z.2 = (A.act (u.symm (u z)).1).e (u.symm (u z)).2
  rw [u.left_inv hz]

end Action
section Immersion
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction.Axes
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction.WeakReduction
open private mixedChain from ComplexFiberBundle.Geometry.KahlerFibrations.ReductionSplitting

variable {S P : ComplexManifold.{0}} {J K D R : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J] [LieGroup 𝓘(ℝ,K) ∞ J]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace R] [ChartedSpace D R]

/-- Vertical vectors exhaust the kernel of the projection. Thus injectivity
at the identity of the structure homomorphism implies the immersion
condition everywhere on the total space. -/
theorem reductionImmersion
    (π : PrincipalAtlas ℂ S.model G.model P.model S.carrier G.carrier P.carrier)
    (σ : PrincipalAtlas ℝ S.model K D S.carrier J R)
    (φ : J →* G.carrier) (hs : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,G.model) ∞ (fun k => φ k))
    (hi : Function.Injective (tangentD ℝ K G.model (fun k => φ k) 1))
    (inc : R → P.carrier) (h : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,P.model) ∞ inc)
    (hb : ∀ r, π.proj (inc r) = σ.proj r)
    (ha : ∀ r k, inc (σ.act (r,k)) = π.act (inc r,φ k))
    (r : R) : Function.Injective (tangentD ℝ D P.model inc r) := by
  intro u v huv
  have h0 : tangentD ℝ D P.model inc r (u-v) = 0 := by rw [map_sub,huv,sub_self]
  have hd := mixedChain (P := P) (Z := S)
    ((π.regularProj _).mdifferentiableAt (by simp)) ((h r).mdifferentiableAt (by simp)) (u-v)
  rw [h0,map_zero,show π.proj ∘ inc = σ.proj from funext hb] at hd
  obtain ⟨ξ,hξ⟩ := vertical σ r (u-v) hd.symm
  have h₁ := chain ((h _).mdifferentiableAt (by simp)) (orbitDiff σ r 1) ξ
  have h₂ := mixedChain (P := G) (Z := P) (orbitDiff π (inc r) _)
    ((hs 1).mdifferentiableAt (by simp)) ξ
  rw [σ.rightOne,show inc ∘ (fun k => σ.act (r,k)) =
      (fun k => π.act (inc r,k)) ∘ (fun k => φ k) from funext (ha r)] at h₁
  rw [map_one] at h₂
  have h₃ : tangentD ℝ D P.model inc r (orbit σ r ξ) =
      orbit π (inc r) (tangentD ℝ K G.model (fun k => φ k) 1 ξ) := h₁.trans h₂.symm
  rw [hξ,h0] at h₃
  have he : ξ = 0 := hi (orbit_injective π (inc r) (by
    rw [map_zero,map_zero]; exact h₃.symm))
  rw [he,map_zero] at hξ
  exact sub_eq_zero.mp hξ.symm

end Immersion
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
