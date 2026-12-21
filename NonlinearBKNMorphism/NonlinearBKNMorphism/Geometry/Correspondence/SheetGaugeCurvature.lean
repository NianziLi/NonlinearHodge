import NonlinearBKNMorphism.Geometry.Correspondence.SheetGaugeTransition
import NonlinearBKNMorphism.Geometry.Correspondence.GaugePartsTransition
import NonlinearBKNMorphism.Geometry.Correspondence.EquivariantLifts
import NonlinearBKNMorphism.Geometry.Correspondence.FrameConnection

/-!
# Global equivariant curvature on compact frames

The imaginary part transforms by the adjoint action, so its bracket
descends to a unique equivariant section. Pulling it back to any
base chart recovers the curvature of the compact gauge there.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u z
attribute [local instance] structureAction tensorAction realModel realTower realManifold
  sheetGaugeAction

open Filter Global

namespace SheetGauge

variable {K : KahlerBase.{u}} {L : ReductiveOfKahlerType K}
    {form : SuspendedMetric.Tensor L.Y}
    {H : PathCover K → L.G.Points ⧸ stabilizer L form}
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace L.G.Points] [ChartedSpace E L.G.Points]

local notation "G" => ReductiveGroup.Points (ReductiveOfKahlerType.G L)
local notation "K₀" => stabilizer L form
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "S" => ComplexManifold.carrier (KahlerBase.S K)

variable (d d' : SheetGauge L form H E)
    (eqv : ∀ γ : K.PiOne, ∀ p : PathCover K, H (γ • p) = L.ρ γ • H p) {s : K.S.carrier}

variable {Z : Type z} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [FiniteDimensional ℂ E] [LieGroup 𝓘(ℝ,E) ∞ L.G.Points]
    [LieGroup 𝓘(ℂ,E) ∞ L.G.Points] [T2Space L.G.Points]
    [TopologicalSpace (stabilizer L form)] [ChartedSpace Z (stabilizer L form)]
    [LieGroup 𝓘(ℝ,Z) ∞ (stabilizer L form)] [CompactSpace (stabilizer L form)]
    (hc : ∀ s : K.S.carrier, ∃ d : SheetGauge L form H E, s ∈ d.U)
    (hj : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ (stabilizer L form).subtype)
    (hi : Function.Injective (D Z E (stabilizer L form).subtype 1))
    (σ : Hamiltonian.CompactConjugation
      (LinearMap.range (D Z E (stabilizer L form).subtype 1).toLinearMap))

include hj in
theorem imaginary_change (hs : s ∈ d.U) (hs' : s ∈ d'.U) {k₀ : K₀}
    (hk : k₀ • d.sectionAt eqv s = d'.sectionAt eqv s) (a : B) :
    GaugeParts.ψAt B hi σ d'.g s a = adjoint Z k₀ (GaugeParts.ψAt B hi σ d.g s a) := by
  obtain ⟨γ,k,hsm,hk₀,he⟩ := d.transition_at d' eqv hj hs hs' hk
  have ht := GaugeParts.ψAt_transition (K₀).subtype hj hi σ
    ((d.smooth s hs).mdifferentiableAt (by simp)) ((d'.smooth s hs').mdifferentiableAt (by simp))
    (hsm.mdifferentiableAt (by simp)) (c := L.ρ γ) (he.mono fun _ h => h.2) a
  rw [hk₀,inv_inv] at ht
  exact ht

include hc hj in
theorem curvature_descends (a b : B) :
    ∃! ξ : Lifts K₀ (CompactFrames L form H eqv) Z,
      ∀ (d : SheetGauge L form H E) s, s ∈ d.U →
        ξ.val (d.sectionAt eqv s) =
          commutator K₀ (GaugeParts.ψAt B hi σ d.g s a) (GaugeParts.ψAt B hi σ d.g s b) := by
  refine (orbitReduction L form H eqv).descend_lifts
    (fun d : SheetGauge L form H E => d.U) (fun d => d.sectionAt eqv)
    (fun d s => commutator K₀ (GaugeParts.ψAt B hi σ d.g s a) (GaugeParts.ψAt B hi σ d.g s b))
    hc (fun d => d.section_projects eqv) ?_
  intro d d' s hs hs' k hk
  rw [d.imaginary_change d' eqv hj hi σ hs hs' hk,d.imaginary_change d' eqv hj hi σ hs hs' hk,
    adjoint_commutator]

def curvature (a b : B) : Lifts K₀ (CompactFrames L form H eqv) Z :=
  (curvature_descends eqv hc hj hi σ a b).exists.choose

theorem curvature_value (hs : s ∈ d.U) (a b : B) :
    (curvature eqv hc hj hi σ a b).val (d.sectionAt eqv s) =
      commutator K₀ (GaugeParts.ψAt B hi σ d.g s a) (GaugeParts.ψAt B hi σ d.g s b) :=
  (curvature_descends eqv hc hj hi σ a b).exists.choose_spec d s hs

section Coordinates

omit [FiniteDimensional ℝ Z] [LieGroup 𝓘(ℝ,E) ∞ L.G.Points]
    [LieGroup 𝓘(ℂ,E) ∞ L.G.Points] [T2Space L.G.Points]
    [LieGroup 𝓘(ℝ,Z) ∞ (stabilizer L form)] [CompactSpace (stabilizer L form)]

theorem imaginary_in_chart (r s : S) (hs : s ∈ (chartAt B r).source) (hu : s ∈ d.U) (a : B) :
    GaugeParts.ψ hi σ (d.representative r) (chartAt B r s) (D B B (chartAt B r) s a) =
      GaugeParts.ψAt B hi σ d.g s a := by
  let e := chartAt B r
  have hg : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,E) d.g (e.symm (e s)) := by
    rw [e.left_inv hs]
    exact (d.smooth s hu).mdifferentiableAt (by simp)
  have hw := (mdifferentiable_chart (I := 𝓘(ℝ,B)) r).symm.mdifferentiableAt (e.map_source hs)
  have h := GaugeParts.ψAt_comp hi σ hg hw (D B B (chartAt B r) s a)
  rw [ReductionData.LocalConnection.axis hs,(chartAt B r).left_inv hs] at h
  exact h

theorem compact_in_chart (r s : S) (hs : s ∈ (chartAt B r).source) (hu : s ∈ d.U) (a : B) :
    GaugeParts.M hi σ (d.representative r) (chartAt B r s) (D B B (chartAt B r) s a) =
      GaugeParts.MAt B hi σ d.g s a := by
  let e := chartAt B r
  have hg : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,E) d.g (e.symm (e s)) := by
    rw [e.left_inv hs]
    exact (d.smooth s hu).mdifferentiableAt (by simp)
  have hw := (mdifferentiable_chart (I := 𝓘(ℝ,B)) r).symm.mdifferentiableAt (e.map_source hs)
  have h := GaugeParts.MAt_comp hi σ hg hw (D B B (chartAt B r) s a)
  rw [ReductionData.LocalConnection.axis hs,(chartAt B r).left_inv hs] at h
  exact h

end Coordinates

variable [Nonempty L.Y.carrier]
    [ContMDiffSMul 𝓘(ℝ,E) 𝓘(ℝ,L.Y.model) ∞ L.G.Points L.Y.carrier]

theorem curvature_at (r s : S) (hs : s ∈ (d.patch r).base) (a b : B) :
    (curvature eqv hc hj hi σ a b).val (d.sectionAt eqv s) =
      FiberFrame.curvature (commutator K₀) (GaugeParts.M hi σ (d.representative r))
        (chartAt B r s) (D B B (chartAt B r) s a) (D B B (chartAt B r) s b) := by
  have hu := (d.patch_base.mp hs).2
  have hg := d.smooth_rep (r := r) (b := chartAt B r s) hs.2
  rw [d.curvature_value eqv hc hj hi σ hu,GaugeParts.curvature (K₀).subtype hj hi σ hg,
    d.imaginary_in_chart hi σ r s hs.1 hu,d.imaginary_in_chart hi σ r s hs.1 hu]

end SheetGauge
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
