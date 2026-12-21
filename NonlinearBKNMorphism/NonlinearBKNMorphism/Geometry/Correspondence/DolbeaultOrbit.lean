import NonlinearBKNMorphism.Geometry.Correspondence.OrbitApproximation
import NonlinearBKNMorphism.Geometry.Correspondence.ComponentClosed

/-!
# Removing the average from the scalar Dolbeault equation

If the pullbacks along the compact real orbit have an exact average, then
the original locally exact form admits a global smooth primitive. The
normalization is performed on each connected component.
-/


noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open SuspendedMetric.Kahler MeasureTheory Filter Set Vanishing.Scalar Coupling.Global Bochner
open scoped Topology Manifold ContDiff

attribute [local instance] covectorReal covectorTower covectorManifold
  covectorMeasurable covectorBorel covectorSpace covectorBorelSpace flowBorelSpace flowBorel

universe u
variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K) (v : L.G.Lie)
local notation "E" => L.Y.model
local notation "X" => L.Y.carrier
local notation "T₀" => (L.G.flowClosure v : Type)
local notation "τ" => Module.Basis.addHaar (realReference E)

variable [CompactSpace L.Y.carrier] [CompactSpace (L.G.flowClosure v)]
    {g : SuspendedMetric.Tensor L.Y} (h : SuspendedMetric.Kahler L.Y g)
    (α : L.Y.carrier → L.Y.model →L[ℝ] ℂ)
    (hp : HasPotentials (Y := L.Y) α) (hs : ChartSmooth (Y := L.Y) α)
    (b : L.Y.carrier → ℂ) (hb : ContMDiff 𝓘(ℝ,L.Y.model) 𝓘(ℝ,ℂ) ∞ b)
    (hm : ∀ p x, x ∈ (chartAt L.Y.model p).target → ∀ w : L.Y.model,
      barPart (fderiv ℝ (b ∘ (chartAt L.Y.model p).symm) x) w =
        ∫ k : L.G.flowClosure v, coordinatePull (Y := L.Y) α (L.act k.val) p x w ∂flowHaar L v)

include h hp hs hb hm


theorem primitive_of_average :
    ∃ f : X → ℂ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ f ∧
      ∀ x, barPart (D E ℂ f x) = α x := by
  classical
  obtain ⟨u,hu⟩ := hp.cover
  let p (i : ↥u) := i.val.center
  let A (i : ↥u) := i.val.large
  obtain ⟨f,hf,he⟩ := orbit_approximation L v h α hp hs b hb hm p A
    (fun i => i.val.compact_large) (fun i => i.val.in_target)
  apply solve_by_approximation_components h u hu f hf
  intro d hd
  have H := he ⟨d,hd⟩
  unfold PotentialDisk.error
  simp only [one_smul]
  exact H

end NonlinearBKNMorphism.ProjectiveMonodromy
