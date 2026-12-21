import NonlinearBKNMorphism.Geometry.Correspondence.AverageSeparation
import NonlinearBKNMorphism.Geometry.Correspondence.DenseTime
import NonlinearBKNMorphism.Geometry.Correspondence.SmoothApproximation
import NonlinearBKNMorphism.Geometry.Correspondence.OrbitPullEquation
import NonlinearBKNMorphism.Geometry.Correspondence.OrbitContinuity

/-!
# Approximation from a potential for the average

The real subgroup is dense in the averaging group. Along its complex
extension, the pullback has bounded coordinate integrals and its
antiholomorphic time derivative is exact. The separation argument
produces one sequence of global functions for every finite chart family.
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

set_option maxHeartbeats 1300000 in
theorem orbit_approximation {ι : Type*} [Fintype ι] (p : ι → X) (A : ι → Set E)
    (hA : ∀ i, IsCompact (A i)) (ha : ∀ i, A i ⊆ (chartAt E (p i)).target) :
    ∃ f : ℕ → X → ℂ, (∀ n, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (f n)) ∧
      ∀ i, Tendsto (fun n => ∫ z in A i,
        ‖barPart (fderiv ℝ (f n ∘ (chartAt E (p i)).symm) z) -
          inParameter α (chartAt E (p i)).symm z‖ ∂τ) atTop (𝓝 0) := by
  let _ : ∀ i, CompactSpace (A i) := fun i => isCompact_iff_compactSpace.mp (hA i)
  let S := exactSubmodule (Y := L.Y) p A ha
  let G (i : ι) (t : ℂ) := coordinatePull (Y := L.Y) α (flow L v t) (p i)
  let Q (i : ι) (k : T₀) := coordinatePull (Y := L.Y) α (L.act k.val) (p i)
  have hd : ∀ i t, ∀ x ∈ A i, ContDiffAt ℝ 1 (Function.uncurry (G i)) (t,x) :=
    fun i t _ hx => flow_coordinatePull_C1 L v α hp (p i) t (ha i hx)
  obtain ⟨B,_,hB⟩ := orbit_pull_finite L v α hs.continuous h p A hA ha
  have ht : ∀ t, ∃ w ∈ S, ∀ i (x : A i), w i x =
      (2 : ℝ)⁻¹ • (fderiv ℝ (fun s => G i s x.val) t 1 +
        Complex.I • fderiv ℝ (fun s => G i s x.val) t Complex.I) := by
    intro t
    obtain ⟨w,hw,he⟩ := exactSubmodule_mem (Y := L.Y) p A ha _
      (orbitCoefficient_smooth L v α hp t)
    exact ⟨w,hw,fun i x => (he i x).trans (orbit_pull_equation L v α hp (p i) t
      (ha i x.property))⟩
  obtain ⟨w,hw,he⟩ := exactSubmodule_mem (Y := L.Y) p A ha b hb
  refine smooth_approximation (Y := L.Y) (α := α) p A ha G hd ?_ ?_
  · intro i
    unfold G coordinatePull
    rw [show flow L v 0 = id from funext (flow_zero L v)]
    rfl
  exact average_separation τ A (flowHaar L v) S
    (L.G.timeInClosure v) (L.G.time_dense v) G Q hd ht ⟨B,hB⟩
    (fun i => orbit_continuous L v α hs (p i) (A i) (ha i))
    (fun _ _ _ => rfl)
    ⟨w,hw,fun i x a => (DFunLike.congr_fun (he i x) a).trans
      (hm (p i) x.val (ha i x.property) a)⟩

end NonlinearBKNMorphism.ProjectiveMonodromy
