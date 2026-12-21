import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Lie groups from extendable subgroup charts

Suppose the charts of the subgroup have smooth extensions to the ambient
manifold. A continuous map into the subgroup is smooth whenever its ambient
map is smooth. Applying this to multiplication and inversion gives the Lie
group structure with the specified charts.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Associated

open Filter
open scoped Manifold Topology ContDiff

variable {K G Z E : Type*}
    [TopologicalSpace K] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ChartedSpace Z K]
    [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ,Z) ∞ K]

local notation "IK" => 𝓘(ℝ,Z)
local notation "IG" => 𝓘(ℝ,E)

theorem contMDiffAt_of_chart_extension
    {S B : Type*} [TopologicalSpace S] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [ChartedSpace B S] {f : S → K} {x : S} (j : K → G)
    (r : ∀ g : K, ∃ F : G → Z, ContMDiffAt IG IK ∞ F (j g) ∧
      ∀ᶠ k in 𝓝 g, chartAt Z g k = F (j k))
    (hc : ContinuousAt f x) (h : ContMDiffAt 𝓘(ℝ,B) IG ∞ (j ∘ f) x) :
    ContMDiffAt 𝓘(ℝ,B) IK ∞ f x := by
  let e := chartAt Z (f x)
  obtain ⟨F,hF,he⟩ := r (f x)
  have hd : ContMDiffAt 𝓘(ℝ,B) IK ∞ (e ∘ f) x :=
    (hF.comp x h).congr_of_eventuallyEq (hc.eventually he)
  have hm : f x ∈ e.source := mem_chart_source _ _
  have hi : ContMDiffAt IK IK ∞ e.symm (e (f x)) :=
    (contMDiffOn_chart_symm (I := IK) (n := ∞) (x := f x)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hm))
  apply (hi.comp x hd).congr_of_eventuallyEq
  exact (hc.eventually (e.open_source.eventually_mem hm)).mono fun _ hy => (e.left_inv hy).symm

variable [Group K] [IsTopologicalGroup K] [Group G] [LieGroup 𝓘(ℝ,E) ∞ G]

theorem lieGroup_of_chart_extension (j : K →* G) (h : ContMDiff IK IG ∞ j)
    (r : ∀ g : K, ∃ F : G → Z, ContMDiffAt IG IK ∞ F (j g) ∧
      ∀ᶠ k in 𝓝 g, chartAt Z g k = F (j k)) : LieGroup IK ∞ K := by
  refine {
    toIsManifold := inferInstance
    contMDiff_mul := ?_
    contMDiff_inv := ?_ }
  · intro p
    rw [← modelWithCornersSelf_prod]
    let : ChartedSpace (Z × Z) (K × K) := prodChartedSpace Z K Z K
    apply contMDiffAt_of_chart_extension j r continuous_mul.continuousAt
    rw [modelWithCornersSelf_prod]
    have he : j ∘ (fun p : K × K => p.1 * p.2) =
        (j ∘ Prod.fst) * (j ∘ Prod.snd) := funext fun p => map_mul j p.1 p.2
    rw [he]
    exact ((h.comp contMDiff_fst).mul (h.comp contMDiff_snd)) p
  · intro k
    apply contMDiffAt_of_chart_extension j r continuous_inv.continuousAt
    have he : j ∘ (fun a : K => a⁻¹) = (fun a : G => a⁻¹) ∘ j := funext (map_inv j)
    rw [he]
    exact (LieGroup.contMDiff_inv.comp h) k

end NonlinearBKNMorphism.Coupling.Associated
