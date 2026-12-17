import Mathlib.Geometry.Manifold.PartitionOfUnity
import ComplexFiberBundle.Geometry.PeriodMaps.ActualDirectImageMap
import ComplexFiberBundle.Geometry.ComplexBundles.UnderlyingRealManifold

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
open NonlinearHodge.PaperGeometry.Submersion
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {D Y : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedSpace ℝ D]
    [IsScalarTower ℝ ℂ D] [FiniteDimensional ℂ D]
    [TopologicalSpace Y] [ChartedSpace D Y] [IsManifold 𝓘(ℂ,D) ∞ Y]
    [CompactSpace Y] [T2Space Y]

omit [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) ∞ Y] [CompactSpace Y] [T2Space Y] in
private lemma smooth_of_ox {x : Y} {u : Y → ℂ} (h : u ∈ oxCoeff D Y x) :
    ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,ℂ) ∞ u x := by
  have hh : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ u y := h
  have hz : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ∞ u x := hh.self_of_nhds.of_le le_top
  obtain ⟨hc,hd⟩ := contMDiffAt_iff.mp hz
  exact contMDiffAt_iff.mpr ⟨hc, hd.restrict_scalars ℝ⟩

/-- Every class in the flabby presentation has local smooth lifts
after subtracting one global ambient function. Only differences of
the original local lifts are required to be holomorphic. -/
theorem smooth_split (p : Code (oxCoeff D Y) ⊤) :
    ∃ g : Y → ℂ, ∀ x : Y, ∃ v : Y → ℂ,
      (∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,ℂ) ∞ v y) ∧
      ∀ᶠ y in 𝓝 x, p.rep y - g - v ∈ oxCoeff D Y y := by
  classical
  let : FiniteDimensional ℝ D := FiniteDimensional.trans ℝ ℂ D
  let : IsManifold 𝓘(ℝ,D) ∞ Y := underlyingRealManifold
  choose b hb using fun x : Y => p.lift x (show x ∈ (⊤ : Opens Y) from mem_univ x)
  let U := fun x : Y => interior {y : Y | p.rep y - b x ∈ oxCoeff D Y y}
  have hU (x : Y) : U x ∈ 𝓝 x := isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (hb x))
  have hu (x y : Y) (h : y ∈ U x) : p.rep y - b x ∈ oxCoeff D Y y :=
    interior_subset (s := {z : Y | p.rep z - b x ∈ oxCoeff D Y z}) h
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,D)
    isClosed_univ U (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_of_mem_nhds (hU x)⟩)
  let g : Y → ℂ := fun y => ∑ᶠ i, ρ i y • b i y
  refine ⟨g,fun x => ⟨b x - g, ?_, ?_⟩⟩
  · have heq : b x - g = fun y => ∑ᶠ i, ρ i y • (b x - b i) y := by
      funext y
      rw [Pi.sub_apply, ← ρ.sum_finsupport_smul_eq_finsum y (fun i => b x - b i)]
      simp only [Pi.sub_apply,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,
        ρ.sum_finsupport y (mem_univ y),one_smul,ρ.sum_finsupport_smul_eq_finsum y b,g]
    rw [heq]
    filter_upwards [hU x] with y hy
    apply ρ.contMDiffAt_finsum (g := fun i => b x - b i)
    intro i hi
    apply smooth_of_ox
    have h := (oxCoeff D Y y).sub_mem (hu i y (hρ i hi)) (hu x y hy)
    rwa [sub_sub_sub_cancel_left] at h
  · filter_upwards [hb x] with y hy
    rwa [sub_sub_sub_cancel_right]

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
