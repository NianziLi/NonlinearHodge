import ComplexFiberBundle.Geometry.KahlerFibrations.CompactVelocity
import ComplexFiberBundle.Geometry.KahlerFibrations.FrameVelocity
import ComplexFiberBundle.Geometry.KahlerFibrations.TransitionLimit
import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseReductivity
import ComplexFiberBundle.Geometry.Mabuchi.SubgroupActionTopology

noncomputable section
open Set Filter Topology TopologicalSpace ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter
open NzLean.RelativelyKahlerFibrations.Lemma426
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
open ComplexFiberBundle.Geometry.Mabuchi.Orbit
namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace T]

local notation "Z" => Coord n

namespace AlbaneseMap
variable (a : AlbaneseMap n Y V T)
/-- All biholomorphisms acting trivially on the Albanese map. -/
def preservingGroup : Subgroup (Bihol n Y) where
  carrier := {f | ∀ y, a.val (f.e y) = a.val y}
  one_mem' _ := rfl
  mul_mem' := by
    intro f g hf hg y
    exact (hf (g.e y)).trans (hg y)
  inv_mem' := by
    intro f hf y
    exact (hf (f.e.symm y)).symm.trans (congrArg a.val (f.e.apply_symm_apply y))

/-- Recover the connected component definition in the compact-open subgroup. -/
theorem inKernel_iff (f : a.preservingGroup) :
    letI := actionTopology (evalGroup a.preservingGroup)
    a.InKernel f.val ↔ f ∈ connectedComponent (1 : a.preservingGroup) := by
  let := actionTopology (evalGroup a.preservingGroup)
  let j := actionMap (evalGroup a.preservingGroup)
  have he : IsInducing j := action_inducing _
  constructor
  · rintro ⟨S,hS,hs,h₁,hf⟩
    have hr : S ⊆ range j := by
      intro u hu
      obtain ⟨⟨g,rfl⟩,hg⟩ := hs hu
      exact ⟨⟨g,hg⟩,rfl⟩
    have hp : IsPreconnected (j ⁻¹' S) := by
      apply he.isPreconnected_image.mp
      rw [image_preimage_eq_of_subset hr]
      exact hS
    exact hp.subset_connectedComponent (show (1 : a.preservingGroup) ∈ j ⁻¹' S from h₁)
      (show f ∈ j ⁻¹' S from hf)
  · intro hf
    refine ⟨j '' connectedComponent (1 : a.preservingGroup),
      isPreconnected_connectedComponent.image j he.continuous.continuousOn,?_,
      ⟨1,mem_connectedComponent,rfl⟩,⟨f,hf,rfl⟩⟩
    rintro _ ⟨g,_,rfl⟩
    exact ⟨⟨g.val,rfl⟩,g.property⟩

variable [CompactSpace Y] [T2Space Y]

/-- The subgroup consists exactly of automorphisms joined to the
identity inside the group fixing the Albanese map. -/
def kernel : Subgroup (Bihol n Y) := by
  let := actionTopology (evalGroup a.preservingGroup)
  let : IsTopologicalGroup a.preservingGroup := action_topologicalGroup _
  let U := Subgroup.connectedComponentOfOne a.preservingGroup
  refine { carrier := {f | a.InKernel f}
           one_mem' := (a.inKernel_iff 1).mpr U.one_mem
           mul_mem' := ?_
           inv_mem' := ?_ }
  · intro f g hf hg
    let u : a.preservingGroup := ⟨f,a.preserves hf⟩
    let v : a.preservingGroup := ⟨g,a.preserves hg⟩
    exact (a.inKernel_iff (u*v)).mpr
      (U.mul_mem ((a.inKernel_iff u).mp hf) ((a.inKernel_iff v).mp hg))
  · intro f hf
    let u : a.preservingGroup := ⟨f,a.preserves hf⟩
    exact (a.inKernel_iff u⁻¹).mpr (U.inv_mem ((a.inKernel_iff u).mp hf))

theorem mem_kernel {f : Bihol n Y} : f ∈ a.kernel ↔ a.InKernel f := Iff.rfl

end AlbaneseMap
end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
