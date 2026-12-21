import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorAtlas
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# The smooth real total space of a complex vector bundle

The underlying real bundle core has the same total-space topology and
the same trivializations. We record the preferred total charts directly
in terms of the original complex changes of frame.
-/

noncomputable section

open Filter Bundle
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.ClassicalBundles.Vector

namespace Atlas

set_option maxHeartbeats 450000

variable {B S V ι : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace S] [ChartedSpace B S]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : Atlas B S V ι) {s : S} {i j : ι}

variable [rV : NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

/-- Restrict the scalars of the transition maps. -/
def realBundle : VectorBundleCore ℝ S V ι where
  baseSet := A.baseSet
  isOpen_baseSet := A.isOpen_baseSet
  indexAt := A.indexAt
  mem_baseSet_at := A.mem_baseSet_at
  coordChange i j x := (A.coordChange i j x).restrictScalars ℝ
  continuousOn_coordChange i j :=
    (ContinuousLinearMap.isEmbedding_restrictScalars ℝ).continuous.comp_continuousOn
      (A.continuousOn_coordChange i j)
  coordChange_self := A.coordChange_self
  coordChange_comp := A.coordChange_comp

theorem underlying_bundle :
    A.realBundle.toFiberBundleCore = A.toVectorBundleCore.toFiberBundleCore := rfl

instance realBundle_smooth : A.realBundle.IsContMDiff 𝓘(ℝ,B) ∞ where
  contMDiffOn_coordChange i j := by
    have hr : NormedSpace.restrictScalars ℝ ℂ V = rV := by
      apply NormedSpace.ext
      funext t y
      exact IsScalarTower.algebraMap_smul ℂ t y
    subst rV
    let L : (V →L[ℂ] V) →L[ℝ] (V →L[ℝ] V) :=
      (ContinuousLinearMap.restrictScalarsIsometry ℂ V V ℝ ℝ).toContinuousLinearMap
    exact (contMDiff_iff_contDiff.mpr L.contDiff).comp_contMDiffOn (A.smooth i j)

/-- Total space with the actual topology of the vector bundle core. -/
abbrev Total := A.realBundle.TotalSpace

def point (s : S) (v : V) : A.Total := ⟨s,v⟩

def proj : A.Total → S := A.realBundle.proj

theorem proj_point (s : S) (v : V) : A.proj (A.point s v) = s := rfl

instance totalCharts : ChartedSpace (B × V) A.Total :=
  inferInstanceAs (ChartedSpace (ModelProd B V) A.Total)

theorem chart_point (s t : S) (v w : V) :
    chartAt (B × V) (A.point s v) (A.point t w) =
      (chartAt B s t,A.frame (A.indexAt s) t w) := by
  change chartAt (ModelProd B V) (A.point s v) (A.point t w) = _
  rw [FiberBundle.chartedSpace_chartAt]
  rfl

theorem chart_center (s : S) (v w : V) :
    chartAt (B × V) (A.point s v) (A.point s w) = (chartAt B s s,w) := by
  rw [A.chart_point,A.frame_preferred]

theorem chart_proj (s : S) (v : V) (q : B × V)
    (hq : q ∈ (chartAt (B × V) (A.point s v)).target) :
    A.proj ((chartAt (B × V) (A.point s v)).symm q) = (chartAt B s).symm q.1 :=
  FiberBundle.chartedSpace_chartAt_symm_fst _ _ hq

variable [IsManifold 𝓘(ℝ,B) ∞ S]

instance totalManifold : IsManifold 𝓘(ℝ,B × V) ∞ A.Total := by
  rw [modelWithCornersSelf_prod]
  exact inferInstanceAs (IsManifold (𝓘(ℝ,B).prod 𝓘(ℝ,V)) ∞ A.Total)

end Atlas
end NonlinearBKNMorphism.ClassicalBundles.Vector
