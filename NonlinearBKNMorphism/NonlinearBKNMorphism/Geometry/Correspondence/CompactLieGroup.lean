import NonlinearBKNMorphism.Geometry.Correspondence.CompactAtlas
import NonlinearBKNMorphism.Geometry.Correspondence.MatrixModel
import NonlinearBKNMorphism.Geometry.Correspondence.SubgroupLieGroup

/-!
# The compact real form as a Lie subgroup

The compact charts extend smoothly by projecting the logarithmic
coordinates of the ambient matrix group. The inverse charts extend
by the ambient exponential. This identifies the induced analytic
subgroup structure, including its smooth inclusion.
-/

noncomputable section
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup.CompactAtlas

open NonlinearBKNMorphism.Coupling.Associated
open NonlinearBKNMorphism.Subfibrations
open Filter Set
open scoped Topology Manifold ContDiff

variable (G : ReductiveGroup) (K : Subgroup G.Points)

local notation "Z" => compactLie G K
local notation "IZ" => 𝓘(ℝ,Z)
local notation "IG" => 𝓘(ℝ,G.Lie)

attribute [local instance] subgroupTopology
local instance topologyGroup : IsTopologicalGroup K := G.subgroup_topologicalGroup K

def inclusion : K →* G.MatrixCarrier := K.subtype

def extension (x : K) : G.MatrixCarrier → Z :=
  proj G K ∘ G.matrixChart (inclusion G K x)

variable (hk : G.CompactRealForm K)

theorem chart_extension (x y : K) :
    chart G K hk x y = extension G K x (inclusion G K y) := rfl

theorem extension_smooth {x y : K} (h : y ∈ (chart G K hk x).source) :
    ContMDiffAt IG IZ ∞ (extension G K x) (inclusion G K y) := by
  let _ := G.matrixLieGroupReal
  let a := inclusion G K x
  have hm : inclusion G K y ∈ (G.matrixChart a).source :=
    ⟨mem_univ _,h.2.1,h.2.2.1⟩
  have hs : ContMDiffAt IG IG ∞ (G.matrixChart a) (inclusion G K y) :=
    (contMDiffOn_chart (I := IG) (n := ∞) (x := a)).contMDiffAt
      ((G.matrixChart a).open_source.mem_nhds hm)
  exact (proj G K).contDiff.contMDiff.contMDiffAt.comp _ hs

theorem back_smooth (x : K) :
    ContMDiff IZ IG ∞ (inclusion G K ∘ (chart G K hk x).symm) := by
  let _ := G.matrixLieGroupReal
  have ha : ContMDiff IZ IG ∞ (fun _ : Z => inclusion G K x) := contMDiff_const
  have he : ContMDiff IG IG ∞ G.matrixExp :=
    smooth_of_complex (holomorphic_smooth G.matrixExp_holomorphic)
  exact ha.mul (he.comp (G.compactLie K).subtypeL.contDiff.contMDiff)

theorem smooth_atlas : letI := atlas G K hk
    IsManifold IZ ∞ K := by
  let _ := atlas G K hk
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ z hz
  have h : (chart G K hk x).symm z ∈ (chart G K hk y).source := hz.1.2
  have hs := (extension_smooth G K hk h).comp z ((back_smooth G K hk x) z)
  exact (contMDiffAt_iff_contDiffAt.mp hs).contDiffWithinAt

theorem inclusion_smooth : letI := atlas G K hk
    ContMDiff IZ IG ∞ (inclusion G K) := by
  let _ := atlas G K hk
  let _ := smooth_atlas G K hk
  intro x
  let e := chart G K hk x
  have hs : ContMDiffAt IZ IZ ∞ e x :=
    (contMDiffOn_chart (I := IZ) (n := ∞) (x := x)).contMDiffAt
      (e.open_source.mem_nhds (chart_mem G K hk x))
  apply (((back_smooth G K hk x) (e x)).comp x hs).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem (chart_mem G K hk x)] with y hy
  exact congrArg (inclusion G K) (e.left_inv hy).symm

theorem lieGroup : letI := atlas G K hk
    LieGroup IZ ∞ K := by
  let _ := atlas G K hk
  let _ := smooth_atlas G K hk
  let _ := G.matrixLieGroupReal
  apply lieGroup_of_chart_extension (inclusion G K) (inclusion_smooth G K hk)
  intro x
  exact ⟨extension G K x,extension_smooth G K hk (chart_mem G K hk x),
    Eventually.of_forall (chart_extension G K hk x)⟩

attribute [local instance] MatrixModel.topology MatrixModel.atlas
universe u

theorem inclusion_lift : letI := atlas G K hk
    ContMDiff IZ 𝓘(ℝ,MatrixModel.Model.{u} G) ∞ (fun k : K => k.val) := by
  let _ := atlas G K hk
  let _ := MatrixModel.liftedManifold.{u} G
  exact (smooth_of_complex (holomorphic_smooth (MatrixModel.up_holomorphic.{u} G))).comp
    (inclusion_smooth G K hk)

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup.CompactAtlas
