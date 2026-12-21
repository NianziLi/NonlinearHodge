import NonlinearBKNMorphism.Geometry.Correspondence.MatrixLieGroup

/-!
# The matrix point group in any universe

The analytic atlas of the matrix group has a small model. Replacing
its coordinates by a linearly isometric copy in a larger universe
makes it usable on suspensions over an arbitrary base. The underlying
group, topology and the two matrix blocks stay unchanged.
-/

noncomputable section
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup.MatrixModel

open scoped Manifold ContDiff Topology
open NonlinearBKNMorphism.Subfibrations

universe u
variable (G : ReductiveGroup)

abbrev Model (G : ReductiveGroup) := ULift.{u} G.Lie

@[instance_reducible]
def topology : TopologicalSpace G.Points := inferInstanceAs (TopologicalSpace G.MatrixCarrier)

attribute [local instance] topology


def lower : (Model.{u} G) ≃L[ℂ] G.Lie := ContinuousLinearEquiv.ulift

def chart (x : G.Points) : OpenPartialHomeomorph G.Points (Model.{u} G) :=
  (G.matrixChart x).trans (lower G).symm.toHomeomorph.toOpenPartialHomeomorph

theorem chart_mem (x : G.Points) : x ∈ (chart.{u} G x).source :=
  ⟨G.matrixChart_mem x,Set.mem_univ _⟩

@[instance_reducible]
def atlas : ChartedSpace (Model.{u} G) G.Points where
  atlas := Set.range (chart G)
  chartAt := chart G
  mem_chart_source := chart_mem.{u} G
  chart_mem_atlas _ := Set.mem_range_self _

attribute [local instance] atlas

theorem differentiable_back (g : G.Points) :
    Differentiable ℂ (G.coord ∘ (chart.{u} G g).symm) :=
  (G.embed_chart_back g).comp (lower G).differentiable

theorem liftedManifold : IsManifold 𝓘(ℂ,Model.{u} G) ∞ G.Points := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ z hz
  have h : (chart G x).symm z ∈ (G.matrixChart y).source := hz.1.2.1
  have ha := G.chart_analyticAt y (p := (chart G x).symm) h (differentiable_back G x)
  exact (((lower G).symm.contDiff.contDiffAt).comp z ha.contDiffAt).contDiffWithinAt

attribute [local instance] liftedManifold

def down (x : G.Points) : G.MatrixCarrier := x
def up (x : G.MatrixCarrier) : G.Points := x

theorem down_holomorphic : MDifferentiable 𝓘(ℂ,Model.{u} G) 𝓘(ℂ,G.Lie) (down G) := by
  intro x
  refine ⟨continuousAt_id.continuousWithinAt,?_⟩
  have he : (chart.{u} G x).symm (chart G x x) ∈ (G.matrixChart x).source := by
    rw [(chart G x).left_inv (chart_mem G x)]
    exact G.matrixChart_mem x
  exact (G.chart_differentiableAt x (p := (chart G x).symm) he
    (differentiable_back G x _)).differentiableWithinAt

theorem up_holomorphic : MDifferentiable 𝓘(ℂ,G.Lie) 𝓘(ℂ,Model.{u} G) (up G) := by
  intro x
  refine ⟨continuousAt_id.continuousWithinAt,?_⟩
  have he : (G.matrixChart x).symm (G.matrixChart x x) ∈ (G.matrixChart x).source := by
    rw [(G.matrixChart x).left_inv (G.matrixChart_mem x)]
    exact G.matrixChart_mem x
  have hd := G.chart_differentiableAt x he (G.embed_chart_back x _)
  exact ((lower G).symm.differentiableAt.comp _ hd).differentiableWithinAt

theorem coordinates : MDifferentiable 𝓘(ℂ,Model.{u} G) 𝓘(ℂ,Slot G.n → ℂ) G.coord := by
  intro x
  refine ⟨G.embedding.continuous.continuousAt.continuousWithinAt,?_⟩
  exact (differentiable_back.{u} G x (chart G x x)).differentiableWithinAt

theorem complexLie : LieGroup 𝓘(ℂ,Model.{u} G) ∞ G.Points := by
  have h := G.matrixLieGroupComplex
  have hu := holomorphic_smooth (up_holomorphic.{u} G)
  have hd := holomorphic_smooth (down_holomorphic.{u} G)
  exact {
    toIsManifold := liftedManifold G
    contMDiff_mul := hu.comp (h.contMDiff_mul.comp (hd.prodMap hd))
    contMDiff_inv := hu.comp (h.contMDiff_inv.comp hd) }

theorem realLie : LieGroup 𝓘(ℝ,Model.{u} G) ∞ G.Points := by
  have h := G.matrixLieGroupReal
  have hu := smooth_of_complex (holomorphic_smooth (up_holomorphic.{u} G))
  have hd := smooth_of_complex (holomorphic_smooth (down_holomorphic.{u} G))
  exact {
    toIsManifold := realAtlasOfComplex _ _
    contMDiff_mul := hu.comp (h.contMDiff_mul.comp (hd.prodMap hd))
    contMDiff_inv := hu.comp (h.contMDiff_inv.comp hd) }

theorem sigmaCompact : SigmaCompactSpace G.Points := G.matrixSigmaCompact
end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup.MatrixModel
