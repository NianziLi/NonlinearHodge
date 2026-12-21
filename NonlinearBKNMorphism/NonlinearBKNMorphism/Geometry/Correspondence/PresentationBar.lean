import NonlinearBKNMorphism.Geometry.Correspondence.GroupKoszulMalgrange
import NonlinearBKNMorphism.Geometry.Correspondence.PresentationLog
import NonlinearBKNMorphism.Geometry.Correspondence.PresentationBracket

/-!
# The group-valued Dolbeault system for an analytic presentation

Transport the coefficient through the inverse Lie algebra isomorphism,
solve in the matrix group, then return through the given presentation.
-/

noncomputable section
open Filter Set NonlinearHodge.PaperGeometry
open NonlinearBKNMorphism.Dolbeault NonlinearBKNMorphism.Subfibrations
open scoped Topology ContDiff Manifold
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

attribute [local instance] MatrixModel.topology MatrixModel.atlas MatrixModel.liftedManifold

namespace AnalyticPresentation

local instance (Y : ComplexManifold.{0}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance (Y : ComplexManifold.{0}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model

variable {R : ReductiveGroup} (p : R.AnalyticPresentation)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {x : E}

local notation "𝓔" => 𝓘(ℝ,E)
local notation "𝓗" => 𝓘(ℝ,p.G.model)
local notation "C" => chartAt p.G.model (1 : p.G.carrier)

open NzLean.NonlinearHarmonicMetrics.Lemma54
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.ClassicalBundles.Principal

variable {A : E → E → p.G.model}

theorem to_lieFlatAt (h : GroupFlatAt (algebraBracket (unitProduct p.G)) A x) :
    R.LieFlatAt (fun z u => p.lieEquiv.symm (A z u)) x := by
  have hc := h.map p.lieEquiv.symm.toContinuousLinearMap (bracket R.expFrame)
    p.lieEquiv_symm_bracket
  exact ⟨hc.smooth,hc.add,hc.smul,hc.flat⟩

/-- A normalized right logarithmic primitive in the presented Lie group. -/
theorem solved_at [FiniteDimensional ℂ E]
    (h : ∀ᶠ y in 𝓝 x, GroupFlatAt (algebraBracket (unitProduct p.G)) A y) :
    ∃ (g : E → p.G.carrier) (V : Set E), g x = 1 ∧ IsOpen V ∧ x ∈ V ∧
      ContMDiffOn 𝓔 𝓗 ∞ g V ∧
      ∀ y ∈ V, ∀ v, barD (fun z => C (g z * (g y)⁻¹)) y v = A y v := by
  obtain ⟨g,V,hg,ho,hx,hs,_,he⟩ :=
    R.group_koszul_malgrange (h.mono fun _ hy => p.to_lieFlatAt hy)
  refine ⟨p.fromMatrix ∘ g,V,?_,ho,hx,?_,?_⟩
  · rw [Function.comp_apply,hg,p.fromMatrix_one]
  · intro y hy
    exact ((p.fromMatrix_smooth _).comp y
      (hs.contMDiffAt (ho.mem_nhds hy))).contMDiffWithinAt
  · intro y hy v
    have ht := p.fromMatrix_right_log (hs.contMDiffAt (ho.mem_nhds hy)) v
    rw [he y hy v,p.lieEquiv.apply_symm_apply] at ht
    exact ht

end AnalyticPresentation
end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
