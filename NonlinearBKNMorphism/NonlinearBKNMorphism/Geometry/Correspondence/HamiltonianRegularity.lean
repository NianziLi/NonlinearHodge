import NonlinearBKNMorphism.Geometry.Correspondence.DolbeaultOrbit
import NonlinearBKNMorphism.Geometry.Correspondence.DefectAverage
import NonlinearBKNMorphism.Geometry.Correspondence.DefectPotentials
import NonlinearBKNMorphism.Geometry.Correspondence.HyperplaneForm
import NonlinearBKNMorphism.Geometry.Correspondence.HyperplaneLift
import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianLevels

/-!
# Regularity of Hamiltonian actions on compact projective manifolds

The Hamiltonians are for the original Kähler metric. For any projective
coordinates, average the hyperplane curvature over the compact closure
of each real flow. The moment of the average and the scalar Dolbeault
equation produce a holomorphic lift for the original hyperplane bundle.
-/


noncomputable section
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles
open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow
open LinearSlice Filter Set
open scoped Manifold Topology ContDiff

namespace NonlinearBKNMorphism.ProjectiveMonodromy

universe u
variable {I J : Type} [Fintype I] [Fintype J] {K : KahlerBase.{u}}
    {L : ReductiveOfKahlerType K} {c : Coordinates L.Y I}

attribute [local instance] projRealModel projRealTower


open SuspendedMetric.Kahler Coupling.Global Vanishing.Scalar MeasureTheory
attribute [local instance] underlying flowBorelSpace flowBorel

local notation "E" => L.Y.model
local notation "X" => L.Y.carrier

/-- Hamiltonians for the given Kähler form, using the generator
of the inverse action as in the comoment convention. -/
def HamiltonianDirections (L : ReductiveOfKahlerType K) (H : Subgroup L.G.Points)
    (form : SuspendedMetric.Tensor L.Y) : Prop :=
  ∀ v : L.G.Lie, L.G.Tangent (H : Set L.G.Points) v.val →
    ∃ f : L.Y.carrier → ℝ, ContMDiff 𝓘(ℝ,L.Y.model) 𝓘(ℝ,ℝ) ∞ f ∧
      ∀ y (w : L.Y.model), D L.Y.model ℝ f y w =
        -(form.eval (y,field L v y (chartAt L.Y.model y y),w)).im

namespace HamiltonianDirections

variable {H : Subgroup L.G.Points} {form : SuspendedMetric.Tensor L.Y}
    (m : HamiltonianDirections L H form) (h : SuspendedMetric.Kahler L.Y form)
    (hk : L.G.CompactRealForm (H : Set L.G.Points))
    [CompactSpace L.Y.carrier]

include m h hk

theorem averaged_moment (v : L.G.Lie) (hv : L.G.Tangent (H : Set L.G.Points) v.val)
    (Ω : Subfibrations.TwoForm E X)
    (hs : Subfibrations.SmoothTwo Ω) (hc : Subfibrations.ClosedTwo Ω) :
    let _ := L.G.flowClosure_compact H hk v hv
    ∃ g : X → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ g ∧
      ∀ y (w : E), D E ℝ g y w =
        ∫ k : L.G.flowClosure v, val Ω (L.act k.val y)
          ![D E E (L.act k.val) y (field L v y (chartAt E y y)),
            D E E (L.act k.val) y w] ∂flowHaar L v := by
  let _ := L.G.flowClosure_compact H hk v hv
  obtain ⟨f,hf,he⟩ := m v hv
  have hh : MomentCharts (L := L) v f := fun p =>
    ⟨momentChartForm L p h,momentChartForm_data L p h v hf he⟩
  have hη := contraction_closed L v (avgTwo L v Ω) (avgTwo_smooth L v Ω hs)
    (avgTwo_closed L v Ω hs hc) (avgTwo_invariant L v Ω hs)
  obtain ⟨g,hg,hd,_⟩ := hh.exact hk hv hf.continuous hη (contraction_zero L v _)
  refine ⟨g,hg,fun y w => ?_⟩
  rw [hd,contraction_apply,avgTwo_apply L v Ω hs]

set_option maxHeartbeats 1000000 in
theorem defect_exact (v : L.G.Lie) (hv : L.G.Tangent (H : Set L.G.Points) v.val)
    {ρ : L.Y.carrier → ℝ} {Ω : Subfibrations.TwoForm E X}
    (hc : HyperplaneCurvature L c ρ Ω) :
    ∃ f : X → ℂ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ f ∧
      ∀ y, barPart (D E ℂ f y) = defect L v Ω y := by
  let _ := L.G.flowClosure_compact H hk v hv
  obtain ⟨g,hg,he⟩ := m.averaged_moment h hk v hv Ω hc.smooth hc.closed
  have hs : ChartSmooth (Y := L.Y) (defect L v Ω) :=
    fun p z hz => (hc.defect_smooth v p z hz).contDiffWithinAt
  exact primitive_of_average L v h _ (hc.defect_local_primitive v) hs
    (fun y => (g y : ℂ)) (Complex.ofRealCLM.contDiff.contMDiff.comp hg)
    (defect_average_moment L v Ω hc.smooth g hg he)

theorem lift (c : Coordinates L.Y I) (v : L.G.Lie)
    (hv : L.G.Tangent (H : Set L.G.Points) v.val) :
    c.SectionDerivative (flow L v) := by
  obtain ⟨ρ,Ω,hc⟩ := exists_hyperplaneCurvature L c
  obtain ⟨f,hf,he⟩ := m.defect_exact h hk v hv hc
  exact hc.sectionDerivative v f hf he

theorem complete_linear (b : Module.Basis J ℂ c.sections) :
    LinearOrbits L (c.completeEmbedding b) := by
  apply L.G.of_real_generators L.connected.isPreconnected H hk
    (Realizes L (c.completeEmbedding b)) (fun _ _ => Realizes.mul)
  intro v hv t
  exact (m.lift h hk c v hv).matrices (flow_zero L v) (flow_add L v)
    (fun y => (flow_holomorphic L v y).continuous) b t

theorem regular (c : Coordinates L.Y I) : RegularOrbits (L := L) c := by
  let _ := c.finite_sections
  let b := Module.finBasis ℂ c.sections
  exact Polarized.regular_of_complete b (m.complete_linear h hk b)

end HamiltonianDirections

end NonlinearBKNMorphism.ProjectiveMonodromy
