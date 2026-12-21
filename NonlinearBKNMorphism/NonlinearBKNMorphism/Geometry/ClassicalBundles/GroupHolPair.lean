import NonlinearBKNMorphism.Geometry.ClassicalBundles.PrincipalFrame
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexAnalytic

/-!
# Joint holomorphy in arbitrary translated charts

In a principal bundle the group laws are already holomorphic. This
supplies the analytic chart hypotheses for multiplications and actions
used in the section calculation.
-/

noncomputable section
namespace NzLean.DifferentialGeometry.Lemma232

open NonlinearHodge.PaperGeometry Filter Set
open scoped Manifold ContDiff Topology

universe u

variable {M N K : ComplexManifold.{u}}

theorem Patch.hol_back (i : Patch M) {x : M.model} (hx : x ∈ i.window) :
    MDifferentiableAt 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) i.back x :=
  ((mdifferentiable_chart i.center).mdifferentiableAt_symm hx).comp x
    (differentiableAt_id.add_const i.shift).mdifferentiableAt

theorem Patch.hol_read (i : Patch M) {x : M.carrier} (hx : x ∈ i.src) :
    MDifferentiableAt 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) i.read x :=
  (differentiableAt_id.sub_const i.shift).mdifferentiableAt.comp x
    ((mdifferentiable_chart i.center).mdifferentiableAt hx)

theorem holPair_of_joint {F : M.carrier → N.carrier → K.carrier}
    (h : MDifferentiable (ModelWithCorners.prod 𝓘(ℂ,M.model) 𝓘(ℂ,N.model))
      𝓘(ℂ,K.model) (fun p : M.carrier × N.carrier => F p.1 p.2)) :
    HolPair M N K F := by
  refine ⟨h.continuous,?_⟩
  intro i j k a b ha hb hk
  let p : M.model × N.model → M.carrier × N.carrier := fun z => (i.back z.1,j.back z.2)
  let U := i.window ×ˢ j.window
  have hp : MDifferentiableOn 𝓘(ℂ,M.model × N.model)
      (ModelWithCorners.prod 𝓘(ℂ,M.model) 𝓘(ℂ,N.model)) p U := by
    intro z hz
    have hf := (i.hol_back hz.1).comp z
      (ContinuousLinearMap.fst ℂ M.model N.model).differentiableAt.mdifferentiableAt
    have hg := (j.hol_back hz.2).comp z
      (ContinuousLinearMap.snd ℂ M.model N.model).differentiableAt.mdifferentiableAt
    exact (hf.prodMk hg).mdifferentiableWithinAt
  let q := fun z => F (p z).1 (p z).2
  have hq : MDifferentiableOn 𝓘(ℂ,M.model × N.model) 𝓘(ℂ,K.model) q U :=
    h.comp_mdifferentiableOn hp
  have hu : IsOpen U := i.window_open.prod j.window_open
  have hn : U ∩ q ⁻¹' k.src ∈ 𝓝 (a,b) := by
    have hab : (a,b) ∈ U := ⟨ha,hb⟩
    exact inter_mem (hu.mem_nhds hab) ((hq.continuousOn.continuousAt
      (hu.mem_nhds hab)).preimage_mem_nhds ((chartAt K.model k.center).open_source.mem_nhds hk))
  obtain ⟨V,hV,hv,hx⟩ := mem_nhds_iff.mp hn
  refine ⟨V,hv,hx,MultiComplexRegularity.differentiableOn_analyticOnNhd hv ?_⟩
  intro z hz
  have d := (k.hol_read (hV hz).2).comp z (hq.mdifferentiableAt (hu.mem_nhds (hV hz).1))
  exact (mdifferentiableAt_iff_differentiableAt.mp d).differentiableWithinAt

variable {S G : ComplexManifold.{u}} [Group G.carrier]
    {P E : Type u} [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]

theorem principal_lieCharts (D : NzLean.ComplexGeometry.AssociatedBundle.Principal S G P E) :
    LieGroupCharts G :=
  ⟨holPair_of_joint D.holMul,D.holInv⟩

omit [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] in
theorem actionCharts_of_joint {Y : ComplexManifold.{u}} [MulAction G.carrier Y.carrier]
    (h : MDifferentiable (ModelWithCorners.prod 𝓘(ℂ,G.model) 𝓘(ℂ,Y.model))
      𝓘(ℂ,Y.model) (fun p : G.carrier × Y.carrier => p.1 • p.2)) :
    ActionCharts G Y :=
  holPair_of_joint h

end NzLean.DifferentialGeometry.Lemma232
