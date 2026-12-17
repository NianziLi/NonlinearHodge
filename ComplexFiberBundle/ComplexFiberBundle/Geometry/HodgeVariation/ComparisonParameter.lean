import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonProjection
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison


private def domain {n : ℕ} (W : Set (Coord n)) (h : IsOpen W) : Parameter where
  dim := n
  region := W
  region_analytic := by
    intro x hx
    exact ⟨W,h,hx,1,fun _ => 0,by fun_prop,fun _ ht => ⟨fun _ => rfl,fun _ => ht⟩⟩

theorem pair_domain {C B : Parameter}
    (hC : IsOpen C.region) (hB : IsOpen B.region)
    {U : Set C.Pts} {V : Set B.Pts} (hU : IsOpen U) (hV : IsOpen V)
    (x : C.Pts) (y : B.Pts) (hx : x ∈ U) (hy : y ∈ V) :
    ∃ (P : Parameter) (e : Coord P.dim ≃L[ℂ] Coord C.dim × Coord B.dim)
      (a : P.Pts → C.Pts) (b : P.Pts → B.Pts) (t : P.Pts),
      IsOpen P.region ∧ ParamHol P C a ∧ ParamHol P B b ∧
      a t = x ∧ b t = y ∧
      ∀ u, e u.val = ((a u).val,(b u).val) ∧ a u ∈ U ∧ b u ∈ V := by
  let e : Coord (C.dim+B.dim) ≃L[ℂ] Coord C.dim × Coord B.dim :=
    ContinuousLinearEquiv.ofFinrankEq (by simp only [Coord,Module.finrank_prod,
      Module.finrank_pi,Fintype.card_fin])
  let W := e ⁻¹' ((Subtype.val '' U) ×ˢ (Subtype.val '' V))
  have hW : IsOpen W :=
    ((hC.isOpenEmbedding_subtypeVal.isOpenMap U hU).prod
      (hB.isOpenEmbedding_subtypeVal.isOpenMap V hV)).preimage e.continuous
  let P := domain W hW
  have ha (t : P.Pts) : ∃ a : C.Pts, a ∈ U ∧ a.val = (e t.val).1 := t.property.1
  have hb (t : P.Pts) : ∃ b : B.Pts, b ∈ V ∧ b.val = (e t.val).2 := t.property.2
  choose a hu ea using ha
  choose b hv eb using hb
  have h₁ : ParamHol P C a := by
    have h : Continuous (fun z => (a z).val) := by
      simp_rw [ea]
      exact (e.continuous.comp continuous_subtype_val).fst
    exact ⟨h.subtype_mk (fun z => (a z).property),fun z => ⟨fun w => (e w).1,
      Eventually.of_forall (fun w => (e.differentiable w).fst),
      Eventually.of_forall (fun w => (ea w).symm)⟩⟩
  have h₂ : ParamHol P B b := by
    have h : Continuous (fun z => (b z).val) := by
      simp_rw [eb]
      exact (e.continuous.comp continuous_subtype_val).snd
    exact ⟨h.subtype_mk (fun z => (b z).property),fun z => ⟨fun w => (e w).2,
      Eventually.of_forall (fun w => (e.differentiable w).snd),
      Eventually.of_forall (fun w => (eb w).symm)⟩⟩
  have h : e.symm (x.val,y.val) ∈ W := by
    rw [show W = _ from rfl,Set.mem_preimage,e.apply_symm_apply]
    exact ⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩
  let t : P.Pts := ⟨_,h⟩
  have ht : e t.val = (x.val,y.val) := e.apply_symm_apply _
  exact ⟨P,e,a,b,t,hW,h₁,h₂,Subtype.ext ((ea t).trans (congrArg Prod.fst ht)),
    Subtype.ext ((eb t).trans (congrArg Prod.snd ht)),fun u =>
      ⟨Prod.ext (ea u).symm (eb u).symm,hu u,hv u⟩⟩

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}


theorem chart_analytic {C : CurveCoordinates A} {P : Parameter} (hP : IsOpen P.region)
    (B : QuotientChart L C) (x : B.D.Pts) {r : P.Pts → Space L C}
    (hr : ChartPlot (Classifying L C) P r) (t : P.Pts) (ht : B.c x = r t) :
    ∃ g : Coord P.dim → Coord B.D.dim, g t.val = x.val ∧
      ContDiffAt ℝ ω g t.val ∧
      ∀ᶠ w in 𝓝 t.val, ∃ (p : P.Pts) (a : B.D.Pts),
        p.val = w ∧ a.val = g w ∧ B.c a = r p := by
  have hW := saturated_preimage_open B.open_range hr.saturated
  let W := r ⁻¹' range B.c
  let D := paramPart P W hW
  let u : D.Pts := ⟨t.val,t,⟨x,ht⟩,rfl⟩
  have hD : IsOpen D.region := hP.isOpenEmbedding_subtypeVal.isOpenMap _ hW
  obtain ⟨a,ha,he⟩ := B.inverse_on_plot (classifying_stable L C) hr.saturated
  obtain ⟨g,hg,eh⟩ := ha.2 u
  have h₀ : a u = x := B.inj ((he u).trans ht.symm)
  refine ⟨g,eh.self_of_nhds.trans (congrArg Subtype.val h₀),?_,?_⟩
  · obtain ⟨Z,hZ,ho,hm⟩ := _root_.mem_nhds_iff.mp hg
    have hv := NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_analyticOnNhd
      ho (show DifferentiableOn ℂ g Z from fun z hz => (hZ hz).differentiableWithinAt)
    exact (hv u.val hm).contDiffAt.restrict_scalars ℝ
  · have hh := hD.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds eh
    filter_upwards [hh] with w hw
    obtain ⟨z,hz,rfl⟩ := hw
    exact ⟨pin P W hW z,a z,rfl,hz.symm,he z⟩


end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
