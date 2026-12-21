import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AnalyticMatrixGroup
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HolomorphicReductionAction
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.GroupHarmonicMetric

noncomputable section
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.MultiComplexRegularity
open Set Filter
open NzLean.NonlinearHarmonicMetrics
open scoped Topology ContDiff Manifold
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveOfKahlerType
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
variable {B : KahlerBase.{0}} (X : ReductiveOfKahlerType B) (p : X.G.AnalyticPresentation)

abbrev analyticAction : MulAction p.G.carrier X.Y.carrier where
  smul g y := X.act (p.e.symm g) y
  one_smul y := by
    change evalAut X.Y (X.action (p.e.symm 1)) y = y
    rw [map_one,map_one]
    rfl
  mul_smul g h y := by
    change evalAut X.Y (X.action (p.e.symm (g * h))) y = _
    rw [map_mul,map_mul]
    rfl

private theorem aut_ext (f g : CategoryTheory.Aut X.Y)
    (h : ∀ y, evalAut X.Y f y = evalAut X.Y g y) : f = g := by
  rcases f with ⟨a,b,u,v⟩
  rcases g with ⟨a',b',u',v'⟩
  have he : a = a' := ComplexManifold.HolomorphicMap.ext h
  subst a'
  have hb : b = b' := by
    open CategoryTheory in
    calc
      b = b ≫ 𝟙 X.Y := (Category.comp_id b).symm
      _ = b ≫ a ≫ b' := by rw [u']
      _ = (b ≫ a) ≫ b' := (Category.assoc b a b').symm
      _ = b' := by rw [v,Category.id_comp]
  subst b'
  rfl

theorem analyticFaithful : let _ := X.analyticAction p
    FaithfulSMul p.G.carrier X.Y.carrier := by
  intro _
  constructor
  intro g h e
  apply p.e.symm.injective
  apply X.faithful
  exact X.aut_ext _ _ e

/-- The finite-dimensional parameter tests of Definition 5.20 remain valid on any
complex vector space used as a coordinate domain. -/
theorem analyticParameter {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {U : Set V} (ho : IsOpen U)
    (g : V → p.G.carrier) (y : V → X.Y.carrier)
    (hg : MDifferentiableOn 𝓘(ℂ,V) 𝓘(ℂ,p.G.model) g U)
    (hy : MDifferentiableOn 𝓘(ℂ,V) 𝓘(ℂ,X.Y.model) y U) :
    let _ := X.analyticAction p
    MDifferentiableOn 𝓘(ℂ,V) 𝓘(ℂ,X.Y.model) (fun z => g z • y z) U := by
  intro _
  let n := Module.finrank ℂ V
  let e : V ≃L[ℂ] (Fin n → ℂ) := (Module.finBasis ℂ V).equivFun.toContinuousLinearEquiv
  have h₁ : DifferentiableOn ℂ
      (fun z => X.G.coord (p.e.symm (g (e.symm z)))) (e.symm ⁻¹' U) := by
    intro z hz
    have ha := ((p.analytic.mdifferentiable (by simp)) (g (e.symm z))).comp (e.symm z)
      (hg.mdifferentiableAt (ho.mem_nhds hz))
    exact (mdifferentiableAt_iff_differentiableAt.mp
      (ha.comp z e.symm.differentiableAt.mdifferentiableAt)).differentiableWithinAt
  have h₂ : MDifferentiableOn 𝓘(ℂ,Fin n → ℂ) 𝓘(ℂ,X.Y.model)
      (y ∘ e.symm) (e.symm ⁻¹' U) := by
    intro z hz
    exact ((hy.mdifferentiableAt (ho.mem_nhds hz)).comp z
      e.symm.differentiableAt.mdifferentiableAt).mdifferentiableWithinAt
  have hv := ho.preimage e.symm.continuous
  have h := X.holomorphic n _ hv (fun z => p.e.symm (g (e.symm z))) (y ∘ e.symm) h₁ h₂
  intro z hz
  have hm : e z ∈ e.symm ⁻¹' U := by simpa using hz
  have hd := (h.mdifferentiableAt (hv.mem_nhds hm)).comp z
    e.differentiableAt.mdifferentiableAt
  apply MDifferentiableAt.mdifferentiableWithinAt
  apply hd.congr_of_eventuallyEq
  exact Eventually.of_forall fun w => by simp only [Function.comp_apply,e.symm_apply_apply]; rfl

private theorem analyticInCharts (a : p.G.carrier) (b : X.Y.carrier) :
    let _ := X.analyticAction p
    MDifferentiableOn 𝓘(ℂ,p.G.model × X.Y.model) 𝓘(ℂ,X.Y.model)
      (fun q => (chartAt p.G.model a).symm q.1 • (chartAt X.Y.model b).symm q.2)
      ((chartAt p.G.model a).target ×ˢ (chartAt X.Y.model b).target) := by
  intro _
  apply X.analyticParameter p ((chartAt p.G.model a).open_target.prod
    (chartAt X.Y.model b).open_target)
    (fun q => (chartAt p.G.model a).symm q.1) (fun q => (chartAt X.Y.model b).symm q.2)
  · intro z hz
    exact (((mdifferentiable_chart (I := 𝓘(ℂ,p.G.model)) a).mdifferentiableAt_symm hz.1).comp
      z (ContinuousLinearMap.fst ℂ p.G.model X.Y.model).differentiableAt.mdifferentiableAt
      ).mdifferentiableWithinAt
  · intro z hz
    exact (((mdifferentiable_chart (I := 𝓘(ℂ,X.Y.model)) b).mdifferentiableAt_symm hz.2).comp
      z (ContinuousLinearMap.snd ℂ p.G.model X.Y.model).differentiableAt.mdifferentiableAt
      ).mdifferentiableWithinAt

theorem analyticHolomorphic :
    let _ := X.analyticAction p
    ConnectedActionPreservesKahlerClass.HolomorphicAction
      p.G.model X.Y.model p.G.carrier X.Y.carrier := by
  let _ := X.analyticAction p
  refine ⟨continuous_iff_continuousAt.mpr ?_,?_⟩
  · rintro ⟨a,b⟩
    let U := chartAt p.G.model a
    let V := chartAt X.Y.model b
    have ha := mem_chart_source p.G.model a
    have hb := mem_chart_source X.Y.model b
    have hd := (X.analyticInCharts p a b).mdifferentiableAt
      ((U.open_target.prod V.open_target).mem_nhds
        (show (U a,V b) ∈ U.target ×ˢ V.target from ⟨U.map_source ha,V.map_source hb⟩))
    have ht : ContinuousAt (fun q : p.G.carrier × X.Y.carrier => (U q.1,V q.2)) (a,b) :=
      ((U.continuousAt ha).comp continuousAt_fst).prodMk ((V.continuousAt hb).comp continuousAt_snd)
    apply (hd.continuousAt.comp (f := fun q : p.G.carrier × X.Y.carrier => (U q.1,V q.2)) (x := (a,b)) ht).congr
    filter_upwards [(U.open_source.prod V.open_source).mem_nhds
      (show (a,b) ∈ U.source ×ˢ V.source from ⟨ha,hb⟩)] with q hq
    change U.symm (U q.1) • V.symm (V q.2) = q.1 • q.2
    rw [U.left_inv hq.1,V.left_inv hq.2]
  intro a b c u z hu hz hc
  let U := chartAt p.G.model a
  let V := chartAt X.Y.model b
  let W := chartAt X.Y.model c
  let f := fun q : p.G.model × X.Y.model => U.symm q.1 • V.symm q.2
  let R := W ∘ f
  have hopen := U.open_target.prod V.open_target
  have hin : (u,z) ∈ U.target ×ˢ V.target := ⟨hu,hz⟩
  have hd : MDifferentiableOn 𝓘(ℂ,p.G.model × X.Y.model) 𝓘(ℂ,X.Y.model)
      f (U.target ×ˢ V.target) := X.analyticInCharts p a b
  have hR : ∀ᶠ q in 𝓝 (u,z), DifferentiableAt ℂ R q := by
    filter_upwards [hopen.eventually_mem hin,
      (hd.mdifferentiableAt (hopen.mem_nhds hin)).continuousAt.eventually
        (W.open_source.eventually_mem hc)] with q hq hm
    exact mdifferentiableAt_iff_differentiableAt.mp
      (((mdifferentiable_chart (I := 𝓘(ℂ,X.Y.model)) c).mdifferentiableAt hm).comp q
        (hd.mdifferentiableAt (hopen.mem_nhds hq)))
  have dR := hR.self_of_nhds
  refine ⟨?_,?_,?_⟩
  · obtain ⟨O,hO,ho,hm⟩ := mem_nhds_iff.mp hR
    let _ : CompleteSpace X.Y.model := FiniteDimensional.completeSpace ℂ X.Y.model
    have ha : AnalyticOnNhd ℂ R O :=
      differentiableOn_analyticOnNhd ho (fun q hq => (hO hq).differentiableWithinAt)
    exact (ha _ hm).contDiffAt.restrict_scalars ℝ
  · intro v
    have h : DifferentiableAt ℂ (fun s => R (s,z)) u :=
      dR.comp (f := fun s => (s,z)) u (differentiableAt_id.prodMk (differentiableAt_const z))
    change fderiv ℝ (fun s => R (s,z)) u (Complex.I • v) =
      Complex.I • fderiv ℝ (fun s => R (s,z)) u v
    rw [h.fderiv_restrictScalars ℝ]
    exact map_smul (fderiv ℂ (fun s => R (s,z)) u) Complex.I v
  · intro v
    have h : DifferentiableAt ℂ (fun t => R (u,t)) z :=
      dR.comp (f := fun t => (u,t)) z ((differentiableAt_const u).prodMk differentiableAt_id)
    change fderiv ℝ (fun t => R (u,t)) z (Complex.I • v) =
      Complex.I • fderiv ℝ (fun t => R (u,t)) z v
    rw [h.fderiv_restrictScalars ℝ]
    exact map_smul (fderiv ℂ (fun t => R (u,t)) z) Complex.I v

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveOfKahlerType
end
