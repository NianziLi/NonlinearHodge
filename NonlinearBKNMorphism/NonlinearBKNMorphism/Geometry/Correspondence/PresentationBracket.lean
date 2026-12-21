import NonlinearBKNMorphism.Geometry.Correspondence.PresentationLieEquiv
import NonlinearBKNMorphism.Geometry.HiggsBundles.PrincipalHiggsAction

/-!
# Lie brackets in the exponential and presentation charts

An identity-chart change intertwines multiplication on a neighborhood.
Taking one derivative relates the signed right-invariant fields. Taking
their Lie bracket eliminates all second derivatives of the chart change.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Filter VectorField
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.AssociatedHiggs
open NonlinearBKNMorphism.ClassicalBundles.Principal
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle
open NzLean.NonlinearHarmonicMetrics.Lemma54
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup.AnalyticPresentation

set_option maxHeartbeats 900000

section Transport

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ E] in
private theorem signed_bracket (c : ExpChart E) (a b : E) :
    algebraBracket c.mul a b = bracket c a b := by
  have hs (v : E) : (fun w => tau c.mul w v) = fun w => -invariant c v w := rfl
  have h : actionBracket c.mul a b = -bracket c a b :=
    actionBracket_eq_neg_left c.mul c.smooth c.left c.right a b
  rw [algebraBracket,hs,hs]
  have e : fieldBracket (fun w => -invariant c a w) (fun w => -invariant c b w) 0 =
      actionBracket c.mul a b := by
    change fderiv ℂ (-invariant c b) 0 (-invariant c a 0) -
      fderiv ℂ (-invariant c a) 0 (-invariant c b 0) =
      fderiv ℂ (invariant c b) 0 (invariant c a 0) -
      fderiv ℂ (invariant c a) 0 (invariant c b 0)
    rw [(invariant_smooth c b).hasFDerivAt.neg.fderiv,
      (invariant_smooth c a).hasFDerivAt.neg.fderiv]
    simp
  rw [e,h,neg_neg]

private theorem transport (c : ExpChart E) {q : E → F} {m : F × F → F}
    (hq : ContDiffAt ℂ 2 q 0) (h₀ : q 0 = 0) (hm : ContDiffAt ℂ 2 m (0,0))
    (he : ∀ᶠ z in 𝓝 ((0 : E), (0 : E)), q (c.mul z) = m (q z.1,q z.2))
    (a b : E) :
    fderiv ℂ q 0 (bracket c a b) =
      algebraBracket m (fderiv ℂ q 0 a) (fderiv ℂ q 0 b) := by
  have dc : ∀ᶠ z in 𝓝 ((0 : E), (0 : E)), DifferentiableAt ℂ c.mul z :=
    (c.smooth.eventually (by simp)).mono fun _ h => h.differentiableAt (by decide)
  have dm : ∀ᶠ z in 𝓝 ((0 : F), (0 : F)), DifferentiableAt ℂ m z :=
    (hm.eventually (by simp)).mono fun _ h => h.differentiableAt (by decide)
  have dq : ∀ᶠ z in 𝓝 (0 : E), DifferentiableAt ℂ q z :=
    (hq.eventually (by simp)).mono fun _ h => h.differentiableAt (by decide)
  have tn : Tendsto (fun x : E => ((0 : F),q x)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds (h₀ ▸ hq.continuousAt.tendsto)
  have rel (v : E) : (fun x => fderiv ℂ q x (tau c.mul x v)) =ᶠ[𝓝 0]
      (fun y => tau m y (fderiv ℂ q 0 v)) ∘ q := by
    have hd : ContinuousAt (fun x : E => ((0 : E),x)) 0 :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hd.eventually dc,tn.eventually dm,dq,c.left,hd.eventually he.eventually_nhds]
      with x hc hm' hq' hx hx'
    change c.mul (0,x) = x at hx
    have ea : q ∘ (fun y => c.mul (y,x)) =ᶠ[𝓝 (0 : E)] (fun y => m (y,q x)) ∘ q :=
      (continuousAt_id.prodMk continuousAt_const).eventually hx'
    have nd₁ : DifferentiableAt ℂ (fun y => c.mul (y,x)) (0 : E) :=
      hc.comp 0 (differentiableAt_id.prodMk (differentiableAt_const x))
    have nd₂ : DifferentiableAt ℂ (fun y => m (y,q x)) (0 : F) :=
      hm'.comp 0 (differentiableAt_id.prodMk (differentiableAt_const (q x)))
    have hq₁ : DifferentiableAt ℂ q (c.mul (0,x)) := by rw [hx]; exact hq'
    have dl := fderiv_comp (f := fun y => c.mul (y,x)) (g := q) (0 : E) hq₁ nd₁
    have dr := fderiv_comp (f := q) (g := fun y => m (y,q x)) (0 : E)
      (show DifferentiableAt ℂ (fun y => m (y,q x)) (q 0) by rw [h₀]; exact nd₂)
      dq.self_of_nhds
    have e := DFunLike.congr_fun (dl.symm.trans (ea.fderiv_eq.trans dr)) (-v)
    change fderiv ℂ q (c.mul (0,x)) (fderiv ℂ (fun y => c.mul (y,x)) 0 (-v)) =
      fderiv ℂ (fun y => m (y,q x)) (q 0) (fderiv ℂ q 0 (-v)) at e
    rw [hx,h₀,negative_slice _ _ _ hc,map_neg,negative_slice _ _ _ hm'] at e
    exact e
  have dt (v : E) : DifferentiableAt ℂ (fun y => tau m y (fderiv ℂ q 0 v)) (q 0) :=
    h₀.symm ▸ tauRegular m _ 0 dm
  have e := SemisimpleEnergy.lieBracket_related 0 hq (tauRegular c.mul a 0 dc)
    (tauRegular c.mul b 0 dc) (dt a) (dt b) (rel a) (rel b)
  rw [h₀] at e
  rw [← signed_bracket,algebraBracket,algebraBracket,map_neg]
  exact congrArg Neg.neg e

end Transport

attribute [local instance] MatrixModel.topology

variable {R : ReductiveGroup} (p : R.AnalyticPresentation)

/-- The identity chart of the presentation evaluated in the exponential chart. -/
def expCoord (a : R.Lie) : p.G.model :=
  chartAt p.G.model (1 : p.G.carrier) (p.e (R.matrixExp a))

@[simp] theorem expCoord_zero : p.expCoord 0 = 0 := by
  erw [expCoord,R.matrixExp_zero,map_one,p.chart_one]

theorem expCoord_smooth : ContDiffAt ℂ 2 p.expCoord 0 := by
  have he : p.expCoord = fun x => p.P (R.ambientExp x - R.coord 1) := by
    funext x
    erw [expCoord,p.chart,inv_one,one_mul,MulEquiv.symm_apply_apply]
    rfl
  rw [he]
  have ha : ContDiffAt ℂ 2 R.ambientExp 0 :=
    (MultiComplexRegularity.differentiableOn_analyticOnNhd isOpen_univ
      R.ambientExp_diff.differentiableOn 0 (Set.mem_univ _)).contDiffAt
  exact p.P.contDiff.contDiffAt.comp 0 (ha.sub contDiffAt_const)

theorem expCoord_mul : ∀ᶠ z in 𝓝 ((0 : R.Lie), (0 : R.Lie)),
    p.expCoord (R.expFrame.mul z) = unitProduct p.G (p.expCoord z.1,p.expCoord z.2) := by
  have hc : Continuous (fun x : R.Lie => p.e (R.matrixExp x)) :=
    p.forward_continuous.comp R.matrixExp_continuous
  have hn : ∀ᶠ x in 𝓝 (0 : R.Lie), fromCenter p.G 1 (p.expCoord x) = p.e (R.matrixExp x) := by
    have h₁ : p.e (R.matrixExp 0) ∈ (chartAt p.G.model (1 : p.G.carrier)).source := by
      erw [R.matrixExp_zero,map_one]
      exact mem_chart_source _ _
    filter_upwards [hc.continuousAt.eventually
      ((chartAt p.G.model (1 : p.G.carrier)).open_source.eventually_mem h₁)] with x hx
    change (chartAt p.G.model (1 : p.G.carrier)).symm
      (p.expCoord x + chartAt p.G.model (1 : p.G.carrier) 1) = _
    rw [p.chart_one,add_zero,expCoord]
    exact (chartAt p.G.model _).left_inv hx
  filter_upwards [R.exp_product,continuousAt_fst.eventually hn,continuousAt_snd.eventually hn]
    with z hz hx hy
  have he : R.matrixExp (R.expFrame.mul z) = R.matrixExp z.1 * R.matrixExp z.2 :=
    R.embedding.injective (hz.trans (R.embed_mul _ _).symm)
  change p.expCoord _ = chartAt p.G.model (1 : p.G.carrier)
    (fromCenter p.G 1 (p.expCoord z.1) * fromCenter p.G 1 (p.expCoord z.2)) -
      chartAt p.G.model (1 : p.G.carrier) 1
  rw [hx,hy,p.chart_one,sub_zero,expCoord,he]
  exact congrArg (chartAt p.G.model (1 : p.G.carrier)) (map_mul p.e _ _)

theorem lieEquiv_bracket (a b : R.Lie) :
    p.lieEquiv (bracket R.expFrame a b) =
      algebraBracket (unitProduct p.G) (p.lieEquiv a) (p.lieEquiv b) := by
  have hm : HolPair p.G p.G p.G (fun x y => x * y) :=
    holPair_of_joint (p.lie.contMDiff_mul.mdifferentiable (by simp))
  have h : ContDiffAt ℂ 2 (unitProduct p.G) (0,0) := by
    refine chart_regular hm (identityPatch p.G) (identityPatch p.G) (identityPatch p.G)
      0 0 (identity_mem _) (identity_mem _) ?_
    rw [identity_back,one_mul]
    exact mem_chart_source _ _
  have e := transport R.expFrame p.expCoord_smooth p.expCoord_zero h p.expCoord_mul a b
  rw [show fderiv ℂ p.expCoord 0 = p.lieEquiv.toContinuousLinearMap
    from p.lieEquiv_deriv.fderiv] at e
  exact e

theorem lieEquiv_symm_bracket (a b : p.G.model) :
    p.lieEquiv.symm (algebraBracket (unitProduct p.G) a b) =
      bracket R.expFrame (p.lieEquiv.symm a) (p.lieEquiv.symm b) := by
  apply p.lieEquiv.injective
  rw [p.lieEquiv_bracket]
  simp

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup.AnalyticPresentation
