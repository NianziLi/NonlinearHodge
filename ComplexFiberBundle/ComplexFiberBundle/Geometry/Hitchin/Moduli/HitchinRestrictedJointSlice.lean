import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinJointPolynomialChart

/-! # Implicit solution charts and the action restricted to a slice -/

noncomputable section

open Filter
open scoped ContDiff Manifold Topology

namespace NonlinearHodge.PaperGeometry.HitchinSlice.HilbertDeformation

variable {G E Y : Type*}
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (D : HilbertDeformation (𝕜 := ℂ) G E Y)

/-- The inclusion of the gauge and harmonic tangent summands. -/
def kernelInclusion : G × D.Harmonic →L[ℂ] E := D.gauge.coprod D.harmonicInclusion

/-- Hodge coordinates grouped into the kernel and the normal space. -/
def kernelNormalCoordinates : ((G × D.Harmonic) × D.Normal) ≃L[ℂ] E :=
  (LinearIsometryEquiv.prodAssoc ℂ G D.Harmonic D.Normal).toContinuousLinearEquiv.trans D.coordinates

theorem kernelNormalCoordinates_apply (p : (G × D.Harmonic) × D.Normal) :
    D.kernelNormalCoordinates p = D.kernelInclusion p.1 + (p.2 : E) :=
  D.coordinates_apply _

/-- The ambient projection to the kernel coordinates, before solving
for the normal coefficient. -/
def kernelLabel : E →L[ℂ] G × D.Harmonic :=
  (ContinuousLinearMap.fst ℂ (G × D.Harmonic) D.Normal).comp
    D.kernelNormalCoordinates.symm.toContinuousLinearMap

theorem kernelLabel_kernelNormalCoordinates (p : (G × D.Harmonic) × D.Normal) :
    D.kernelLabel (D.kernelNormalCoordinates p) = p.1 := by
  change (D.kernelNormalCoordinates.symm (D.kernelNormalCoordinates p)).1 = _
  rw [D.kernelNormalCoordinates.symm_apply_apply]

@[simp] theorem kernelLabel_kernelInclusion (p : G × D.Harmonic) :
    D.kernelLabel (D.kernelInclusion p) = p := by
  simpa only [D.kernelNormalCoordinates_apply, Submodule.coe_zero, add_zero] using
    D.kernelLabel_kernelNormalCoordinates (p,0)

/-- The complex implicit graph for the full solution germ, prior to
any group action. -/
structure ImplicitSolutionChart (n : WithTop ℕ∞) (equations : E → Y) where
  sectionMap : G × D.Harmonic → E
  center : sectionMap 0 = 0
  smooth : ContDiffAt ℂ n sectionMap 0
  derivative : HasFDerivAt sectionMap D.kernelInclusion 0
  left : ∀ p, D.kernelLabel (sectionMap p) = p
  solves : ∀ᶠ p in 𝓝 (0 : G × D.Harmonic), equations (sectionMap p) = 0
  covers : ∀ᶠ z in 𝓝 (0 : E), equations z = 0 → sectionMap (D.kernelLabel z) = z

variable [CompleteSpace Y] in
/-- Solve the nonlinear equation using only the complex normal
derivative. The gauge and harmonic directions both belong to the
parameter space of the graph. -/
theorem exists_implicitSolutionChart {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (equations : E → Y) (atZero : equations 0 = 0)
    (smooth : ContDiffAt ℂ n equations 0) (derivative : HasFDerivAt equations D.residual 0) :
    Nonempty (D.ImplicitSolutionChart n equations) := by
  let model := D.kernelNormalCoordinates
  let res := equations ∘ model
  have near : ContDiffAt ℂ n res 0 := by
    have hs : ContDiffAt ℂ n equations (model 0) := by simpa only [map_zero] using smooth
    exact hs.comp (0 : (G × D.Harmonic) × D.Normal) model.contDiff.contDiffAt
  have dr : HasFDerivAt res
      (D.normalResidual.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℂ (G × D.Harmonic) D.Normal)) 0 := by
    have d : HasFDerivAt equations D.residual (model 0) := by simpa only [map_zero] using derivative
    refine (d.comp (0 : (G × D.Harmonic) × D.Normal) model.toContinuousLinearMap.hasFDerivAt).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    change D.residual (D.kernelNormalCoordinates p) = D.normalResidual p.2
    have hH : D.residual (D.harmonicInclusion p.1.2) = 0 := p.1.2.val.property
    rw [D.kernelNormalCoordinates_apply, map_add, D.normalResidual_apply]
    change D.residual (D.gauge p.1.1 + D.harmonicInclusion p.1.2) + _ = _
    rw [map_add, D.complex, hH, zero_add, zero_add]
  obtain ⟨correction, h0, hs, hd, solved, graph⟩ :=
    exists_implicit_graph hn res D.normalResidual (by change equations (model 0) = 0; rw [map_zero,atZero]) near dr
  let sectionMap : G × D.Harmonic → E := fun p => model (p, correction p)
  have dSection : HasFDerivAt sectionMap D.kernelInclusion 0 := by
    refine (model.toContinuousLinearMap.hasFDerivAt.comp (0 : G × D.Harmonic)
      ((hasFDerivAt_id (𝕜 := ℂ) (0 : G × D.Harmonic)).prodMk hd)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    change model (p,0) = D.kernelInclusion p
    simp [model, D.kernelNormalCoordinates_apply]
  refine ⟨⟨sectionMap, by simp [sectionMap, h0], ?_, dSection,
    fun p => D.kernelLabel_kernelNormalCoordinates (p, correction p), solved, ?_⟩⟩
  · exact model.contDiff.comp_contDiffAt _ (contDiffAt_id.prodMk hs)
  · have limit : Tendsto model.symm (𝓝 (0 : E)) (𝓝 0) := by
      simpa only [map_zero] using (model.symm.continuous.continuousAt (x := (0 : E))).tendsto
    filter_upwards [limit.eventually graph] with z hz eq
    let q := model.symm z
    have rq : res q = 0 := by simpa only [res, q, Function.comp_apply, model.apply_symm_apply] using eq
    have q₂ : q.2 = correction q.1 := hz.mp rq
    change model (q.1, correction q.1) = z
    rw [← q₂, Prod.eta, model.apply_symm_apply]

namespace ImplicitSolutionChart

variable {D} {n : WithTop ℕ∞} {equations : E → Y} (P : D.ImplicitSolutionChart n equations)

/-- The holomorphic retraction determined by the implicit solution
graph and projection onto its kernel coordinates. -/
def solutionRetraction (z : E) : E := P.sectionMap (D.kernelLabel z)

theorem solutionRetraction_contDiffAt : ContDiffAt ℂ n P.solutionRetraction 0 := by
  have h : ContDiffAt ℂ n P.sectionMap (D.kernelLabel 0) := by simpa only [map_zero] using P.smooth
  exact h.comp 0 D.kernelLabel.contDiff.contDiffAt

theorem solutionRetraction_solves :
    ∀ᶠ z in 𝓝 (0 : E), equations (P.solutionRetraction z) = 0 := by
  have near : Tendsto D.kernelLabel (𝓝 (0 : E)) (𝓝 0) := by
    simpa only [map_zero] using (D.kernelLabel.continuous.continuousAt (x := (0 : E))).tendsto
  exact near.eventually P.solves

theorem solutionRetraction_eq_on_solutions :
    ∀ᶠ z in 𝓝 (0 : E), equations z = 0 → P.solutionRetraction z = z := P.covers

/-- The slice is obtained by setting the gauge coordinate of the
complex graph to zero. -/
def slice (u : D.Harmonic) : E := P.sectionMap (0,u)

@[simp] theorem slice_zero : P.slice 0 = 0 := P.center

theorem slice_contDiffAt : ContDiffAt ℂ n P.slice 0 :=
  P.smooth.comp 0 (contDiffAt_const.prodMk contDiffAt_id)

theorem slice_hasFDerivAt : HasFDerivAt P.slice D.harmonicInclusion 0 := by
  let incl := ContinuousLinearMap.inr ℂ G D.Harmonic
  have d : HasFDerivAt P.sectionMap D.kernelInclusion (incl 0) := by
    rw [map_zero]
    exact P.derivative
  refine (d.comp (0 : D.Harmonic) incl.hasFDerivAt).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro u
  change D.gauge 0 + D.harmonicInclusion u = _
  rw [map_zero, zero_add]

theorem slice_solves : ∀ᶠ u in 𝓝 (0 : D.Harmonic), equations (P.slice u) = 0 := by
  let incl := ContinuousLinearMap.inr ℂ G D.Harmonic
  have near : Tendsto incl (𝓝 (0 : D.Harmonic)) (𝓝 0) := by
    simpa only [map_zero] using (incl.continuous.tendsto 0)
  exact near.eventually P.solves

/-- Comparing two Sobolev orders reduces to uniqueness of the low-order
graph. The equation and the kernel projection must agree under the
inclusion at the two orders. -/
theorem sectionMap_eq_of_compatible_inclusion
    {G' E' Y' : Type*} [NormedAddCommGroup G'] [NormedSpace ℂ G'] [CompleteSpace G']
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']
    [NormedAddCommGroup Y'] [NormedSpace ℂ Y']
    {D' : HilbertDeformation (𝕜 := ℂ) G' E' Y'} {n' : WithTop ℕ∞} {equations' : E' → Y'}
    (higher : D'.ImplicitSolutionChart n' equations')
    (incl : E' →L[ℂ] E) (kernelIncl : G' × D'.Harmonic → G × D.Harmonic)
    (compatible_eq : ∀ᶠ z in 𝓝 (0 : E'), equations' z = 0 → equations (incl z) = 0)
    (compatible_label : ∀ᶠ p in 𝓝 (0 : G' × D'.Harmonic),
      D.kernelLabel (incl (higher.sectionMap p)) = kernelIncl p) :
    (P.sectionMap ∘ kernelIncl) =ᶠ[𝓝 (0 : G' × D'.Harmonic)] incl ∘ higher.sectionMap := by
  have near : Tendsto higher.sectionMap (𝓝 (0 : G' × D'.Harmonic)) (𝓝 0) := by
    simpa only [higher.center] using higher.smooth.continuousAt.tendsto
  have nearIncl : Tendsto incl (𝓝 (0 : E')) (𝓝 0) := by
    simpa only [map_zero] using (incl.continuous.continuousAt (x := (0 : E'))).tendsto
  filter_upwards [compatible_label, higher.solves, near.eventually compatible_eq,
    (nearIncl.comp near).eventually P.covers] with p label solved eq cover
  change P.sectionMap (kernelIncl p) = incl (higher.sectionMap p)
  rw [← label]
  exact cover (eq solved)

section RealAction

variable [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- The real inverse function theorem is applied only to the action
on the complex slice. No differentiability of the joint action on
the rest of the Sobolev configuration space enters this construction. -/
theorem exists_solutionProductGerm_of_restricted_action
    {r : WithTop ℕ∞} (hr : 1 ≤ r) (act : G × E → E) (origin : act (0,0) = 0)
    (smooth : ContDiffAt ℝ r (fun p : G × D.Harmonic => act (p.1, P.slice p.2)) 0)
    (derivative : HasFDerivAt (fun p : G × D.Harmonic => act (p.1, P.slice p.2))
      (D.kernelInclusion.restrictScalars ℝ) 0)
    (invariant : ∀ᶠ p : G × D.Harmonic in 𝓝 0, equations (act (p.1, P.slice p.2)) = 0) :
    ∃ R : SolutionProductGerm (U := D.Harmonic) act (fun z => equations z = 0) 0,
      R.sectionMap = P.slice ∧ ContDiffAt ℝ r R.coordinates 0 := by
  let acted : G × D.Harmonic → E := fun p => act (p.1, P.slice p.2)
  let projection := D.kernelLabel ∘ acted
  let L := ContinuousLinearEquiv.refl ℝ (G × D.Harmonic)
  have base : acted 0 = 0 := by simpa only [acted, Prod.fst_zero, Prod.snd_zero, P.slice_zero] using origin
  have start : projection 0 = 0 := by simp [projection, base]
  have hP : ContDiffAt ℝ r projection 0 := by
    change ContDiffAt ℝ r (D.kernelLabel.restrictScalars ℝ ∘ acted) 0
    exact (D.kernelLabel.restrictScalars ℝ).contDiff.comp_contDiffAt _ smooth
  have dP : HasFDerivAt projection L.toContinuousLinearMap 0 := by
    have d := (D.kernelLabel.restrictScalars ℝ).hasFDerivAt.comp (0 : G × D.Harmonic) derivative
    refine d.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    exact D.kernelLabel_kernelInclusion p
  have hr0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  let inv := hP.localInverse dP hr0
  have strict := hP.hasStrictFDerivAt dP hr0
  have inv0 : inv 0 = 0 := by
    have h : inv (projection 0) = 0 := hP.localInverse_apply_image dP hr0
    simpa only [start] using h
  have inv_smooth : ContDiffAt ℝ r inv 0 := by
    rw [← start]
    exact hP.to_localInverse dP hr0
  let coordinates := inv ∘ D.kernelLabel
  have coordinates0 : coordinates 0 = 0 := by simp [coordinates, inv0]
  have coord_smooth : ContDiffAt ℝ r coordinates 0 := by
    have hi : ContDiffAt ℝ r inv (D.kernelLabel 0) := by simpa only [map_zero] using inv_smooth
    exact hi.comp (0 : E) (D.kernelLabel.restrictScalars ℝ).contDiff.contDiffAt
  have nearLabel : Tendsto D.kernelLabel (𝓝 (0 : E)) (𝓝 0) := by
    simpa only [map_zero] using (D.kernelLabel.continuous.continuousAt (x := (0 : E))).tendsto
  have nearCoord : Tendsto coordinates (𝓝 (0 : E)) (𝓝 0) := by
    simpa only [coordinates0] using coord_smooth.continuousAt.tendsto
  have nearActed : Tendsto acted (𝓝 (0 : G × D.Harmonic)) (𝓝 0) := by
    have h : ContinuousAt acted 0 := smooth.continuousAt
    simpa only [base] using h.tendsto
  have right : ∀ᶠ q in 𝓝 0, projection (inv q) = q := by
    rw [← start]
    exact strict.eventually_right_inverse
  have coordinateC0 := coord_smooth.of_le (zero_le : 0 ≤ r)
  have sectionC0 := P.slice_contDiffAt.of_le (zero_le : 0 ≤ n)
  refine ⟨{
    coordinates := coordinates
    sectionMap := P.slice
    coordinates_at := coordinates0
    section_at := P.slice_zero
    coordinates_continuous := (coordinateC0.eventually (by simp)).mono fun _ h => h.continuousAt
    section_continuous := (sectionC0.eventually (by simp)).mono fun _ h => h.continuousAt
    covers := ?_
    parametrizes := ?_
  }, rfl, coord_smooth⟩
  · filter_upwards [P.covers, (nearActed.comp nearCoord).eventually P.covers,
      nearCoord.eventually invariant, nearLabel.eventually right] with z hz hacted hsolved hlabel h
    have label : D.kernelLabel (acted (coordinates z)) = D.kernelLabel z := hlabel
    change acted (coordinates z) = z
    calc
      _ = P.sectionMap (D.kernelLabel (acted (coordinates z))) := (hacted hsolved).symm
      _ = P.sectionMap (D.kernelLabel z) := congrArg P.sectionMap label
      _ = z := hz h
  · filter_upwards [invariant, strict.eventually_left_inverse] with p h hp
    exact ⟨h,hp⟩

end RealAction

end ImplicitSolutionChart

end NonlinearHodge.PaperGeometry.HitchinSlice.HilbertDeformation

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy.JointBeltramiChart

open HitchinSlice

variable {H K Z F V M U Y G E X A : Type*}
  [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [CompleteSpace Y]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A]
  {adj : H ≃ₛₗ[starRingEnd ℂ] K}
  {D : GaugeDeformationComplex (Z := Z) (F := F) adj} {C : JointDeformation D V M}
  {B : JointHolomorphicityModel C U Y}

/-- The bounded joint equation supplies its implicit chart before
any smoothness of the gauge or diffeomorphism action is used. -/
theorem exists_jointImplicitSolutionChart
    (chart : JointBeltramiChart B E) (e : chart.Evaluation X A)
    (complex : HilbertDeformation (𝕜 := ℂ) G E Y)
    (reference_solves : B.exterior (B.oneForm (0, B.reference)) = 0)
    (derivative_eq : complex.residual = chart.linearization)
    {n : WithTop ℕ∞} (hn : 1 ≤ n) :
    Nonempty (complex.ImplicitSolutionChart n chart.equation) := by
  have atZero : chart.equation 0 = 0 := by
    rw [(chart.equation_eventuallyEq_polynomial e).self_of_nhds]
    simp [polynomial, higgs, referenceHiggs, reference_solves]
  have derivative : HasFDerivAt chart.equation complex.residual 0 := by
    rw [derivative_eq]
    exact chart.polynomial_hasFDerivAt.congr_of_eventuallyEq (chart.equation_eventuallyEq_polynomial e)
  exact complex.exists_implicitSolutionChart hn chart.equation atZero (chart.equation_contDiffAt e)
    derivative

end NonlinearHodge.PaperGeometry.SemisimpleEnergy.JointBeltramiChart
