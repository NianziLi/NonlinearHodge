import ComplexFiberBundle.Analysis.ODE.PrincipalComplexODE

/-! # Holomorphic right translations in fixed coordinates -/

noncomputable section
set_option quotPrecheck false

open Set Filter Topology
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry

universe u

local notation "J(" M ")" => 𝓘(ℂ,ComplexManifold.model M)
local notation "JP(" M ")" => (J(M).prod J(M))

section Group

variable {X B G : ComplexManifold.{u}} [Group G.carrier] (P : PrincipalGeometry X B G)
  (d : OpenPartialHomeomorph G.carrier G.model)

private def multiplyInGroup (q : G.model × G.model) : G.carrier :=
  d.symm q.1 * d.symm q.2

private def multiplicationDomain : Set (G.model × G.model) :=
  (d.target ×ˢ d.target) ∩ (multiplyInGroup d) ⁻¹' d.source

private def multiplyInChart : G.model × G.model → G.model :=
  d ∘ multiplyInGroup d

private def rightChartDomain : Set G.model :=
  (fun w => (d 1, w)) ⁻¹' multiplicationDomain d

include P in
private theorem multiplicationDomain_open :
    IsOpen (multiplicationDomain d) := by
  have h₁ : ContinuousOn (fun q : G.model × G.model => d.symm q.1) (d.target ×ˢ d.target) :=
    d.continuousOn_invFun.comp continuous_fst.continuousOn (fun _ h => h.1)
  have h₂ : ContinuousOn (fun q : G.model × G.model => d.symm q.2) (d.target ×ˢ d.target) :=
    d.continuousOn_invFun.comp continuous_snd.continuousOn (fun _ h => h.2)
  exact (P.mul_hol.continuous.continuousOn.comp (h₁.prodMk h₂) (mapsTo_univ _ _))
    |>.isOpen_inter_preimage (d.open_target.prod d.open_target) d.open_source

include P in
private theorem rightChartDomain_open : IsOpen (rightChartDomain d) :=
  (P.multiplicationDomain_open d).preimage (continuous_const.prodMk continuous_id)

private theorem rightChartDomain_center (h₁ : (1 : G.carrier) ∈ d.source) :
    d 1 ∈ rightChartDomain d := by
  refine ⟨⟨d.map_source h₁, d.map_source h₁⟩, ?_⟩
  change d.symm (d 1) * d.symm (d 1) ∈ d.source
  rw [d.left_inv h₁, one_mul]
  exact h₁

include P in
private theorem multiplyInChart_holomorphic
    (hd : d.MDifferentiable J(G) 𝓘(ℂ,G.model)) :
    DifferentiableOn ℂ (multiplyInChart d) (multiplicationDomain d) := by
  intro q hq
  have h₁ := (hd.mdifferentiableAt_symm hq.1.1).comp q
    (mdifferentiableAt_fst : MDifferentiableAt JP(G) 𝓘(ℂ,G.model) Prod.fst q)
  have h₂ := (hd.mdifferentiableAt_symm hq.1.2).comp q
    (mdifferentiableAt_snd : MDifferentiableAt JP(G) 𝓘(ℂ,G.model) Prod.snd q)
  have hm : MDifferentiableAt JP(G) J(G) (multiplyInGroup d) q :=
    (P.mul_hol _).comp q (h₁.prodMk h₂)
  have hprod : MDifferentiableAt JP(G) 𝓘(ℂ,G.model) (multiplyInChart d) q :=
    (hd.mdifferentiableAt hq.2).comp q hm
  have reg : MDifferentiableAt 𝓘(ℂ,G.model × G.model) 𝓘(ℂ,G.model) (multiplyInChart d) q := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hprod
  exact reg.differentiableAt.differentiableWithinAt

include P in
/-- The push-forward of right translation at the identity, in a group
chart. It is the partial derivative of the ordinary chart multiplication. -/
theorem chartRightTangent_eq_fderiv
    (hd : d.MDifferentiable J(G) 𝓘(ℂ,G.model))
    (h₁ : (1 : G.carrier) ∈ d.source) {w : G.model}
    (hw : w ∈ rightChartDomain d) (v : G.model) :
    mfderiv J(G) 𝓘(ℂ,G.model) d (d.symm w) (rightTangent G (d.symm w) v) =
      fderiv ℂ (multiplyInChart d) (d 1, w) (mfderiv J(G) 𝓘(ℂ,G.model) d 1 v, 0) := by
  let g := d.symm w
  let R := fun x : G.carrier => x * g
  let p := fun x : G.carrier => (d x, w)
  have hg : g ∈ d.source := d.map_target hw.1.2
  have mapRight : MDifferentiableAt J(G) J(G) R (1 : G.carrier) :=
    P.rightMultiplication_holomorphic g _
  have hR : R 1 ∈ d.source := by simpa [R] using hg
  have hp : MDifferentiableAt J(G) JP(G) p (1 : G.carrier) :=
    (hd.mdifferentiableAt h₁).prodMk mdifferentiableAt_const
  have hm : MDifferentiableAt JP(G) 𝓘(ℂ,G.model)
      (multiplyInChart d) (p 1) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact ((P.multiplyInChart_holomorphic d hd).differentiableAt
      ((P.multiplicationDomain_open d).mem_nhds hw)).mdifferentiableAt
  have eq : (d : G.carrier → G.model) ∘ R =ᶠ[𝓝 (1 : G.carrier)] multiplyInChart d ∘ p := by
    filter_upwards [d.open_source.mem_nhds h₁] with x hx
    change d (x * g) = d (d.symm (d x) * g)
    rw [d.left_inv hx]
  have H := eq.mfderiv_eq (I := J(G)) (I' := 𝓘(ℂ,G.model))
  rw [mfderiv_comp (1 : G.carrier) (hd.mdifferentiableAt hR) mapRight,
    mfderiv_comp (1 : G.carrier) hm hp] at H
  have fderiv_eq : (mfderiv JP(G) 𝓘(ℂ,G.model) (multiplyInChart d) (p 1) :
      (G.model × G.model) →L[ℂ] G.model) = fderiv ℂ (multiplyInChart d) (p 1) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
    rfl
  have dp := (hd.mdifferentiableAt h₁).mfderiv_prod
    (mdifferentiableAt_const : MDifferentiableAt J(G) 𝓘(ℂ,G.model) (fun _ : G.carrier => w) 1)
  change mfderiv J(G) JP(G) p 1 = _ at dp
  rw [mfderiv_const] at dp
  rw [dp, fderiv_eq] at H
  let D (x : G.carrier) : G.model →L[ℂ] G.model := mfderiv J(G) 𝓘(ℂ,G.model) d x
  have h := congrArg (fun L : G.model →L[ℂ] G.model => L v) H
  change D (1 * g) (rightTangent G g v) =
    fderiv ℂ (multiplyInChart d) (d 1, w) (D 1 v, 0) at h
  rwa [one_mul] at h


end Group

section Forms

local notation "IC" => 𝓘(ℂ,ℂ)

variable {X B G : ComplexManifold} [Group G.carrier] (P : PrincipalGeometry X B G)
  [ChartedSpace ℂ B.carrier] {κ : Type*} {L : Type}
  [NormedAddCommGroup L] [NormedSpace ℂ L] [Module (MonoidAlgebra ℂ G.carrier) L]
  {O : κ → TopologicalSpace.Opens B.carrier} {t : κ → κ → B.carrier → G.carrier}
  {changeBase : κ → κ → B.carrier → ℂ →L[ℂ] ℂ} {shift : κ → κ → B.carrier → ℂ → L}

/-- A scalar base chart, compatible with the coordinates of the
connection forms and their tangent frames. -/
structure BaseFormChart (C : FormCoordinates (E := ℂ) (L := L) P O t changeBase shift)
    (b : B.carrier) where
  chart : OpenPartialHomeomorph B.carrier ℂ
  center : b ∈ chart.source
  nativeHolomorphic : chart.MDifferentiable J(B) IC
  formInverseHolomorphic : MDifferentiableOn IC IC chart.symm chart.target
  frame_agrees (x) : x ∈ chart.source → x ∈ (P.chart b).baseSet →
    ∀ v, C.baseFrame b x v = mfderiv J(B) IC chart x v

variable (C : FormCoordinates (E := ℂ) (L := L) P O t changeBase shift)
  {b : B.carrier} (S : BaseFormChart P C b)
  (a : Weil.ConnectionForms O t changeBase shift)

private def baseFormDomain : Set ℂ :=
  S.chart.target ∩ S.chart.symm ⁻¹' (P.chart b).baseSet

private theorem baseFormDomain_open : IsOpen (baseFormDomain P C S) :=
  S.chart.continuousOn_invFun.isOpen_inter_preimage S.chart.open_target (P.chart b).open_baseSet

private theorem baseFormDomain_center : S.chart b ∈ baseFormDomain P C S := by
  refine ⟨S.chart.map_source S.center, ?_⟩
  change S.chart.symm (S.chart b) ∈ (P.chart b).baseSet
  rw [S.chart.left_inv S.center]
  exact P.covers b

private def scalarCoefficient (z : ℂ) : G.model :=
  C.lieFrame (a.coeff (C.index b) (S.chart.symm z) 1)

private theorem scalarCoefficient_holomorphic :
    DifferentiableOn ℂ (scalarCoefficient P C S a) (baseFormDomain P C S) := by
  intro z hz
  have hb := C.contains b (S.chart.symm z) hz.2
  have ha := (a.hol (C.index b)).mdifferentiableAt ((O (C.index b)).isOpen.mem_nhds hb)
  have hd := S.formInverseHolomorphic.mdifferentiableAt (S.chart.open_target.mem_nhds hz.1)
  have h := (ha.comp z hd).differentiableAt
  exact (C.lieFrame.toContinuousLinearMap.differentiableAt.comp z
    ((ContinuousLinearMap.apply ℂ L (1 : ℂ)).differentiableAt.comp z h)).differentiableWithinAt

private theorem baseFrame_inverseChart {z : ℂ} (hz : z ∈ baseFormDomain P C S) :
    C.baseFrame b (S.chart.symm z) (mfderiv IC J(B) S.chart.symm z (1 : ℂ)) = 1 := by
  let e := S.chart
  have hx := e.map_target hz.1
  erw [S.frame_agrees _ hx hz.2]
  have hg : (e : B.carrier → ℂ) ∘ e.symm =ᶠ[𝓝 z] id :=
    (show ∀ᶠ w in 𝓝 z, w ∈ e.target from e.open_target.mem_nhds hz.1).mono
      fun w hw => e.right_inv hw
  have h := hg.mfderiv_eq (I := IC) (I' := IC)
  rw [mfderiv_comp z (S.nativeHolomorphic.mdifferentiableAt hx)
    (S.nativeHolomorphic.mdifferentiableAt_symm hz.1), mfderiv_id] at h
  exact congrArg (fun M : ℂ →L[ℂ] ℂ => M 1) h

/-- The group-coordinate ODE has a holomorphic right-hand side when the
scalar coordinates induce the tangent frames of the given connection forms.
The group chart is taken at the identity. -/
def BaseFormChart.complexEquationCharts :
    ComplexEquationCharts P (P.coefficientsOfForms C a) b := by
  let d : OpenPartialHomeomorph G.carrier G.model := chartAt G.model (1 : G.carrier)
  have h₁ : (1 : G.carrier) ∈ d.source := mem_chart_source _ _
  have hd : d.MDifferentiable J(G) 𝓘(ℂ,G.model) := mdifferentiable_chart (1 : G.carrier)
  let U := baseFormDomain P C S ×ˢ rightChartDomain d
  have openU : IsOpen U := (baseFormDomain_open P C S).prod (P.rightChartDomain_open d)
  refine ⟨S.chart, d, S.nativeHolomorphic, hd, S.center, h₁, U, openU,
    ⟨baseFormDomain_center P C S, rightChartDomain_center d h₁⟩, ?_⟩
  let D : G.model →L[ℂ] G.model := mfderiv J(G) 𝓘(ℂ,G.model) d 1
  let F := scalarCoefficient P C S a
  let body (q : ℂ × G.model) :=
    fderiv ℂ (multiplyInChart d) (d 1, q.2) (D (F q.1), 0)
  have jac := MultiComplexRegularity.differentiableOn_jacobian
    (P.multiplicationDomain_open d) (P.multiplyInChart_holomorphic d hd)
  have hbody : DifferentiableOn ℂ body U := by
    intro q hq
    have hj := jac.differentiableAt ((P.multiplicationDomain_open d).mem_nhds hq.2)
    have darg : DifferentiableAt ℂ (fun q : ℂ × G.model => (d 1, q.2)) q :=
      (differentiableAt_const _).prodMk differentiableAt_snd
    have hF := (scalarCoefficient_holomorphic P C S a).differentiableAt
      ((baseFormDomain_open P C S).mem_nhds hq.1)
    have hv : DifferentiableAt ℂ (fun q : ℂ × G.model => (D (F q.1), (0 : G.model))) q :=
      (D.differentiableAt.comp q (hF.comp q differentiableAt_fst)).prodMk (differentiableAt_const _)
    exact ((hj.comp q darg).clm_apply hv).differentiableWithinAt
  refine hbody.congr ?_
  intro q hq
  change mfderiv J(G) 𝓘(ℂ,G.model) d (d.symm q.2)
    (rightTangent G (d.symm q.2) (C.lieFrame (a.coeff (C.index b) (S.chart.symm q.1)
      (C.baseFrame b (S.chart.symm q.1) (mfderiv IC J(B) S.chart.symm q.1 (1 : ℂ)))))) = body q
  rw [baseFrame_inverseChart P C S hq.1]
  exact P.chartRightTangent_eq_fderiv d hd h₁ hq.2 (F q.1)


/-- The complete principal connection determined by the actual holomorphic
forms in compatible scalar base charts. -/
def completePrincipalOfBaseFormCharts
    (charts : ∀ b, BaseFormChart P C b) :
    Σ Y : CompleteBundle B, Y.PrincipalRightAction (G := G.carrier) :=
  P.completePrincipalOfComplexEquations (P.coefficientsOfForms C a)
    (fun b => BaseFormChart.complexEquationCharts P C (charts b) a)

end Forms

end NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry
