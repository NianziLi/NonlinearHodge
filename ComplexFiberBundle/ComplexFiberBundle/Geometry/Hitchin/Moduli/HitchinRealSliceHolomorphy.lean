import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinRestrictedJointSlice
import ComplexFiberBundle.Cohomology.Dolbeault.DolbeaultKernelCriterion

/-! # Complex quotient coordinates from real local products -/

noncomputable section

open Filter Set
open scoped ContDiff Manifold Topology

namespace NonlinearHodge.PaperGeometry.HitchinSlice

variable {E U V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedSpace ℝ U] [IsScalarTower ℝ ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

omit [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ V] in
/-- A real quotient differential commutes with i on solution
tangents when its kernel there is a complex subspace and it has a
complex-linear slice as a right inverse. -/
theorem label_commutes_I_on_tangent
    (L : E →L[ℝ] V) (S : V →L[ℂ] E) (tangent vertical : Submodule ℂ E)
    (slice_tangent : ∀ v, S v ∈ tangent) (split : ∀ v, L (S v) = v)
    (kernel : ∀ z ∈ tangent, L z = 0 ↔ z ∈ vertical)
    {z : E} (hz : z ∈ tangent) :
    L (Complex.I • z) = Complex.I • L z := by
  let w := z - S (L z)
  have hw : w ∈ tangent := tangent.sub_mem hz (slice_tangent _)
  have zero : L w = 0 := by simp [w, split]
  have hwI : Complex.I • w ∈ vertical := vertical.smul_mem _ ((kernel w hw).1 zero)
  have zeroI := (kernel (Complex.I • w) (tangent.smul_mem _ hw)).2 hwI
  have eq : Complex.I • w = Complex.I • z - S (Complex.I • L z) := by
    rw [show w = z - S (L z) from rfl, smul_sub, map_smul]
  rw [eq, map_sub, split] at zeroI
  exact sub_eq_zero.mp zeroI

/-- The transition from a complex solution slice to a real quotient
label is complex differentiable. The label only has to be complex
linear along the solution tangent. -/
theorem differentiableAt_transition_of_complex_verticalKernel
    {slice : U → E} {label : E → V} {x : U}
    (hs : DifferentiableAt ℂ slice x) (hl : DifferentiableAt ℝ label (slice x))
    (lift : V →L[ℂ] E) (tangent vertical : Submodule ℂ E)
    (slice_tangent : ∀ v, lift v ∈ tangent)
    (split : ∀ v, fderiv ℝ label (slice x) (lift v) = v)
    (kernel : ∀ z ∈ tangent, fderiv ℝ label (slice x) z = 0 ↔ z ∈ vertical)
    (mapsTo : ∀ u, fderiv ℂ slice x u ∈ tangent) :
    DifferentiableAt ℂ (label ∘ slice) x := by
  let L := fderiv ℝ label (slice x)
  let S := fderiv ℂ slice x
  have hS : HasFDerivAt slice (S.restrictScalars ℝ) x := hs.hasFDerivAt.restrictScalars ℝ
  have h := hl.hasFDerivAt.comp x hS
  apply LocalDolbeault.differentiableAt_of_dbar_eq_zero h.differentiableAt
  rw [LocalDolbeault.dbar, h.fderiv]
  apply ContinuousLinearMap.ext
  intro w
  rw [LocalDolbeault.antiPart_apply, ContinuousLinearMap.zero_apply]
  change (2 : ℂ)⁻¹ • (L (S w) + Complex.I • L (S (Complex.I • w))) = 0
  rw [map_smul, label_commutes_I_on_tangent L lift tangent vertical slice_tangent split kernel (mapsTo w),
    smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]

/-- A right inverse for the real quotient derivative is obtained by
differentiating the identity on a holomorphic local section. This is
the transition calculation in CTW's proof of Theorem 4.6. -/
theorem differentiableAt_realLabel_sliceTransition
    {source : U → E} {target : V → E} {label : E → V} {x : U} {y : V}
    (same : source x = target y)
    (hs : DifferentiableAt ℂ source x) (ht : DifferentiableAt ℂ target y)
    (hl : DifferentiableAt ℝ label (target y))
    (right_inverse : label ∘ target =ᶠ[𝓝 y] id)
    (tangent vertical : Submodule ℂ E)
    (source_tangent : ∀ u, fderiv ℂ source x u ∈ tangent)
    (target_tangent : ∀ v, fderiv ℂ target y v ∈ tangent)
    (kernel : ∀ z ∈ tangent, fderiv ℝ label (target y) z = 0 ↔ z ∈ vertical) :
    DifferentiableAt ℂ (label ∘ source) x := by
  have d := hl.hasFDerivAt.comp y (ht.hasFDerivAt.restrictScalars ℝ)
  have dId : HasFDerivAt id (ContinuousLinearMap.id ℝ V) y := hasFDerivAt_id y
  have right := d.unique (dId.congr_of_eventuallyEq right_inverse)
  refine differentiableAt_transition_of_complex_verticalKernel hs (same.symm ▸ hl)
    (fderiv ℂ target y) tangent vertical target_tangent ?_ ?_ source_tangent
  · intro v
    rw [same]
    exact DFunLike.congr_fun right v
  · simpa only [same] using kernel

/-- A real C¹ transition which is complex differentiable at every
point of the overlap is complex C¹. Restriction of scalars on its
derivative is an isometric embedding. -/
theorem contDiffOn_one_of_realSmooth_of_complexDifferentiable
    {f : U → V} {s : Set U} (open_s : IsOpen s)
    (realSmooth : ContDiffOn ℝ 1 f s) (complexDifferentiable : DifferentiableOn ℂ f s) :
    ContDiffOn ℂ 1 f s := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiffOn_succ_iff_fderivWithin open_s.uniqueDiffOn]
  refine ⟨complexDifferentiable, by simp, ?_⟩
  rw [contDiffOn_zero]
  let read := ContinuousLinearMap.restrictScalarsIsometry ℂ U V ℝ ℝ
  have eq : EqOn (read ∘ fderivWithin ℂ f s) (fderivWithin ℝ f s) s := by
    intro x hx
    have h := (complexDifferentiable x hx).differentiableAt (open_s.mem_nhds hx)
    rw [Function.comp_apply, fderivWithin_eq_fderiv (open_s.uniqueDiffOn x hx) h,
      fderivWithin_eq_fderiv (open_s.uniqueDiffOn x hx) (h.restrictScalars ℝ)]
    exact (h.fderiv_restrictScalars ℝ).symm
  exact (read.isometry.isEmbedding.continuousOn_iff).2
    ((realSmooth.continuousOn_fderivWithin open_s.uniqueDiffOn le_rfl).congr eq)

/-- The C¹ criterion can be used at a chart center once complex
differentiability holds on a neighborhood. -/
theorem contDiffAt_one_of_realSmooth_of_eventually_complexDifferentiable
    {f : U → V} {x : U} (realSmooth : ContDiffAt ℝ 1 f x)
    (complexNear : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z) :
    ContDiffAt ℂ 1 f x := by
  obtain ⟨s, hs, open_s, hx⟩ :=
    eventually_nhds_iff.mp ((realSmooth.eventually (by simp)).and complexNear)
  have hr : ContDiffOn ℝ 1 f s := fun y hy => (hs y hy).1.contDiffWithinAt
  have hc : DifferentiableOn ℂ f s := fun y hy => (hs y hy).2.differentiableWithinAt
  exact (contDiffOn_one_of_realSmooth_of_complexDifferentiable open_s hr hc).contDiffAt (open_s.mem_nhds hx)

omit [IsScalarTower ℝ ℂ E] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
/-- The orbit directions are the kernel of the label on the solution
tangent, as read off from the differential of a real local product. -/
theorem realLabel_kernel_of_differential_product
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (productDerivative : G × V →L[ℝ] E) (labelDerivative : E →L[ℝ] V)
    (tangent vertical : Submodule ℂ E)
    (onto : ∀ z ∈ tangent, ∃ p, productDerivative p = z)
    (vertical_range : ∀ z, z ∈ vertical ↔ ∃ g, productDerivative (g,0) = z)
    (label_formula : ∀ p, labelDerivative (productDerivative p) = p.2)
    (z : E) (hz : z ∈ tangent) :
    labelDerivative z = 0 ↔ z ∈ vertical := by
  rw [vertical_range]
  constructor
  · intro zero
    obtain ⟨⟨g,v⟩, hg⟩ := onto z hz
    have hv : v = 0 := (label_formula (g,v)).symm.trans (hg.symm ▸ zero)
    exact ⟨g, hv ▸ hg⟩
  · rintro ⟨g,rfl⟩
    exact label_formula (g,0)

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℝ U] [IsScalarTower ℝ ℂ U]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
/-- A complex differentiable map into solutions has derivative in
the equation kernel. This also applies to the implicit retraction
onto the solution space. -/
theorem fderiv_mapsTo_equationKernel
    {f : U → E} {equations : E → V} {x : U}
    (hf : DifferentiableAt ℂ f x) (hEq : DifferentiableAt ℂ equations (f x))
    (solved : equations ∘ f =ᶠ[𝓝 x] fun _ => 0) (u : U) :
    fderiv ℂ f x u ∈ (fderiv ℂ equations (f x)).ker := by
  have deriv := hEq.hasFDerivAt.comp x hf.hasFDerivAt
  have const := (hasFDerivAt_const (𝕜 := ℂ) (0 : V) x).congr_of_eventuallyEq solved
  exact DFunLike.congr_fun (deriv.unique const) u

/-- Complex differentiability of the retracted label follows on the
whole germ from the translated slices. The group element used to
translate the slice is fixed when taking this complex derivative. -/
theorem SolutionProductGerm.retracted_label_eventually_differentiableAt
    {G Y : Type*} [NormedAddCommGroup G]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {action : G × E → E} {equations : E → Y} {x : E}
    (R : SolutionProductGerm (U := U) action (fun z => equations z = 0) x)
    (retraction : E → E) (center : retraction x = x)
    (retraction_holomorphic : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ retraction z)
    (retraction_solves : ∀ᶠ z in 𝓝 x, equations (retraction z) = 0)
    (equation_holomorphic : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ equations z)
    (realLabel : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ (fun y => (R.coordinates y).2) z)
    (fixed_action_holomorphic : ∀ᶠ p : G × U in 𝓝 0,
      DifferentiableAt ℂ (fun u => action (p.1, R.sectionMap u)) p.2)
    (verticalKernel : ∀ᶠ z in 𝓝 x, equations z = 0 →
      ∃ vertical : Submodule ℂ E,
        ∀ v ∈ (fderiv ℂ equations z).ker,
          fderiv ℝ (fun y => (R.coordinates y).2) z v = 0 ↔ v ∈ vertical) :
    ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ (fun y => (R.coordinates (retraction y)).2) z := by
  let label : E → U := fun z => (R.coordinates z).2
  have near : Tendsto retraction (𝓝 x) (𝓝 x) := by
    simpa only [center] using retraction_holomorphic.self_of_nhds.continuousAt.tendsto
  have coordinates_near : Tendsto (R.coordinates ∘ retraction) (𝓝 x) (𝓝 0) := by
    simpa only [R.coordinates_at, Prod.zero_eq_mk] using R.coordinates_continuous.self_of_nhds.tendsto.comp near
  obtain ⟨W, hW, openW, origin⟩ := eventually_nhds_iff.mp (R.parametrizes.and fixed_action_holomorphic)
  obtain ⟨S, hS, openS, baseS⟩ := eventually_nhds_iff.mp retraction_solves
  filter_upwards [openS.mem_nhds baseS, retraction_holomorphic, near.eventually R.covers,
    near.eventually equation_holomorphic, near.eventually realLabel, near.eventually verticalKernel,
    coordinates_near.eventually (openW.mem_nhds origin)] with z hz hol cover EqHol labelReal ker inW
  let p := R.coordinates (retraction z)
  let target : U → E := fun u => action (p.1, R.sectionMap u)
  have atW : p ∈ W := inW
  have same : retraction z = target p.2 := (cover (hS z hz)).symm
  have nearTarget : Tendsto (fun u : U => (p.1,u)) (𝓝 p.2) (𝓝 p) :=
    continuousAt_const.prodMk continuousAt_id
  have right_inverse : label ∘ target =ᶠ[𝓝 p.2] id := by
    filter_upwards [nearTarget.eventually (openW.mem_nhds atW)] with u hu
    exact congrArg Prod.snd (hW (p.1,u) hu).1.2
  have solved_source : equations ∘ retraction =ᶠ[𝓝 z] fun _ => 0 :=
    (show ∀ᶠ w in 𝓝 z, w ∈ S from openS.mem_nhds hz).mono fun w hw => hS w hw
  have solved_target : equations ∘ target =ᶠ[𝓝 p.2] fun _ => 0 := by
    filter_upwards [nearTarget.eventually (openW.mem_nhds atW)] with u hu
    exact (hW (p.1,u) hu).1.1
  obtain ⟨vertical, hker⟩ := ker (hS z hz)
  have htarget : DifferentiableAt ℂ target p.2 := (hW p atW).2
  refine differentiableAt_realLabel_sliceTransition (source := retraction) (target := target)
    (label := label) same hol htarget (same ▸ labelReal) right_inverse
    ((fderiv ℂ equations (retraction z)).ker) vertical
    (fderiv_mapsTo_equationKernel hol EqHol solved_source) ?_ ?_
  · rw [same]
    exact fderiv_mapsTo_equationKernel htarget (same ▸ EqHol) solved_target
  · simpa only [← same] using hker

section ReplaceLabel

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  {action : G × E → E} {solution : E → Prop} {x : E}

omit [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℂ U]
  [NormedSpace ℝ U] [IsScalarTower ℝ ℂ U] [NormedSpace ℂ G] in
/-- Replacing the slice label by an extension that agrees on solutions
preserves the local gauge product and its group coordinate. -/
theorem SolutionProductGerm.exists_with_label
    (R : SolutionProductGerm (U := U) action solution x) (hx : solution x)
    (label : E → U)
    (agrees : ∀ᶠ z in 𝓝 x, solution z → label z = (R.coordinates z).2)
    (continuous : ∀ᶠ z in 𝓝 x, ContinuousAt label z)
    (actionNear : Tendsto (fun p : G × U => action (p.1, R.sectionMap p.2)) (𝓝 0) (𝓝 x)) :
    ∃ R' : SolutionProductGerm (U := U) action solution x,
      R'.sectionMap = R.sectionMap ∧ ∀ z, (R'.coordinates z).2 = label z := by
  let coordinates : E → G × U := fun z => ((R.coordinates z).1, label z)
  refine ⟨{
    coordinates := coordinates
    sectionMap := R.sectionMap
    coordinates_at := ?_
    section_at := R.section_at
    coordinates_continuous := ?_
    section_continuous := R.section_continuous
    covers := ?_
    parametrizes := ?_
  }, rfl, fun _ => rfl⟩
  · simp only [coordinates, agrees.self_of_nhds hx, Prod.eta, R.coordinates_at]
  · filter_upwards [R.coordinates_continuous, continuous] with z h₁ h₂
    exact (h₁.fst.prodMk h₂ : ContinuousAt coordinates z)
  · filter_upwards [R.covers, agrees] with z cover label_eq hz
    change action ((R.coordinates z).1, R.sectionMap (label z)) = z
    rw [label_eq hz]
    exact cover hz
  · filter_upwards [R.parametrizes, actionNear.eventually agrees] with p hp eq
    refine ⟨hp.1, ?_⟩
    change ((R.coordinates (action (p.1, R.sectionMap p.2))).1,
      label (action (p.1, R.sectionMap p.2))) = p
    rw [eq hp.1, Prod.eta, hp.2]

variable {Q : Type*} [Group Q] [TopologicalSpace Q] [MulAction Q (Subtype solution)]
  [ProperSMul Q (Subtype solution)]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℝ U] [IsScalarTower ℝ ℂ U]
  [NormedSpace ℂ G] in
/-- The real local gauge product supplies a complex orbit chart once
the solution label admits a holomorphic extension, for example by
composition with the implicit solution retraction. -/
theorem SolutionProductGerm.exists_manifold_orbit_chart_of_complex_label
    (R : SolutionProductGerm (U := U) action solution x) (hx : solution x)
    (label : E → U)
    (agrees : ∀ᶠ z in 𝓝 x, solution z → label z = (R.coordinates z).2)
    (holomorphic : ∀ᶠ z in 𝓝 x, ContDiffAt ℂ 1 label z)
    (sectionHol : ∀ᶠ u in 𝓝 (0 : U), ContDiffAt ℂ 1 R.sectionMap u)
    (actionNear : Tendsto (fun p : G × U => action (p.1, R.sectionMap p.2)) (𝓝 0) (𝓝 x))
    (groupChart : OpenPartialHomeomorph Q G) (one_mem : (1 : Q) ∈ groupChart.source)
    (chart_one : groupChart 1 = 0) (identity : ∀ z, action (0,z) = z)
    (compatible : ∀ a ∈ groupChart.target, ∀ z : Subtype solution,
      (groupChart.symm a • z : Subtype solution).val = action (a,z.val))
    (freeAt : ∀ g : Q, g • (⟨x,hx⟩ : Subtype solution) = ⟨x,hx⟩ → g = 1) :
    ∃ chart : ManifoldOrbitChart (E := E) 1 Q solution U,
      orbitMk (G := Q) (⟨x,hx⟩ : Subtype solution) ∈ chart.chart.source := by
  obtain ⟨S, sec, coord⟩ := R.exists_with_label hx label agrees
    (holomorphic.mono fun _ h => h.continuousAt) actionNear
  refine S.exists_manifold_orbit_chart hx ?_ ?_ groupChart one_mem chart_one identity compatible freeAt
  · rw [sec]
    exact sectionHol.mono fun _ h => h.contMDiffAt
  · simpa only [coord] using holomorphic.mono fun _ h => h.contMDiffAt

omit [NormedSpace ℂ G] in
/-- Use the holomorphic implicit retraction to extend the real label
off the solution set, and then construct the complex orbit chart. -/
theorem SolutionProductGerm.exists_manifold_orbit_chart_of_retraction
    (R : SolutionProductGerm (U := U) action solution x) (hx : solution x)
    (r : E → E)
    (retracts : ∀ᶠ z in 𝓝 x, solution z → r z = z)
    (realSmooth : ContDiffAt ℝ 1 (fun z => (R.coordinates (r z)).2) x)
    (complexNear : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ (fun w => (R.coordinates (r w)).2) z)
    (sectionHol : ∀ᶠ u in 𝓝 (0 : U), ContDiffAt ℂ 1 R.sectionMap u)
    (actionNear : Tendsto (fun p : G × U => action (p.1, R.sectionMap p.2)) (𝓝 0) (𝓝 x))
    (groupChart : OpenPartialHomeomorph Q G) (one_mem : (1 : Q) ∈ groupChart.source)
    (chart_one : groupChart 1 = 0) (identity : ∀ z, action (0,z) = z)
    (compatible : ∀ a ∈ groupChart.target, ∀ z : Subtype solution,
      (groupChart.symm a • z : Subtype solution).val = action (a,z.val))
    (freeAt : ∀ g : Q, g • (⟨x,hx⟩ : Subtype solution) = ⟨x,hx⟩ → g = 1) :
    ∃ chart : ManifoldOrbitChart (E := E) 1 Q solution U,
      orbitMk (G := Q) (⟨x,hx⟩ : Subtype solution) ∈ chart.chart.source := by
  have h := contDiffAt_one_of_realSmooth_of_eventually_complexDifferentiable realSmooth complexNear
  exact R.exists_manifold_orbit_chart_of_complex_label hx (fun z => (R.coordinates (r z)).2)
    (retracts.mono fun z hz hsol => congrArg (fun w => (R.coordinates w).2) (hz hsol))
    (h.eventually (by decide)) sectionHol actionNear groupChart one_mem chart_one identity compatible
    freeAt

end ReplaceLabel

section RealOrbit

variable {G Y Q : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Group Q] [TopologicalSpace Q]
  {action : G × E → E} {equations : E → Y} {x : E}
  [MulAction Q (Subtype fun z => equations z = 0)]
  [ProperSMul Q (Subtype fun z => equations z = 0)]

/-- The regular quotient chart from the real local product and a
holomorphic implicit retraction. Complex invariance of the vertical
kernel is used only along solutions. -/
theorem SolutionProductGerm.exists_manifold_orbit_chart_of_real_product
    (R : SolutionProductGerm (U := U) action (fun z => equations z = 0) x) (hx : equations x = 0)
    (r : E → E) (center : r x = x)
    (retracts : ∀ᶠ z in 𝓝 x, equations z = 0 → r z = z)
    (solved : ∀ᶠ z in 𝓝 x, equations (r z) = 0)
    (retractSmooth : ContDiffAt ℂ 1 r x)
    (equationSmooth : ContDiffAt ℂ 1 equations x)
    (productCoordinates : ContDiffAt ℝ 1 R.coordinates x)
    (sectionHol : ContDiffAt ℂ 1 R.sectionMap 0)
    (fixedActionHol : ∀ᶠ p : G × U in 𝓝 0,
      DifferentiableAt ℂ (fun u => action (p.1, R.sectionMap u)) p.2)
    (verticalKernel : ∀ᶠ z in 𝓝 x, equations z = 0 →
      ∃ vertical : Submodule ℂ E, ∀ v ∈ (fderiv ℂ equations z).ker,
        fderiv ℝ (fun y => (R.coordinates y).2) z v = 0 ↔ v ∈ vertical)
    (actionNear : Tendsto (fun p : G × U => action (p.1, R.sectionMap p.2)) (𝓝 0) (𝓝 x))
    (groupChart : OpenPartialHomeomorph Q G) (one_mem : (1 : Q) ∈ groupChart.source)
    (chart_one : groupChart 1 = 0) (identity : ∀ z, action (0,z) = z)
    (compatible : ∀ a ∈ groupChart.target, ∀ z : Subtype (fun z => equations z = 0),
      (groupChart.symm a • z : Subtype (fun z => equations z = 0)).val = action (a,z.val))
    (freeAt : ∀ g : Q, g • (⟨x,hx⟩ : Subtype (fun z => equations z = 0)) = ⟨x,hx⟩ → g = 1) :
    ∃ chart : ManifoldOrbitChart (E := E) 1 Q (fun z => equations z = 0) U,
      orbitMk (G := Q) ⟨x,hx⟩ ∈ chart.chart.source := by
  have hAt : ContDiffAt ℝ 1 R.coordinates (r x) := center.symm ▸ productCoordinates
  have realSmooth : ContDiffAt ℝ 1 (fun z => (R.coordinates (r z)).2) x :=
    (hAt.comp x (retractSmooth.restrict_scalars ℝ)).snd
  have retractionNear := (retractSmooth.eventually (by decide)).mono
    fun _ h => h.differentiableAt one_ne_zero
  have equationsNear := (equationSmooth.eventually (by decide)).mono
    fun _ h => h.differentiableAt one_ne_zero
  have realNear := (productCoordinates.eventually (by decide)).mono
    fun _ h => h.snd.differentiableAt one_ne_zero
  have complexNear := R.retracted_label_eventually_differentiableAt r center retractionNear solved
    equationsNear realNear fixedActionHol verticalKernel
  exact R.exists_manifold_orbit_chart_of_retraction hx r retracts realSmooth complexNear
    (sectionHol.eventually (by decide)) actionNear groupChart one_mem chart_one identity compatible
    freeAt

end RealOrbit

end NonlinearHodge.PaperGeometry.HitchinSlice
