import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinRealSliceHolomorphy
import ComplexFiberBundle.Geometry.GaugeTheory.HitchinInfinitesimalAutomorphism
import Mathlib.Analysis.Normed.Ring.Units

/-! # Solution tangents and the vertical kernel in a joint slice -/

noncomputable section

open Filter Set
open scoped ContDiff Manifold Topology

namespace NonlinearHodge.PaperGeometry.HitchinSlice.HilbertDeformation

variable {G E Y : Type*}
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (D : HilbertDeformation (𝕜 := ℂ) G E Y)

/-- A vector with zero kernel label lies in the normal summand. -/
theorem exists_normal_of_kernelLabel_eq_zero {v : E} (zero : D.kernelLabel v = 0) :
    ∃ q : D.Normal, (q : E) = v := by
  let p := D.kernelNormalCoordinates.symm v
  have hp : D.kernelNormalCoordinates p = v := D.kernelNormalCoordinates.apply_symm_apply v
  have h₁ : p.1 = 0 := by
    rw [← D.kernelLabel_kernelNormalCoordinates p, hp, zero]
  exact ⟨p.2, by
    rw [← hp, D.kernelNormalCoordinates_apply, h₁, map_zero, zero_add]⟩

omit [CompleteSpace G] in
variable [CompleteSpace Y] in
/-- The derivative remains injective on the reference normal space
near the center, since its conjugate by the normal residual is near
the identity in the algebra of bounded endomorphisms. -/
theorem eventually_normalDerivative_injective
    {equations : E → Y} (smooth : ContDiffAt ℂ 1 equations 0)
    (derivative : HasFDerivAt equations D.residual 0) :
    ∀ᶠ z in 𝓝 (0 : E), Function.Injective
      ((fderiv ℂ equations z).comp D.Normal.subtypeL) := by
  have df : ContinuousAt (fderiv ℂ equations) (0 : E) := by
    obtain ⟨s, hs, open_s, h₀⟩ := eventually_nhds_iff.mp (smooth.eventually (by decide))
    have smoothOn : ContDiffOn ℂ 1 equations s := fun z hz => (hs z hz).contDiffWithinAt
    have eq : EqOn (fderiv ℂ equations) (fderivWithin ℂ equations s) s := by
      intro z hz
      exact (fderivWithin_eq_fderiv (open_s.uniqueDiffOn z hz)
        ((hs z hz).differentiableAt (by norm_num))).symm
    exact ((smoothOn.continuousOn_fderivWithin open_s.uniqueDiffOn le_rfl).congr eq).continuousAt
      (open_s.mem_nhds h₀)
  let readNormal := (ContinuousLinearMap.compL ℂ D.Normal E Y).flip D.Normal.subtypeL
  let compare := ContinuousLinearMap.compL ℂ D.Normal Y D.Normal D.normalResidual.symm.toContinuousLinearMap
  let normalized := (compare.comp readNormal) ∘ fderiv ℂ equations
  have hc : ContinuousAt normalized 0 := (compare.comp readNormal).continuous.continuousAt.comp df
  have h₀ : normalized 0 = 1 := by
    apply ContinuousLinearMap.ext
    intro w
    change D.normalResidual.symm (fderiv ℂ equations 0 (w : E)) = w
    rw [derivative.fderiv, ← D.normalResidual_apply, D.normalResidual.symm_apply_apply]
  have units : ∀ᶠ z in 𝓝 0, IsUnit (normalized z) :=
    hc.eventually (Units.isOpen.eventually_mem (x := normalized 0) (by
      change IsUnit (normalized 0)
      rw [h₀]
      exact isUnit_one))
  filter_upwards [units] with z hz
  obtain ⟨a, ha⟩ := hz
  intro u v eq
  have h : (a : D.Normal →L[ℂ] D.Normal) u = (a : D.Normal →L[ℂ] D.Normal) v := by
    rw [ha]
    exact congrArg D.normalResidual.symm eq
  have cancel (w : D.Normal) :
      (a⁻¹ : (D.Normal →L[ℂ] D.Normal)ˣ).val ((a : D.Normal →L[ℂ] D.Normal) w) = w := by
    exact DFunLike.congr_fun (congrArg Units.val (inv_mul_cancel a)) w
  exact (cancel u).symm.trans ((congrArg (a⁻¹).val h).trans (cancel v))

namespace ImplicitSolutionChart

variable {D} {n : WithTop ℕ∞} {equations : E → Y}
  (P : D.ImplicitSolutionChart n equations)

/-- At a nearby solution the derivative of the complex retraction is
the identity on the equation kernel. The kernel label is unchanged
under the retraction, and the derivative is injective on the normal
space. -/
theorem eventually_fderiv_retraction_eq_self_iff
    [CompleteSpace Y] (hn : 1 ≤ n) (hEq : ContDiffAt ℂ 1 equations 0)
    (equationDerivative : HasFDerivAt equations D.residual 0) :
    ∀ᶠ z in 𝓝 (0 : E), equations z = 0 → ∀ v : E,
      fderiv ℂ P.solutionRetraction z v = v ↔ fderiv ℂ equations z v = 0 := by
  obtain ⟨S, hS, openS, h₀⟩ := eventually_nhds_iff.mp P.solutionRetraction_solves
  have retractNear : ∀ᶠ z in 𝓝 (0 : E), DifferentiableAt ℂ P.solutionRetraction z :=
    (P.solutionRetraction_contDiffAt.of_le hn).eventually (by decide) |>.mono
      (fun _ h => h.differentiableAt (by norm_num))
  have eqNear : ∀ᶠ z in 𝓝 (0 : E), DifferentiableAt ℂ equations z :=
    (hEq.eventually (by decide)).mono fun _ h => h.differentiableAt (by norm_num)
  filter_upwards [openS.mem_nhds h₀, retractNear, eqNear,
    P.solutionRetraction_eq_on_solutions, D.eventually_normalDerivative_injective hEq equationDerivative]
    with z hz dr dEq retract inj solved v
  have center : P.solutionRetraction z = z := retract solved
  have dEq' : DifferentiableAt ℂ equations (P.solutionRetraction z) := center.symm ▸ dEq
  have solvedNear : equations ∘ P.solutionRetraction =ᶠ[𝓝 z] fun _ => 0 :=
    (show ∀ᶠ w in 𝓝 z, w ∈ S from openS.mem_nhds hz).mono fun w hw => hS w hw
  have tangent : fderiv ℂ equations z (fderiv ℂ P.solutionRetraction z v) = 0 := by
    have h := fderiv_mapsTo_equationKernel dr dEq' solvedNear v
    change fderiv ℂ equations (P.solutionRetraction z) (fderiv ℂ P.solutionRetraction z v) = 0 at h
    rwa [center] at h
  have labelEq : D.kernelLabel ∘ P.solutionRetraction = ⇑D.kernelLabel :=
    funext fun w => P.left (D.kernelLabel w)
  have derivLabel := D.kernelLabel.hasFDerivAt.comp z dr.hasFDerivAt
  rw [labelEq] at derivLabel
  have projected : D.kernelLabel (fderiv ℂ P.solutionRetraction z v) = D.kernelLabel v :=
    DFunLike.congr_fun (derivLabel.unique D.kernelLabel.hasFDerivAt) v
  constructor
  · intro h
    exact h ▸ tangent
  · intro inKernel
    have zeroLabel : D.kernelLabel (v - fderiv ℂ P.solutionRetraction z v) = 0 := by
      rw [map_sub, projected, sub_self]
    obtain ⟨q, hq⟩ := D.exists_normal_of_kernelLabel_eq_zero zeroLabel
    have zeroNormal : ((fderiv ℂ equations z).comp D.Normal.subtypeL) q =
        ((fderiv ℂ equations z).comp D.Normal.subtypeL) 0 := by
      rw [map_zero]
      change fderiv ℂ equations z (q : E) = 0
      rw [hq, map_sub, inKernel, tangent, sub_zero]
    have zeroDiff : v - fderiv ℂ P.solutionRetraction z v = 0 := by
      rw [← hq, inj zeroNormal, Submodule.coe_zero]
    exact (sub_eq_zero.mp zeroDiff).symm

end ImplicitSolutionChart

end NonlinearHodge.PaperGeometry.HitchinSlice.HilbertDeformation

namespace NonlinearHodge.PaperGeometry.HitchinSlice

variable {G E U Y : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- The real slice label kills precisely the group directions on the
solution tangent. The action is differentiated only after restriction
to the slice. Surjectivity onto the equation kernel follows by
differentiating the inverse chart on the implicit retraction. -/
theorem SolutionProductGerm.eventually_kernel_label_eq_groupDerivative
    {action : G × E → E} {equations : E → Y} {x : E}
    (R : SolutionProductGerm (U := U) action (fun z => equations z = 0) x)
    (r : E → E) (center : r x = x)
    (retract_smooth : ContDiffAt ℂ 1 r x)
    (retract_solves : ∀ᶠ z in 𝓝 x, equations (r z) = 0)
    (retract_fixes : ∀ᶠ z in 𝓝 x, equations z = 0 → r z = z)
    (retract_tangent : ∀ᶠ z in 𝓝 x, equations z = 0 → ∀ v : E,
      fderiv ℂ equations z v = 0 → fderiv ℂ r z v = v)
    (coord_smooth : ContDiffAt ℝ 1 R.coordinates x)
    (action_smooth : ContDiffAt ℝ 1 (fun p : G × U => action (p.1, R.sectionMap p.2)) 0) :
    ∀ᶠ z in 𝓝 x, equations z = 0 → ∀ v : E, fderiv ℂ equations z v = 0 →
      (fderiv ℝ (fun y => (R.coordinates y).2) z v = 0 ↔
        ∃ g : G, fderiv ℝ (fun p : G × U => action (p.1, R.sectionMap p.2))
          (R.coordinates z) (g,0) = v) := by
  let acted : G × U → E := fun p => action (p.1, R.sectionMap p.2)
  have nearRet : Tendsto r (𝓝 x) (𝓝 x) := by
    simpa only [center] using retract_smooth.continuousAt.tendsto
  have nearCoord : Tendsto R.coordinates (𝓝 x) (𝓝 0) := by
    simpa only [R.coordinates_at] using! coord_smooth.continuousAt.tendsto
  have coverGerm : acted ∘ R.coordinates ∘ r =ᶠ[𝓝 x] r := by
    filter_upwards [nearRet.eventually R.covers, retract_solves] with z h hEq
    exact h hEq
  have parametrizesGerm : R.coordinates ∘ acted =ᶠ[𝓝 (0 : G × U)] id :=
    R.parametrizes.mono fun _ h => h.2
  have derivAct := nearCoord.eventually
    ((action_smooth.eventually (by decide)).mono fun _ h => h.differentiableAt (by norm_num))
  have derivCoords := (coord_smooth.eventually (by decide)).mono fun _ h => h.differentiableAt (by norm_num)
  have derivRetract := (retract_smooth.eventually (by decide)).mono fun _ h => h.differentiableAt (by norm_num)
  filter_upwards [R.covers, coverGerm.eventuallyEq_nhds, nearCoord.eventually parametrizesGerm.eventuallyEq_nhds,
    derivAct, derivCoords, derivRetract, retract_tangent, retract_fixes]
    with z cover onRetract onProduct dAct dCoord dRet tangent fixes solved v hv
  let A := fderiv ℝ acted (R.coordinates z)
  let L := fderiv ℝ R.coordinates z
  let T := fderiv ℂ r z
  have act_at : acted (R.coordinates z) = z := cover solved
  have ret_at : r z = z := fixes solved
  have dAct' : HasFDerivAt acted A ((R.coordinates ∘ r) z) := by
    change HasFDerivAt acted A (R.coordinates (r z))
    rw [ret_at]
    exact dAct.hasFDerivAt
  have dCoord' : HasFDerivAt R.coordinates L (r z) := ret_at.symm ▸ dCoord.hasFDerivAt
  have dr : HasFDerivAt r (T.restrictScalars ℝ) z := dRet.hasFDerivAt.restrictScalars ℝ
  have dCover := dAct'.comp z (dCoord'.comp z dr)
  have onTangent : A (L v) = v := by
    have eq := DFunLike.congr_fun (dCover.unique (dr.congr_of_eventuallyEq onRetract)) v
    change A (L (T v)) = T v at eq
    rw [tangent solved v hv] at eq
    exact eq
  have labelDeriv : fderiv ℝ (fun w => (R.coordinates w).2) z = (ContinuousLinearMap.snd ℝ G U).comp L :=
    dCoord.hasFDerivAt.snd.fderiv
  have labelProduct (p : G × U) : (L (A p)).2 = p.2 := by
    have dCoord'' : HasFDerivAt R.coordinates L (acted (R.coordinates z)) := act_at.symm ▸ dCoord.hasFDerivAt
    have dProduct := dCoord''.comp (R.coordinates z) dAct.hasFDerivAt
    have dId : HasFDerivAt id (ContinuousLinearMap.id ℝ (G × U)) (R.coordinates z) := hasFDerivAt_id _
    exact congrArg Prod.snd (DFunLike.congr_fun (dProduct.unique (dId.congr_of_eventuallyEq onProduct)) p)
  change fderiv ℝ (fun y => (R.coordinates y).2) z v = 0 ↔ ∃ g : G, A (g,0) = v
  rw [labelDeriv]
  change (L v).2 = 0 ↔ ∃ g : G, A (g,0) = v
  constructor
  · intro zero
    refine ⟨(L v).1, ?_⟩
    calc
      _ = A (L v) := by rw [← zero, Prod.eta]
      _ = _ := onTangent
  · rintro ⟨g, hg⟩
    exact hg ▸ labelProduct (g,0)

section Recenter

variable {I : Type*}
  [NormedAddCommGroup I] [NormedSpace ℝ I] [NormedSpace ℂ I] [IsScalarTower ℝ ℂ I]

/-- Recenter the group chart by right translation at the group
element of a local product. Equality of the orbit curves as germs
identifies the group derivative with the complex infinitesimal
action in the centered chart. -/
theorem groupDerivative_eq_of_recenter
    (acted : G × U → E) (p : G × U)
    (smooth : DifferentiableAt ℝ acted p)
    (translate : I → G) (origin : translate 0 = p.1)
    (translationDerivative : I ≃L[ℝ] G)
    (translate_derivative : HasFDerivAt translate translationDerivative.toContinuousLinearMap 0)
    (centeredOrbit : I → E) (gauge : I →L[ℂ] E)
    (gauge_derivative : HasFDerivAt centeredOrbit (gauge.restrictScalars ℝ) 0)
    (agrees : (fun ξ => acted (translate ξ, p.2)) =ᶠ[𝓝 0] centeredOrbit) :
    ∀ ξ, fderiv ℝ acted p (translationDerivative ξ, 0) = gauge ξ := by
  let parameter : I → G × U := fun ξ => (translate ξ,p.2)
  have start : parameter 0 = p := Prod.ext origin rfl
  have dPar : HasFDerivAt parameter (translationDerivative.toContinuousLinearMap.prod
      (0 : I →L[ℝ] U)) 0 := translate_derivative.prodMk (hasFDerivAt_const _ _)
  have dAct : HasFDerivAt acted (fderiv ℝ acted p) (parameter 0) :=
    start.symm ▸ smooth.hasFDerivAt
  have d := (dAct.comp (0 : I) dPar).unique (gauge_derivative.congr_of_eventuallyEq agrees)
  intro ξ
  exact DFunLike.congr_fun d ξ

omit [IsScalarTower ℝ ℂ I] in
/-- The group directions of the real local product are complex
because their re-centered derivatives are the complex gauge maps.
This identifies the vertical kernel required for holomorphic
quotient transitions. -/
theorem SolutionProductGerm.eventually_complex_verticalKernel
    {action : G × E → E} {equations : E → Y} {x : E}
    (R : SolutionProductGerm (U := U) action (fun z => equations z = 0) x)
    (r : E → E) (center : r x = x)
    (retract_smooth : ContDiffAt ℂ 1 r x)
    (retract_solves : ∀ᶠ z in 𝓝 x, equations (r z) = 0)
    (retract_fixes : ∀ᶠ z in 𝓝 x, equations z = 0 → r z = z)
    (retract_tangent : ∀ᶠ z in 𝓝 x, equations z = 0 → ∀ v : E,
      fderiv ℂ equations z v = 0 → fderiv ℂ r z v = v)
    (coord_smooth : ContDiffAt ℝ 1 R.coordinates x)
    (action_smooth : ContDiffAt ℝ 1 (fun p : G × U => action (p.1, R.sectionMap p.2)) 0)
    (infinitesimal : ∀ᶠ z in 𝓝 x, equations z = 0 →
      ∃ changeGauge : I ≃L[ℝ] G, ∃ gauge : I →L[ℂ] E, ∀ ξ,
        fderiv ℝ (fun p : G × U => action (p.1, R.sectionMap p.2))
          (R.coordinates z) (changeGauge ξ,0) = gauge ξ) :
    ∀ᶠ z in 𝓝 x, equations z = 0 → ∃ vertical : Submodule ℂ E,
      ∀ v ∈ LinearMap.ker (fderiv ℂ equations z).toLinearMap,
        fderiv ℝ (fun y => (R.coordinates y).2) z v = 0 ↔ v ∈ vertical := by
  filter_upwards [R.eventually_kernel_label_eq_groupDerivative r center retract_smooth
    retract_solves retract_fixes retract_tangent coord_smooth action_smooth, infinitesimal]
    with z kernel identify solved
  obtain ⟨changeGauge,gauge,formula⟩ := identify solved
  refine ⟨LinearMap.range gauge.toLinearMap, fun v hv => (kernel solved v hv).trans ?_⟩
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨changeGauge.symm g, ?_⟩
    change gauge (changeGauge.symm g) = v
    rw [← formula, changeGauge.apply_symm_apply, hg]
  · rintro ⟨ξ,hξ⟩
    exact ⟨changeGauge ξ, (formula ξ).trans hξ⟩

section GroupChart

variable {Q : Type*} [Group Q] [TopologicalSpace Q] [ContinuousMul Q]
  {solution : E → Prop} [MulAction Q (Subtype solution)]

omit [NormedSpace ℝ G] [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [NormedSpace ℝ I] [NormedSpace ℂ I] [IsScalarTower ℝ ℂ I] in
/-- Right translation in the group chart re-centers the parameter of
the action without changing the represented orbit germ. -/
theorem recentered_action_eventuallyEq
    (action : G × E → E) (chart : OpenPartialHomeomorph Q G)
    (compatible : ∀ a ∈ chart.target, ∀ z : Subtype solution,
      action (a,z.val) = (chart.symm a • z : Subtype solution).val)
    (g : G) (hg : g ∈ chart.target) (z : Subtype solution)
    (param : I → Q) (start : param 0 = 1) (continuous : ContinuousAt param 0) :
    (fun ξ => action (chart (param ξ * chart.symm g),z.val)) =ᶠ[𝓝 0]
      fun ξ => (param ξ • (chart.symm g • z) : Subtype solution).val := by
  let moved := fun ξ => param ξ * chart.symm g
  have h₀ : moved 0 = chart.symm g := by simp [moved, start]
  have hm : ContinuousAt moved 0 := continuous.mul continuousAt_const
  have near : Tendsto moved (𝓝 0) (𝓝 (chart.symm g)) := by
    simpa only [h₀] using hm.tendsto
  filter_upwards [near.eventually (chart.open_source.mem_nhds (chart.map_target hg))] with ξ hξ
  change action (chart (moved ξ), z.val) = _
  rw [compatible _ (chart.map_source hξ) _, chart.left_inv hξ]
  exact congrArg Subtype.val (mul_smul (param ξ) (chart.symm g) z)

/-- The real derivative of the group factor of the local product is
identified with the infinitesimal complex gauge action at the moved
solution, using the derivative of charted right translation. -/
theorem groupDerivative_eq_of_translated_chart
    (action : G × E → E) (sectionMap : U → E)
    (chart : OpenPartialHomeomorph Q G)
    (compatible : ∀ a ∈ chart.target, ∀ z : Subtype solution,
      action (a,z.val) = (chart.symm a • z : Subtype solution).val)
    (g : G) (hg : g ∈ chart.target) (u : U)
    (z : Subtype solution) (section_eq : sectionMap u = z.val)
    (param : I → Q) (start : param 0 = 1) (continuous : ContinuousAt param 0)
    (smooth : DifferentiableAt ℝ (fun p : G × U => action (p.1,sectionMap p.2)) (g,u))
    (translationDerivative : I ≃L[ℝ] G)
    (translated : HasFDerivAt (fun ξ => chart (param ξ * chart.symm g))
      translationDerivative.toContinuousLinearMap 0)
    (gauge : I →L[ℂ] E)
    (gauge_derivative : HasFDerivAt (fun ξ => (param ξ • (chart.symm g • z) : Subtype solution).val)
      (gauge.restrictScalars ℝ) 0) :
    ∀ ξ, fderiv ℝ (fun p : G × U => action (p.1,sectionMap p.2)) (g,u)
      (translationDerivative ξ,0) = gauge ξ := by
  refine groupDerivative_eq_of_recenter _ (g,u) smooth (fun ξ => chart (param ξ * chart.symm g))
    (by
      change chart (param 0 * chart.symm g) = g
      rw [start, one_mul, chart.right_inv hg]) translationDerivative translated
    _ gauge gauge_derivative ?_
  simpa only [section_eq] using recentered_action_eventuallyEq action chart compatible g hg z
    param start continuous

/-- The coefficient derivatives along smooth centered orbit curves
identify the complex vertical range in the translated group chart. -/
theorem groupDerivative_eq_of_translated_chart_of_dense_paths
    (action : G → E → E) (sectionMap : U → E)
    (chart : OpenPartialHomeomorph Q G)
    (compatible : ∀ a ∈ chart.target, ∀ z : Subtype solution,
      action a z.val = (chart.symm a • z : Subtype solution).val)
    (g : G) (hg : g ∈ chart.target) (u : U)
    (z : Subtype solution) (section_eq : sectionMap u = z.val)
    (param : OpenPartialHomeomorph I Q) (origin : (0 : I) ∈ param.source) (start : param 0 = 1)
    (smooth : DifferentiableAt ℝ (fun p : G × U => action p.1 (sectionMap p.2)) (g,u))
    (translates : DifferentiableAt ℝ (fun ξ => chart (param ξ * chart.symm g)) 0)
    (translatesBack : DifferentiableAt ℝ (fun a => param.symm (chart.symm a * (chart.symm g)⁻¹)) g)
    {ι : Type*} {C : ι → Type*}
    [∀ i, NormedAddCommGroup (C i)] [∀ i, NormedSpace ℂ (C i)]
    [∀ i, NormedSpace ℝ (C i)] [∀ i, IsScalarTower ℝ ℂ (C i)]
    (eval : ∀ i, E →L[ℂ] C i) (faithful : Function.Injective (fun y i => eval i y))
    (smoothGenerators : Submodule ℂ I) (dense : Dense (smoothGenerators : Set I))
    (gauge : smoothGenerators →ₗ[ℂ] (∀ i, C i))
    (orbitSmooth : DifferentiableAt ℝ
      (fun ξ => (param ξ • (chart.symm g • z) : Subtype solution).val) 0)
    (paths : ∀ (ξ : smoothGenerators) i, HasDerivAt (fun t : ℝ =>
      eval i ((param (t • ξ.val) • (chart.symm g • z) : Subtype solution).val)) (gauge ξ i) 0) :
    ∃ translationDerivative : I ≃L[ℝ] G, ∃ L : I →L[ℂ] E,
      (∀ (ξ : smoothGenerators) i, eval i (L ξ.val) = gauge ξ i) ∧
      ∀ ξ, fderiv ℝ (fun p : G × U => action p.1 (sectionMap p.2)) (g,u)
        (translationDerivative ξ,0) = L ξ := by
  let right := (Homeomorph.mulRight (chart.symm g)).toOpenPartialHomeomorph
  let shift := (param.trans right).trans chart
  have inSource : (0 : I) ∈ shift.source := by
    simp [shift, right, OpenPartialHomeomorph.trans_source, start, origin, chart.map_target hg]
  have atG : shift 0 = g := by
    change chart (param 0 * chart.symm g) = g
    rw [start, one_mul, chart.right_inv hg]
  have inTarget : g ∈ shift.target := atG ▸ shift.map_source inSource
  have atOrigin : shift.symm g = 0 := atG ▸ shift.left_inv inSource
  have df : HasFDerivAt shift (fderiv ℝ shift 0) 0 := translates.hasFDerivAt
  have db : HasFDerivAt shift.symm (fderiv ℝ shift.symm g) g := translatesBack.hasFDerivAt
  have leftInv : shift.symm ∘ shift =ᶠ[𝓝 (0 : I)] id := by
    filter_upwards [shift.open_source.mem_nhds inSource] with ξ hξ
    exact shift.left_inv hξ
  have rightInv : shift ∘ shift.symm =ᶠ[𝓝 g] id := by
    filter_upwards [shift.open_target.mem_nhds inTarget] with a ha
    exact shift.right_inv ha
  have db' : HasFDerivAt shift.symm (fderiv ℝ shift.symm g) (shift 0) := by
    rw [atG]
    exact db
  have df' : HasFDerivAt shift (fderiv ℝ shift 0) (shift.symm g) := by
    rw [atOrigin]
    exact df
  have left := (db'.comp (0 : I) df).unique
    ((hasFDerivAt_id (0 : I)).congr_of_eventuallyEq leftInv)
  have rightInvDerivative := (df'.comp g db).unique
    ((hasFDerivAt_id g).congr_of_eventuallyEq rightInv)
  let translationDerivative := ContinuousLinearEquiv.equivOfInverse'
    (fderiv ℝ shift 0) (fderiv ℝ shift.symm g) rightInvDerivative left
  have translated : HasFDerivAt (fun ξ => chart (param ξ * chart.symm g))
      translationDerivative.toContinuousLinearMap 0 := df
  obtain ⟨L, orbitDerivative, coefficientEq⟩ :=
    InfinitesimalAutomorphism.complexDerivative_of_dense_paths
      smoothGenerators dense eval faithful gauge orbitSmooth (by simpa only [zero_add] using paths)
  exact ⟨translationDerivative, L, coefficientEq, groupDerivative_eq_of_translated_chart
    (Function.uncurry action) sectionMap chart compatible g hg u z section_eq param start
    (param.continuousAt origin) smooth translationDerivative translated L orbitDerivative⟩

end GroupChart

end Recenter

end NonlinearHodge.PaperGeometry.HitchinSlice

namespace NonlinearHodge.PaperGeometry.HitchinSlice.HilbertDeformation.ImplicitSolutionChart

variable {G E Y I Q : Type*}
  [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G] [CompleteSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup I] [NormedSpace ℝ I] [NormedSpace ℂ I]
  [Group Q] [TopologicalSpace Q] {equations : E → Y}
  [MulAction Q (Subtype fun z => equations z = 0)] [ProperSMul Q (Subtype fun z => equations z = 0)]
  {D : HilbertDeformation (𝕜 := ℂ) G E Y} {n : WithTop ℕ∞}

/-- A regular complex orbit chart from the implicit solution chart.
The real action is used only on the slice, and the vertical kernel
is derived from the re-centered complex infinitesimal actions. -/
theorem exists_manifold_orbit_chart_of_restricted_action
    (P : D.ImplicitSolutionChart n equations) (hn : 1 ≤ n)
    (hx : equations 0 = 0)
    (equationSmooth : ContDiffAt ℂ 1 equations 0)
    (equationDerivative : HasFDerivAt equations D.residual 0)
    (action : G × E → E) (identity : ∀ z, action (0,z) = z)
    (action_smooth : ContDiffAt ℝ 1 (fun p : G × D.Harmonic => action (p.1, P.slice p.2)) 0)
    (centered_derivative : HasFDerivAt (fun g => action (g,0))
      (D.gauge.restrictScalars ℝ) 0)
    (invariant : ∀ᶠ p : G × D.Harmonic in 𝓝 0, equations (action (p.1, P.slice p.2)) = 0)
    (fixedActionHol : ∀ᶠ p : G × D.Harmonic in 𝓝 0,
      DifferentiableAt ℂ (fun u => action (p.1, P.slice u)) p.2)
    (infinitesimal : ∀ᶠ p : G × D.Harmonic in 𝓝 0,
      ∃ changeGauge : I ≃L[ℝ] G, ∃ gauge : I →L[ℂ] E, ∀ ξ,
        fderiv ℝ (fun q : G × D.Harmonic => action (q.1, P.slice q.2))
          p (changeGauge ξ,0) = gauge ξ)
    (groupChart : OpenPartialHomeomorph Q G) (one_mem : (1 : Q) ∈ groupChart.source)
    (chart_one : groupChart 1 = 0)
    (compatible : ∀ a ∈ groupChart.target, ∀ z : Subtype (fun z => equations z = 0),
      (groupChart.symm a • z : Subtype (fun z => equations z = 0)).val = action (a,z.val))
    (freeAt : ∀ g : Q, g • (⟨0,hx⟩ : Subtype (fun z => equations z = 0)) = ⟨0,hx⟩ → g = 1) :
    ∃ chart : ManifoldOrbitChart (E := E) 1 Q (fun z => equations z = 0) D.Harmonic,
      orbitMk (G := Q) ⟨0,hx⟩ ∈ chart.chart.source := by
  let acted := fun p : G × D.Harmonic => action (p.1, P.slice p.2)
  have differentiable : DifferentiableAt ℝ acted 0 := action_smooth.differentiableAt (by norm_num)
  let A := fderiv ℝ acted 0
  let inl := ContinuousLinearMap.inl ℝ G D.Harmonic
  let inr := ContinuousLinearMap.inr ℝ G D.Harmonic
  have alongGroup : A.comp inl = D.gauge.restrictScalars ℝ := by
    have base : HasFDerivAt acted A (inl 0) := by
      simpa only [map_zero] using differentiable.hasFDerivAt
    have axis : HasFDerivAt (fun g => acted (inl g)) (D.gauge.restrictScalars ℝ) 0 := by
      change HasFDerivAt (fun g => action (g, P.slice 0)) (D.gauge.restrictScalars ℝ) 0
      rw [P.slice_zero]
      exact centered_derivative
    exact (base.comp 0 inl.hasFDerivAt).unique axis
  have alongSlice : A.comp inr = D.harmonicInclusion.restrictScalars ℝ := by
    have base : HasFDerivAt acted A (inr 0) := by
      simpa only [map_zero] using differentiable.hasFDerivAt
    have axis : HasFDerivAt (fun u => acted (inr u))
        (D.harmonicInclusion.restrictScalars ℝ) 0 := by
      change HasFDerivAt (fun u => action (0, P.slice u))
        (D.harmonicInclusion.restrictScalars ℝ) 0
      simpa only [identity] using P.slice_hasFDerivAt.restrictScalars ℝ
    exact (base.comp 0 inr.hasFDerivAt).unique axis
  have action_derivative : HasFDerivAt acted (D.kernelInclusion.restrictScalars ℝ) 0 := by
    apply differentiable.hasFDerivAt.congr_fderiv
    apply ContinuousLinearMap.ext
    intro p
    have split : inl p.1 + inr p.2 = p := by simp [inl, inr]
    change A p = D.gauge p.1 + D.harmonicInclusion p.2
    calc
      A p = A (inl p.1) + A (inr p.2) := by rw [← map_add, split]
      _ = _ := congrArg₂ (· + ·) (DFunLike.congr_fun alongGroup p.1)
        (DFunLike.congr_fun alongSlice p.2)
  obtain ⟨R, section_eq, coord_smooth⟩ := P.exists_solutionProductGerm_of_restricted_action
    le_rfl action (identity 0) action_smooth action_derivative invariant
  have actionSmoothR : ContDiffAt ℝ 1 (fun p : G × D.Harmonic => action (p.1, R.sectionMap p.2)) 0 := by
    simpa only [section_eq] using action_smooth
  have nearAction : Tendsto (fun p : G × D.Harmonic => action (p.1,R.sectionMap p.2))
      (𝓝 0) (𝓝 0) := by
    simpa only [Prod.fst_zero, Prod.snd_zero, section_eq, P.slice_zero, identity] using
      actionSmoothR.continuousAt.tendsto
  have nearCoord : Tendsto R.coordinates (𝓝 (0 : E)) (𝓝 0) := by
    simpa only [R.coordinates_at] using! coord_smooth.continuousAt.tendsto
  have infR : ∀ᶠ z in 𝓝 (0 : E), equations z = 0 →
      ∃ changeGauge : I ≃L[ℝ] G, ∃ gauge : I →L[ℂ] E, ∀ ξ,
        fderiv ℝ (fun q : G × D.Harmonic => action (q.1,R.sectionMap q.2))
          (R.coordinates z) (changeGauge ξ,0) = gauge ξ := by
    filter_upwards [nearCoord.eventually infinitesimal] with z h _
    simpa only [section_eq] using h
  have ret0 : P.solutionRetraction 0 = 0 := by simp [solutionRetraction, P.center]
  have retSmooth : ContDiffAt ℂ 1 P.solutionRetraction 0 := P.solutionRetraction_contDiffAt.of_le hn
  have vertical := R.eventually_complex_verticalKernel P.solutionRetraction ret0 retSmooth
    P.solutionRetraction_solves P.solutionRetraction_eq_on_solutions
    ((P.eventually_fderiv_retraction_eq_self_iff hn equationSmooth equationDerivative).mono
      fun _ h hsol v hv => (h hsol v).2 hv)
    coord_smooth actionSmoothR infR
  exact R.exists_manifold_orbit_chart_of_real_product hx P.solutionRetraction ret0
    P.solutionRetraction_eq_on_solutions P.solutionRetraction_solves retSmooth equationSmooth
    coord_smooth (by simpa only [section_eq] using P.slice_contDiffAt.of_le hn)
    (by simpa only [section_eq] using fixedActionHol) vertical nearAction
    groupChart one_mem chart_one identity compatible freeAt

end NonlinearHodge.PaperGeometry.HitchinSlice.HilbertDeformation.ImplicitSolutionChart
