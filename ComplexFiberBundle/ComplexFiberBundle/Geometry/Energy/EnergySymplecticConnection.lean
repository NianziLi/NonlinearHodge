import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleReconstruction
import ComplexFiberBundle.Geometry.KahlerFibrations.RelativeSymplecticConnection

/-! # Preservation by the orthogonal lift of the energy form -/

noncomputable section
open Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

variable {S V : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

set_option maxSynthPendingDepth 4
/-- The bundled energy two-form is differentiable in a smooth
isomonodromy product chart. -/
theorem energyLeviTwoForm_contDiffAt (E : S × V → ℝ) (I : S →L[ℝ] S)
    (A : V → V →L[ℝ] V) (s : S) (x : V)
    (hE : ContDiffAt ℝ 3 E (s,x)) (hA : ContDiffAt ℝ 2 A x) :
    ContDiffAt ℝ 1 (energyLeviTwoForm E I A : S × V → RelativeSymplectic.Form (S × V)) (s,x) := by
  have hAs : ContDiffAt ℝ 2 (fun q : S × V => A q.2) (s,x) :=
    ContDiffAt.comp (f := Prod.snd) (g := A) (s,x) hA contDiffAt_snd
  let prodMap := ContinuousLinearMap.prodMapL ℝ S S V V
  have hp : ContDiff ℝ 2 (prodMap : ((S →L[ℝ] S) × (V →L[ℝ] V)) → (S × V) →L[ℝ] (S × V)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := (S →L[ℝ] S) × (V →L[ℝ] V))
      (F := (S × V) →L[ℝ] S × V) prodMap
  have hJ : ContDiffAt ℝ 2 (fun q : S × V => I.prodMap (A q.2)) (s,x) :=
    ContDiffAt.comp (f := fun q : S × V => (I,A q.2))
      (g := fun q : (S →L[ℝ] S) × (V →L[ℝ] V) => prodMap q) (s,x)
      hp.contDiffAt (contDiffAt_const.prodMk hAs)
  have hgrad : ContDiffAt ℝ 2 (fderiv ℝ E) (s,x) := hE.fderiv_right (m := 2) (by norm_num)
  have dc : ContDiffAt ℝ 2 (dCEOneForm E I A) (s,x) := (hgrad.clm_comp hJ).neg
  let D := fderiv ℝ (dCEOneForm E I A)
  have dD : ContDiffAt ℝ 1 D (s,x) := dc.fderiv_right (m := 1) (by norm_num)
  let swap := (ContinuousLinearMap.flipₗᵢ ℝ (S × V) (S × V) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hs : ContDiff ℝ 1
      (swap : ((S × V) →L[ℝ] (S × V) →L[ℝ] ℝ) → ((S × V) →L[ℝ] (S × V) →L[ℝ] ℝ)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := (S × V) →L[ℝ] (S × V) →L[ℝ] ℝ)
      (F := (S × V) →L[ℝ] (S × V) →L[ℝ] ℝ) swap
  change ContDiffAt ℝ 1 (fun q => (2 : ℝ)⁻¹ • (D q - swap (D q))) (s,x)
  exact (dD.sub (hs.contDiffAt.comp (s,x) dD)).const_smul _

/-- The exterior derivative of the bundled energy two-form vanishes.
This connects the coordinate calculation to the form used in the
orthogonality and preservation theorems. -/
theorem energyLeviTwoForm_exterior_zero (E : S × V → ℝ) (I : S →L[ℝ] S)
    (A : V → V →L[ℝ] V) (s : S) (x : V) (a b c : S × V)
    (hE : ContDiffAt ℝ 3 E (s,x)) (hA : ContDiffAt ℝ 2 A x) :
    RelativeSymplectic.exterior (energyLeviTwoForm E I A) (s,x) a b c = 0 := by
  have nearE : ∀ᶠ q : S × V in 𝓝 (s,x), ContDiffAt ℝ 3 E q := hE.eventually (by simp)
  have nearA : ∀ᶠ q : S × V in 𝓝 (s,x), ContDiffAt ℝ 2 A q.2 :=
    (continuous_snd.continuousAt.tendsto (x := (s,x))).eventually (hA.eventually (by simp))
  have eq (u v : S × V) :
      (fun q => energyLeviTwoForm E I A q u v) =ᶠ[𝓝 (s,x)]
        (fun q => productLeviForm E I.toLinearMap A q u v) := by
    filter_upwards [nearE,nearA] with q hq hAq
    rcases q with ⟨t,z⟩
    exact energyLeviTwoForm_apply E I A t z u v (hq.of_le (by decide))
      (hAq.differentiableAt (by norm_num))
  rw [RelativeSymplectic.exterior_eq_scalar
    ((energyLeviTwoForm_contDiffAt E I A s x hE hA).differentiableAt (by simp)) a b c,
    (eq b c).fderiv_eq,(eq c a).fderiv_eq,(eq a b).fderiv_eq]
  exact productLeviForm_closed E I.toLinearMap A s x a b c hE hA

variable [FiniteDimensional ℝ V]

/-- The energy-orthogonal connection preserves the induced fiber form
under the lift of every differentiable base field. -/
theorem energyHorizontalLift_preserves (E : S × V → ℝ) (I : S →L[ℝ] S)
    (A : V → V →L[ℝ] V) (s : S) (x : V)
    (hE : ContDiffAt ℝ 3 E (s,x)) (hA : ContDiffAt ℝ 2 A x)
    (nondegenerate : ∀ q, RelativeSymplectic.FiberNondegenerate (energyLeviTwoForm E I A q))
    (b : S → S) (U W : S × V → V) (hb : DifferentiableAt ℝ b s)
    (hU : DifferentiableAt ℝ U (s,x)) (hW : DifferentiableAt ℝ W (s,x)) :
    RelativeSymplectic.lieDerivative (energyLeviTwoForm E I A)
      (fun q => RelativeSymplectic.horizontalLift (energyLeviTwoForm E I A q)
        (nondegenerate q) (b q.1)) (fun q => (0,U q)) (fun q => (0,W q)) (s,x) = 0 :=
  ((RelativeSymplectic.horizontalLift_preserves_iff (energyLeviTwoForm E I A) nondegenerate (s,x)
    (energyLeviTwoForm_contDiffAt E I A s x hE hA) (energyLeviTwoForm_skew E I A)
    (fun a b c => energyLeviTwoForm_exterior_zero E I A s x (0,a) (0,b) (0,c) hE hA)).mpr
    (fun c u v => energyLeviTwoForm_exterior_zero E I A s x c (0,u) (0,v) hE hA)) b U W hb hU hW

section SmoothChart

variable {W H K Z : Type*}
  [NormedSpace ℂ S] [IsScalarTower ℝ ℂ S]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
  [AddCommGroup Z] [Module ℂ Z]
  {energy : S × V → ℝ} {q : S → H × K → W} {transition : S → W → V}
  {field : S → S → W → W} {s : S} {y : H × K}
  (C : SmoothChartAt energy q transition field Z s y)

/-- The actual energy form at the point of a realized smooth chart. -/
def SmoothChartAt.energyForm : RelativeSymplectic.Form (S × V) :=
  energyLeviTwoForm energy (Complex.I • ContinuousLinearMap.id ℝ S) C.AFamily (s,transition s (q s y))

omit [FiniteDimensional ℝ V] [IsScalarTower ℝ ℂ W] in
theorem SmoothChartAt.energyForm_nondegenerate : RelativeSymplectic.FiberNondegenerate C.energyForm := by
  intro v zero
  have e : C.energyForm (0,v) (0,C.A v) =
      productLeviForm energy baseJ C.AFamily (s,transition s (q s y)) (0,v) (0,C.A v) :=
    energyLeviTwoForm_apply energy (Complex.I • ContinuousLinearMap.id ℝ S) C.AFamily s
      (transition s (q s y)) (0,v) (0,C.A v) C.energy_smooth C.AFamily_differentiable
  have h := zero (C.A v)
  rw [e,C.fiber_potential,C.A_orthogonal] at h
  exact inner_self_eq_zero.mp h

omit [IsScalarTower ℝ ℂ W] in
/-- The orthogonal lift obtained by inverting the fiber pairing is
exactly the lift obtained from the twisted Simpson reconstruction. -/
theorem SmoothChartAt.energyHorizontalLift_eq (μ : S) :
    RelativeSymplectic.horizontalLift C.energyForm C.energyForm_nondegenerate μ =
      (μ,-((2 * Real.sqrt 2) • HitchinTwist.inverse C.A.toLinearMap C.B.toLinearMap (C.higgsTangent μ))) := by
  let u := (2 * Real.sqrt 2) • HitchinTwist.inverse C.A.toLinearMap C.B.toLinearMap (C.higgsTangent μ)
  have hor : ∀ v : V, C.energyForm (μ,-u) (0,v) = 0 :=
    (C.isSymplecticCorrection_iff_energyLeviTwoForm μ u).mp (C.inverse_twist_is_horizontal μ)
  exact ((RelativeSymplectic.eq_horizontalLift_iff C.energyForm C.energyForm_nondegenerate (μ,-u)).mpr hor).symm

end SmoothChart
end NonlinearHodge.PaperGeometry.SemisimpleEnergy
