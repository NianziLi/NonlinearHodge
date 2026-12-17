import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinBeltramiBoundary
import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinFiberPotential

/-! # Infinitesimal automorphisms in a Chern–Singer chart -/

noncomputable section

open Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.HitchinSlice.InfinitesimalAutomorphism

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A]

/-- The exterior derivative of a coefficient one-form in a real chart. -/
def exterior (P : E → E →L[ℝ] A) (x u w : E) : A :=
  fderiv ℝ P x u w - fderiv ℝ P x w u

/-- Lie derivative of a one-form evaluated on a possibly nonconstant field. -/
def lie (P : E → E →L[ℝ] A) (V W : E → E) (x : E) : A :=
  fderiv ℝ (fun y => P y (W y)) x (V x) - P x (VectorField.lieBracket ℝ V W x)

omit [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A] in
theorem lie_eq_exterior {P : E → E →L[ℝ] A} {V W : E → E} {x : E}
    (hP : DifferentiableAt ℝ P x) (hV : DifferentiableAt ℝ V x)
    (hW : DifferentiableAt ℝ W x) :
    lie P V W x = exterior P x (V x) (W x) + fderiv ℝ (fun y => P y (V y)) x (W x) := by
  simp only [lie, exterior, VectorField.lieBracket, (hP.hasFDerivAt.clm_apply
    hW.hasFDerivAt).fderiv, (hP.hasFDerivAt.clm_apply hV.hasFDerivAt).fderiv,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_sub]
  abel

section Pullback

open SemisimpleEnergy.HitchinPotential

/-- Spatial differential of a local one-parameter family. -/
def spatial (flow : ℝ × E → E) (x : E) (t : ℝ) : E →L[ℝ] E :=
  fderiv ℝ (fun y => flow (t,y)) x

theorem spatial_zero (flow : ℝ × E → E) (x : E)
    (initial : (fun y => flow (0,y)) =ᶠ[𝓝 x] id) :
    spatial flow x 0 = ContinuousLinearMap.id ℝ E := by
  rw [spatial, initial.fderiv_eq, fderiv_id]

omit [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A] in
/-- The actual one-form pullback has the coordinate Lie derivative at
the identity of a differentiable family of local automorphisms. -/
theorem hasDerivAt_pullbackOne (flow : ℝ × E → E) (P : E → E →L[ℝ] A) (x w : E)
    (hP : DifferentiableAt ℝ P x) (hFlow : ContDiffAt ℝ 2 flow (0,x))
    (initial : (fun y => flow (0,y)) =ᶠ[𝓝 x] id) :
    HasDerivAt (fun t => P (flow (t,x)) (spatial flow x t w))
      (lie P (rotationVector flow) (fun _ => w) x) 0 := by
  have atX : flow (0,x) = x := initial.eq_of_nhds
  have hP' : HasFDerivAt P (fderiv ℝ P x) (flow (0,x)) := atX.symm ▸ hP.hasFDerivAt
  have dP := hP'.comp_hasDerivAt 0 (rotation_hasDerivAt flow x
    (hFlow.differentiableAt (by norm_num)))
  have dS : HasDerivAt (spatial flow x) (fderiv ℝ (rotationVector flow) x) 0 :=
    hasDerivAt_spatial_derivative flow x hFlow
  have dw := dS.clm_apply (hasDerivAt_const (0 : ℝ) w)
  have dEval := (hP.hasFDerivAt.clm_apply (hasFDerivAt_const w x)).fderiv
  refine (dP.clm_apply dw).congr_deriv ?_
  simp only [atX, spatial_zero flow x initial, ContinuousLinearMap.id_apply,
    map_zero, add_zero, lie, VectorField.lieBracket, fderiv_const_apply,
    ContinuousLinearMap.zero_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_add, zero_sub, map_neg, sub_neg_eq_add,
    Function.comp_apply, dEval]

/-- The inverse spatial differential has the negative derivative at the
identity. This is used for the output index of a pulled-back endomorphism. -/
theorem hasDerivAt_inverseSpatial [CompleteSpace E] (flow : ℝ × E → E) (x : E)
    (hFlow : ContDiffAt ℝ 2 flow (0,x))
    (initial : (fun y => flow (0,y)) =ᶠ[𝓝 x] id) :
    HasDerivAt (fun t => Ring.inverse (spatial flow x t))
      (-fderiv ℝ (rotationVector flow) x) 0 := by
  have dS : HasDerivAt (spatial flow x) (fderiv ℝ (rotationVector flow) x) 0 :=
    hasDerivAt_spatial_derivative flow x hFlow
  have base : spatial flow x 0 = (1 : E →L[ℝ] E) := spatial_zero flow x initial
  have dInv : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.id ℝ (E →L[ℝ] E)) (spatial flow x 0) := by
    rw [base]
    exact (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (E →L[ℝ] E)ˣ))
  exact dInv.comp_hasDerivAt 0 dS

/-- Differentiating the pulled-back complex structure gives its Lie
derivative. The chart family's spatial derivative is inverted near the
identity. -/
theorem hasDerivAt_pullbackComplexStructure [CompleteSpace E]
    (flow : ℝ × E → E) (J : E → E →L[ℝ] E) (x w : E)
    (hJ : DifferentiableAt ℝ J x) (hFlow : ContDiffAt ℝ 2 flow (0,x))
    (initial : (fun y => flow (0,y)) =ᶠ[𝓝 x] id) :
    let V := rotationVector flow
    HasDerivAt (fun t => Ring.inverse (spatial flow x t) (J (flow (t,x)) (spatial flow x t w)))
      (VectorField.lieBracket ℝ V (fun y => J y w) x -
        J x (VectorField.lieBracket ℝ V (fun _ => w) x)) 0 := by
  dsimp only
  have dJ := hasDerivAt_pullbackOne flow J x w hJ hFlow initial
  have dInverse := hasDerivAt_inverseSpatial flow x hFlow initial
  have point : flow (0,x) = x := initial.eq_of_nhds
  have invAtZero : Ring.inverse (spatial flow x 0) = (1 : E →L[ℝ] E) := by
    rw [show spatial flow x 0 = (1 : E →L[ℝ] E) from spatial_zero flow x initial, Ring.inverse_one]
  refine (dInverse.clm_apply dJ).congr_deriv ?_
  rw [invAtZero]
  simp only [point, spatial_zero flow x initial, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.neg_apply,
    lie, VectorField.lieBracket, fderiv_const_apply,
    ContinuousLinearMap.zero_apply, zero_sub, map_neg, sub_neg_eq_add]
  abel

/-- The spatial differential is invertible near the identity family
parameter, so the ring inverse in the complex-structure pullback is
the actual inverse linear map. -/
theorem eventually_isUnit_spatial [CompleteSpace E] (flow : ℝ × E → E) (x : E)
    (hFlow : ContDiffAt ℝ 2 flow (0,x))
    (initial : (fun y => flow (0,y)) =ᶠ[𝓝 x] id) :
    ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (spatial flow x t) := by
  have dS : HasDerivAt (spatial flow x) (fderiv ℝ (rotationVector flow) x) 0 :=
    hasDerivAt_spatial_derivative flow x hFlow
  apply dS.continuousAt.tendsto.eventually
  apply Units.isOpen.mem_nhds
  change IsUnit (spatial flow x 0)
  rw [show spatial flow x 0 = (1 : E →L[ℝ] E) from spatial_zero flow x initial]
  exact isUnit_one

omit [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A] in
/-- The coordinate orbit velocity comes from differentiating the pullbacks of
the complex structure and the Higgs one-form along a charted family. -/
theorem hasDerivAt_orbitPullback [CompleteSpace E] (flow : ℝ × E → E)
    (J : E → E →L[ℝ] E) (higgs : E → E →L[ℝ] A)
    (projection : E →L[ℝ] ℂ) (connection : E →L[ℝ] A) (x w : E)
    (hJ : DifferentiableAt ℝ J x) (hH : DifferentiableAt ℝ higgs x)
    (hFlow : ContDiffAt ℝ 2 flow (0,x))
    (initial : (fun y => flow (0,y)) =ᶠ[𝓝 x] id) :
    let V := rotationVector flow
    let actJ := fun t => Ring.inverse (spatial flow x t)
      (J (flow (t,x)) (spatial flow x t w))
    let velocity := VectorField.lieBracket ℝ V (fun y => J y w) x -
      J x (VectorField.lieBracket ℝ V (fun _ => w) x)
    HasDerivAt (fun t => (projection (actJ t), connection (actJ t),
      higgs (flow (t,x)) (spatial flow x t w)))
      (projection velocity, connection velocity, lie higgs V (fun _ => w) x) 0 := by
  dsimp only
  have dJ := hasDerivAt_pullbackComplexStructure flow J x w hJ hFlow initial
  have dH := hasDerivAt_pullbackOne flow higgs x w hH hFlow initial
  exact (projection.hasFDerivAt.comp_hasDerivAt 0 dJ).prodMk
    ((connection.hasFDerivAt.comp_hasDerivAt 0 dJ).prodMk dH)

end Pullback

section ProjectedFields

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- In a submersion chart the bracket of projectable fields projects to
the bracket of their projected fields. The relations are needed as germs. -/
theorem project_lieBracket (projection : E →L[ℝ] B) {V W : E → E} {v w : B → B} {x : E}
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x)
    (hv : DifferentiableAt ℝ v (projection x)) (hw : DifferentiableAt ℝ w (projection x))
    (projectsV : (fun y => projection (V y)) =ᶠ[𝓝 x] fun y => v (projection y))
    (projectsW : (fun y => projection (W y)) =ᶠ[𝓝 x] fun y => w (projection y)) :
    projection (VectorField.lieBracket ℝ V W x) = VectorField.lieBracket ℝ v w (projection x) := by
  have projectDerivative (F : E → E) (f : B → B)
      (hF : DifferentiableAt ℝ F x) (hf : DifferentiableAt ℝ f (projection x))
      (germ : (fun y => projection (F y)) =ᶠ[𝓝 x] fun y => f (projection y))
      (u : E) :
      projection (fderiv ℝ F x u) = fderiv ℝ f (projection x) (projection u) := by
    have left := projection.hasFDerivAt.comp x hF.hasFDerivAt
    have right := hf.hasFDerivAt.comp x projection.hasFDerivAt
    exact DFunLike.congr_fun ((left.congr_of_eventuallyEq germ.symm).unique right) u
  rw [VectorField.lieBracket, VectorField.lieBracket, map_sub,
    projectDerivative W w hW hw projectsW, projectDerivative V v hV hv projectsV,
    projectsV.eq_of_nhds, projectsW.eq_of_nhds]

/-- The horizontal component of the total complex structure's Lie
derivative is the Beltrami derivative of the projected field. -/
theorem project_complexStructure_eq
    (projection : E →L[ℝ] ℂ) {J : E → E →L[ℝ] E} {V W : E → E} {v : ℂ → ℂ} {x : E}
    (w : ℂ) (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x)
    (hJW : DifferentiableAt ℝ (fun y => J y (W y)) x)
    (hv : DifferentiableAt ℝ v (projection x))
    (projectsV : (fun y => projection (V y)) =ᶠ[𝓝 x] fun y => v (projection y))
    (projectsW : (fun y => projection (W y)) =ᶠ[𝓝 x] fun _ => w)
    (projectsJ : ∀ᶠ y in 𝓝 x, ∀ u, projection (J y u) = Complex.I * projection u) :
    projection (VectorField.lieBracket ℝ V (fun y => J y (W y)) x -
        J x (VectorField.lieBracket ℝ V W x)) =
      (2 * Complex.I) • LocalDolbeault.dbar v (projection x) w := by
  have projectsJW : (fun y => projection (J y (W y))) =ᶠ[𝓝 x]
      fun _ => Complex.I * w := by
    filter_upwards [projectsJ, projectsW] with y hJ hw
    rw [hJ, hw]
  rw [map_sub, projectsJ.self_of_nhds,
    project_lieBracket projection hV hW hv (differentiableAt_const w) projectsV projectsW,
    project_lieBracket projection hV hJW hv (differentiableAt_const (Complex.I * w)) projectsV projectsJW]
  exact SemisimpleEnergy.lieDerivative_complexStructure_eq_dbar v (projection x) w

end ProjectedFields

variable (bracket : A →ₗ[ℂ] A →ₗ[ℂ] A)

/-- Local covariant derivative on the adjoint bundle. -/
def covariant (connection : E → E →L[ℝ] A) (s : E → A) (x w : E) : A :=
  fderiv ℝ s x w + bracket (connection x w) (s x)

/-- The chart curvature evaluated on two tangent vectors. -/
def curvature (connection : E → E →L[ℝ] A) (x u w : E) : A :=
  exterior connection x u w + bracket (connection x u) (connection x w)

omit [IsScalarTower ℝ ℂ A] in
/-- The local Cartan formula for the connection. -/
theorem lie_connection {connection : E → E →L[ℝ] A} {V W : E → E} {x : E}
    (skew : ∀ a b, bracket a b = -bracket b a)
    (hA : DifferentiableAt ℝ connection x) (hV : DifferentiableAt ℝ V x)
    (hW : DifferentiableAt ℝ W x) :
    lie connection V W x = covariant bracket connection (fun y => connection y (V y)) x (W x) +
      curvature bracket connection x (V x) (W x) := by
  rw [lie_eq_exterior hA hV hW, covariant, curvature,
    skew (connection x (V x)) (connection x (W x))]
  abel

omit [IsScalarTower ℝ ℂ A] in
/-- The local Cartan formula for a covariantly closed Higgs form. -/
theorem lie_higgs {connection higgs : E → E →L[ℝ] A} {V W : E → E} {x : E}
    (skew : ∀ a b, bracket a b = -bracket b a)
    (hP : DifferentiableAt ℝ higgs x) (hV : DifferentiableAt ℝ V x)
    (hW : DifferentiableAt ℝ W x)
    (closed : exterior higgs x (V x) (W x) + bracket (connection x (V x)) (higgs x (W x)) -
      bracket (connection x (W x)) (higgs x (V x)) = 0) :
    lie higgs V W x = bracket (higgs x (W x)) (connection x (V x)) +
      covariant bracket connection (fun y => higgs y (V y)) x (W x) := by
  rw [lie_eq_exterior hP hV hW, covariant,
    skew (higgs x (W x)) (connection x (V x))]
  exact add_right_cancel (show
    (exterior higgs x (V x) (W x) + fderiv ℝ (fun y => higgs y (V y)) x (W x)) +
        (bracket (connection x (V x)) (higgs x (W x)) -
          bracket (connection x (W x)) (higgs x (V x))) =
      (-bracket (connection x (V x)) (higgs x (W x)) +
          (fderiv ℝ (fun y => higgs y (V y)) x (W x) +
            bracket (connection x (W x)) (higgs x (V x)))) +
        (bracket (connection x (V x)) (higgs x (W x)) -
          bracket (connection x (W x)) (higgs x (V x))) by
    rw [show exterior higgs x (V x) (W x) =
      -(bracket (connection x (V x)) (higgs x (W x)) -
        bracket (connection x (W x)) (higgs x (V x))) by
      apply eq_neg_of_add_eq_zero_left
      simpa only [add_sub_assoc] using closed]
    abel)

/-- Vertical coefficient of the Lie derivative of the total complex structure. -/
theorem vertical_complexStructure_eq {connection : E → E →L[ℝ] A}
    {J : E → E →L[ℝ] E} {V W : E → E} {x : E}
    (compatible : ∀ᶠ y in 𝓝 x, ∀ w, connection y (J y w) = Complex.I • connection y w)
    (hA : DifferentiableAt ℝ (fun y => connection y (W y)) x) :
    connection x (VectorField.lieBracket ℝ V (fun y => J y (W y)) x -
        J x (VectorField.lieBracket ℝ V W x)) =
      Complex.I • lie connection V W x - lie connection V (fun y => J y (W y)) x := by
  have germ : (fun y => connection y (J y (W y))) =ᶠ[𝓝 x]
      fun y => Complex.I • connection y (W y) :=
    compatible.mono fun y h => h (W y)
  have derivative := (hA.hasFDerivAt.fun_const_smul (𝕜 := ℝ) Complex.I).fderiv
  rw [map_sub, compatible.self_of_nhds, lie, lie, germ.fderiv_eq, derivative]
  simp only [ContinuousLinearMap.smul_apply, smul_sub]
  abel

/-- Anti-complex part of a one-form, read at the evaluations on W and JW. -/
def antiEvaluation (value atJ : A) : A :=
  (1 / 2 : ℂ) • (value + Complex.I • atJ)

omit [NormedSpace ℝ A] [IsScalarTower ℝ ℂ A] in
theorem twoI_smul_antiEvaluation (value atJ : A) :
    (2 * Complex.I) • antiEvaluation value atJ = Complex.I • value - atJ := by
  rw [antiEvaluation, smul_smul, show (2 * Complex.I : ℂ) * (1 / 2) = Complex.I by ring,
    smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, sub_eq_add_neg]

/-- The vertical coefficient in CTW Lemma 4.10. The normalization is
the one in which the Hitchin curvature is minus one quarter of the Higgs
bracket. Here the adjoint Higgs form is anti-complex linear. -/
theorem vertical_complexStructure_eq_hitchin
    {connection : E → E →L[ℝ] A} {J : E → E →L[ℝ] E} {V W : E → E} {x : E}
    (higgs adjoint : E →L[ℝ] A)
    (skew : ∀ a b, bracket a b = -bracket b a)
    (compatible : ∀ᶠ y in 𝓝 x, ∀ w, connection y (J y w) = Complex.I • connection y w)
    (hA : DifferentiableAt ℝ connection x) (hV : DifferentiableAt ℝ V x)
    (hW : DifferentiableAt ℝ W x) (hJW : DifferentiableAt ℝ (fun y => J y (W y)) x)
    (hH : higgs (J x (W x)) = Complex.I • higgs (W x))
    (hStar : adjoint (J x (W x)) = -Complex.I • adjoint (W x))
    (hitchin : ∀ w, curvature bracket connection x (V x) w =
      (-1 / 4 : ℂ) • (bracket (higgs (V x)) (adjoint w) -
        bracket (higgs w) (adjoint (V x)))) :
    let η := fun y => connection y (V y)
    connection x (VectorField.lieBracket ℝ V (fun y => J y (W y)) x -
        J x (VectorField.lieBracket ℝ V W x)) =
      (2 * Complex.I) • antiEvaluation (covariant bracket connection η x (W x))
        (covariant bracket connection η x (J x (W x))) +
      (Complex.I / 2) • bracket (adjoint (W x)) (higgs (V x)) := by
  dsimp only
  rw [vertical_complexStructure_eq compatible (hA.clm_apply hW),
    lie_connection bracket skew hA hV hW, lie_connection bracket skew hA hV hJW,
    twoI_smul_antiEvaluation, hitchin, hitchin, hH, hStar, skew (adjoint (W x)) (higgs (V x))]
  simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub, smul_neg, smul_smul]
  module

/-- CTW Lemma 4.10 in a total-space chart, by differentiating the
pullbacks of the complex structure and the Higgs form. The geometric inputs
are Chern–Singer compatibility, Higgs type and holomorphicity, and the
Hitchin equation. The test direction extends as a constant field. -/
theorem hasDerivAt_chernSingerOrbit [CompleteSpace E] (flow : ℝ × E → E)
    {connection higgs : E → E →L[ℝ] A} {J : E → E →L[ℝ] E} {x : E}
    (projection : E →L[ℝ] ℂ) (adjoint : E →L[ℝ] A) (v : ℂ → ℂ) (w : E)
    (skew : ∀ a b, bracket a b = -bracket b a)
    (hFlow : ContDiffAt ℝ 2 flow (0,x))
    (initial : (fun y => flow (0,y)) =ᶠ[𝓝 x] id)
    (compatible : ∀ᶠ y in 𝓝 x, ∀ u, connection y (J y u) = Complex.I • connection y u)
    (hA : DifferentiableAt ℝ connection x) (hP : DifferentiableAt ℝ higgs x)
    (hJ : DifferentiableAt ℝ J x) (hv : DifferentiableAt ℝ v (projection x))
    (projectsV : (fun y => projection (SemisimpleEnergy.HitchinPotential.rotationVector flow y))
      =ᶠ[𝓝 x] fun y => v (projection y))
    (projectsJ : ∀ᶠ y in 𝓝 x, ∀ u, projection (J y u) = Complex.I * projection u)
    (hH : higgs x (J x w) = Complex.I • higgs x w)
    (hStar : adjoint (J x w) = -Complex.I • adjoint w)
    (hitchin : let V := SemisimpleEnergy.HitchinPotential.rotationVector flow
      ∀ u, curvature bracket connection x (V x) u =
        (-1 / 4 : ℂ) • (bracket (higgs x (V x)) (adjoint u) -
          bracket (higgs x u) (adjoint (V x))))
    (holomorphic : let V := SemisimpleEnergy.HitchinPotential.rotationVector flow
      exterior higgs x (V x) w + bracket (connection x (V x)) (higgs x w) -
        bracket (connection x w) (higgs x (V x)) = 0) :
    let V := SemisimpleEnergy.HitchinPotential.rotationVector flow
    let η := fun y => connection y (V y)
    let s := fun y => higgs y (V y)
    let actJ := fun t => Ring.inverse (spatial flow x t)
      (J (flow (t,x)) (spatial flow x t w))
    HasDerivAt (fun t => (projection (actJ t), connection x (actJ t),
      higgs (flow (t,x)) (spatial flow x t w)))
      ((2 * Complex.I) • LocalDolbeault.dbar v (projection x) (projection w),
        (2 * Complex.I) • antiEvaluation (covariant bracket connection η x w)
          (covariant bracket connection η x (J x w)) +
            (Complex.I / 2) • bracket (adjoint w) (s x),
        bracket (higgs x w) (η x) + covariant bracket connection s x w) 0 := by
  dsimp only at hitchin holomorphic ⊢
  have hV := SemisimpleEnergy.HitchinPotential.rotationVector_differentiableAt flow x hFlow
  have hW : DifferentiableAt ℝ (fun _ : E => w) x := differentiableAt_const w
  have hJW : DifferentiableAt ℝ (fun y => J y w) x := hJ.clm_apply hW
  have projectsW : (fun _ : E => projection w) =ᶠ[𝓝 x] fun _ => projection w := .rfl
  refine (hasDerivAt_orbitPullback flow J higgs projection (connection x) x w hJ hP
    hFlow initial).congr_deriv ?_
  rw [project_complexStructure_eq projection (projection w) hV hW hJW hv projectsV projectsW projectsJ,
    vertical_complexStructure_eq_hitchin bracket (higgs x) adjoint skew compatible
      hA hV hW hJW hH hStar hitchin,
    lie_higgs bracket skew hP hV hW holomorphic]

omit [IsScalarTower ℝ ℂ A] in
/-- The bracket term in the Higgs Lie derivative has type (1,0).
Removing the varying (0,1) part therefore leaves the bracket with the
vertical generator and the (1,0) covariant derivative of the contraction. -/
theorem higgsVelocity_types
    {connection higgs : E → E →L[ℝ] A} {J : E → E →L[ℝ] E} {V W : E → E} {x : E}
    (skew : ∀ a b, bracket a b = -bracket b a)
    (hP : DifferentiableAt ℝ higgs x) (hV : DifferentiableAt ℝ V x)
    (hW : DifferentiableAt ℝ W x) (hJW : DifferentiableAt ℝ (fun y => J y (W y)) x)
    (hH : higgs x (J x (W x)) = Complex.I • higgs x (W x))
    (holomorphic : ∀ u, exterior higgs x (V x) u +
      bracket (connection x (V x)) (higgs x u) -
      bracket (connection x u) (higgs x (V x)) = 0) :
    let s := fun y => higgs y (V y)
    let anti := antiEvaluation (covariant bracket connection s x (W x))
      (covariant bracket connection s x (J x (W x)))
    antiEvaluation (lie higgs V W x) (lie higgs V (fun y => J y (W y)) x) = anti ∧
    lie higgs V W x - anti = bracket (higgs x (W x)) (connection x (V x)) +
      (covariant bracket connection s x (W x) - anti) := by
  dsimp only
  rw [lie_higgs bracket skew hP hV hW (holomorphic _),
    lie_higgs bracket skew hP hV hJW (holomorphic _)]
  constructor
  · rw [hH]
    simp only [antiEvaluation, map_smul, LinearMap.smul_apply, smul_add, smul_smul,
      Complex.I_mul_I, neg_one_smul, smul_neg]
    abel
  · abel

/-- In the holomorphic frame of a curve, a holomorphic Higgs one-form
is covariantly closed for a connection with vanishing (0,1) coefficient. -/
theorem closed_of_holomorphic_curve_frame (connection higgs : ℂ → ℂ →L[ℂ] A)
    {z : ℂ} (hH : DifferentiableAt ℂ higgs z) (u w : ℂ) :
    exterior (fun y => (higgs y).restrictScalars ℝ) z u w +
      bracket (connection z u) (higgs z w) -
      bracket (connection z w) (higgs z u) = 0 := by
  let restrict := ContinuousLinearMap.restrictScalarsL ℂ ℂ A ℝ ℝ
  have derivative : fderiv ℝ (fun y => (higgs y).restrictScalars ℝ) z =
      restrict.comp ((fderiv ℂ higgs z).restrictScalars ℝ) :=
    (restrict.hasFDerivAt.comp z (hH.hasFDerivAt.restrictScalars ℝ)).fderiv
  have eval (L : ℂ →L[ℂ] A) (a : ℂ) : L a = a • L 1 := by
    simpa using L.map_smul a (1 : ℂ)
  have evalDeriv (a : ℂ) :
      fderiv ℂ higgs z a = a • fderiv ℂ higgs z 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [exterior, derivative]
  change fderiv ℂ higgs z u w - fderiv ℂ higgs z w u +
    bracket (connection z u) (higgs z w) - bracket (connection z w) (higgs z u) = 0
  rw [evalDeriv u, evalDeriv w]
  simp only [ContinuousLinearMap.smul_apply]
  rw [eval (fderiv ℂ higgs z 1) u, eval (fderiv ℂ higgs z 1) w,
    eval (connection z) u, eval (connection z) w, eval (higgs z) u, eval (higgs z) w]
  simp only [map_smul, LinearMap.smul_apply, smul_smul]
  rw [mul_comm w u, sub_self, zero_add, sub_self]

section SobolevComparison

variable {I T : Type*}
  [NormedAddCommGroup I] [NormedSpace ℝ I] [NormedSpace ℂ I]
  [IsScalarTower ℝ ℂ I]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedSpace ℂ T]
  [IsScalarTower ℝ ℂ T]

/-- It suffices to compare coefficients on a dense complex subspace
of smooth infinitesimal generators. Continuity of the real derivative
then extends complex linearity to its full Sobolev domain. -/
theorem complexDerivative_of_dense_coefficients {orbit : I → T} {x : I}
    (smooth : Submodule ℂ I) (dense : Dense (smooth : Set I))
    {C : Type*} [AddCommGroup C] [Module ℂ C]
    (coefficients : T →ₗ[ℂ] C) (faithful : Function.Injective coefficients)
    (gauge : smooth →ₗ[ℂ] C) (hOrbit : DifferentiableAt ℝ orbit x)
    (formula : ∀ v : smooth, coefficients (fderiv ℝ orbit x v.val) = gauge v) :
    ∃ L : I →L[ℂ] T, HasFDerivAt orbit (L.restrictScalars ℝ) x ∧
      ∀ v : smooth, coefficients (L v.val) = gauge v := by
  let d := fderiv ℝ orbit x
  have commutes (c : ℂ) (v : I) : d (c • v) = c • d v := by
    have left : Continuous (fun w : I => d (c • w)) :=
      d.continuous.comp (continuous_const_smul c)
    have right : Continuous (fun w : I => c • d w) :=
      (continuous_const_smul c).comp d.continuous
    suffices Set.EqOn (fun w : I => d (c • w)) (fun w : I => c • d w) (smooth : Set I) by
      exact (closure_minimal this (isClosed_eq left right)) (dense v)
    intro w hw
    let a : smooth := ⟨w,hw⟩
    apply faithful
    change coefficients (fderiv ℝ orbit x (c • a).val) =
      coefficients (c • fderiv ℝ orbit x a.val)
    rw [formula, map_smul, map_smul, formula]
  let L : I →L[ℂ] T :=
    { toLinearMap :=
        { toFun := d
          map_add' := d.map_add
          map_smul' := commutes }
      cont := d.continuous }
  exact ⟨L, hOrbit.hasFDerivAt, formula⟩

set_option maxHeartbeats 600000 in
/-- Evaluate the Sobolev orbit derivative through the actual smooth
one-parameter paths. It suffices for the coefficient evaluations to
be continuous individually and faithful as a family. -/
theorem complexDerivative_of_dense_paths {orbit : I → T} {x : I}
    (smooth : Submodule ℂ I) (dense : Dense (smooth : Set I))
    {ι : Type*} {C : ι → Type*}
    [∀ i, NormedAddCommGroup (C i)] [∀ i, NormedSpace ℂ (C i)]
    [∀ i, NormedSpace ℝ (C i)] [∀ i, IsScalarTower ℝ ℂ (C i)]
    (eval : ∀ i, T →L[ℂ] C i) (faithful : Function.Injective (fun z i => eval i z))
    (gauge : smooth →ₗ[ℂ] (∀ i, C i)) (hOrbit : DifferentiableAt ℝ orbit x)
    (paths : ∀ (v : smooth) i, HasDerivAt
      (fun t : ℝ => eval i (orbit (x + t • v.val))) (gauge v i) 0) :
    ∃ L : I →L[ℂ] T, HasFDerivAt orbit (L.restrictScalars ℝ) x ∧
      ∀ (v : smooth) i, eval i (L v.val) = gauge v i := by
  let evalFamily := LinearMap.pi fun i => (eval i).toLinearMap
  have formula (v : smooth) : evalFamily (fderiv ℝ orbit x v.val) = gauge v := by
    funext i
    have line : HasDerivAt (fun t : ℝ => x + t • v.val) v.val 0 := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v.val).const_add x
    have orbitDerivative : HasFDerivAt orbit (fderiv ℝ orbit x) (x + (0 : ℝ) • v.val) := by
      simpa only [zero_smul, add_zero] using hOrbit.hasFDerivAt
    have d := ((eval i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (orbitDerivative.comp_hasDerivAt 0 line)
    exact d.unique (paths v i)
  obtain ⟨L, derivative, agrees⟩ :=
    complexDerivative_of_dense_coefficients smooth dense evalFamily faithful gauge hOrbit formula
  exact ⟨L, derivative, fun v i => congrFun (agrees v) i⟩

end SobolevComparison

end NonlinearHodge.PaperGeometry.HitchinSlice.InfinitesimalAutomorphism