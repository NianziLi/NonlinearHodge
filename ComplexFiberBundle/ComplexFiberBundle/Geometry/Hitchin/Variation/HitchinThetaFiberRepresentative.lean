import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinThetaCocycle
import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinHodgeOrbitTangents

/-! # Fixed-curve representatives in the relative Higgs quotient -/

noncomputable section

open Filter
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.HitchinSlice

section Inclusion

variable {Q E W S : Type*} [Group Q]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {fiber : E → Prop} {solution : W → Prop}
  [MulAction Q (Subtype fiber)] [MulAction Q (Subtype solution)]
  {x : Subtype fiber} {f : E → W} {J : E →L[ℂ] W}

/-- Inclusion of a differentiable curve of fixed-curve solutions. -/
def SolutionCurveAt.map_of_hasFDerivAt
    (curve : SolutionCurveAt (E := E) x)
    (incl : Subtype fiber → Subtype solution) (values : ∀ z, (incl z).val = f z.val)
    (derivative : HasFDerivAt f J x.val) : SolutionCurveAt (E := W) (incl x) where
  curve := incl ∘ curve.curve
  center := congrArg incl curve.center
  differentiable := by
    have hc := curve.differentiable.differentiableAt
    have center : (Subtype.val ∘ curve.curve) 0 = x.val := congrArg Subtype.val curve.center
    have hf : DifferentiableAt ℂ f ((Subtype.val ∘ curve.curve) 0) :=
      center.symm ▸ derivative.differentiableAt
    apply mdifferentiableAt_iff_differentiableAt.mpr
    simpa only [Function.comp_def, values] using hf.comp (0 : ℂ) hc

theorem SolutionCurveAt.map_of_hasFDerivAt_velocity
    (curve : SolutionCurveAt (E := E) x)
    (incl : Subtype fiber → Subtype solution) (values : ∀ z, (incl z).val = f z.val)
    (derivative : HasFDerivAt f J x.val) :
    (curve.map_of_hasFDerivAt incl values derivative).velocity = J curve.velocity := by
  have center : (Subtype.val ∘ curve.curve) 0 = x.val := congrArg Subtype.val curve.center
  have hf : HasFDerivAt f J ((Subtype.val ∘ curve.curve) 0) := center.symm ▸ derivative
  have hc := curve.differentiable.differentiableAt.hasFDerivAt
  have h := hf.comp (0 : ℂ) hc
  unfold SolutionCurveAt.velocity
  simp only [mfderiv_eq_fderiv]
  have eq : (Subtype.val ∘ (curve.map_of_hasFDerivAt incl values derivative).curve) =
      f ∘ Subtype.val ∘ curve.curve := funext fun t => values (curve.curve t)
  rw [eq, h.fderiv]
  rfl

/-- Equivariant inclusion preserves the gauge part of a tangent
representative. The solution part of the image stays in the given
fiber if the projection is constant on the included solutions. -/
theorem OrbitTangentRepresentative.exists_map_fixedBase
    {v : E} (a : OrbitTangentRepresentative (G := Q) x v)
    (incl : Subtype fiber → Subtype solution) (values : ∀ z, (incl z).val = f z.val)
    (equivariant : ∀ (g : Q) z, incl (g • z) = g • incl z)
    (derivative : HasFDerivAt f J x.val)
    (base : MulAction.orbitRel.Quotient Q (Subtype solution) → S)
    (sameBase : ∀ z, base (orbitMk (G := Q) (incl z)) = base (orbitMk (G := Q) (incl x))) :
    ∃ b : OrbitTangentRepresentative (G := Q) (incl x) (J v),
      (base ∘ orbitMk (G := Q) ∘ b.path.curve) =ᶠ[𝓝 (0 : ℂ)]
        fun _ => base (orbitMk (G := Q) (incl x)) := by
  let path := a.path.map_of_hasFDerivAt incl values derivative
  let gauge := a.gauge.map_of_hasFDerivAt incl values derivative
  let quotient : MulAction.orbitRel.Quotient Q (Subtype fiber) →
      MulAction.orbitRel.Quotient Q (Subtype solution) :=
    Quotient.lift (fun z => orbitMk (G := Q) (incl z)) (by
      intro y z rel
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp rel)
      exact orbitMk_eq_of_smul (by rw [← equivariant, hg]))
  have decomposition : J v = path.velocity + gauge.velocity := by
    rw [SolutionCurveAt.map_of_hasFDerivAt_velocity, SolutionCurveAt.map_of_hasFDerivAt_velocity]
    exact (congrArg J a.decomposition).trans (map_add J _ _)
  have constant : (orbitMk (G := Q) ∘ gauge.curve) =ᶠ[𝓝 (0 : ℂ)]
      fun _ => orbitMk (G := Q) (incl x) := by
    filter_upwards [a.gauge_constant] with t ht
    exact congrArg quotient ht
  exact ⟨⟨path, gauge, decomposition, constant⟩,
    Filter.Eventually.of_forall fun t => sameBase (a.path.curve t)⟩

end Inclusion

section HilbertFiber

open SemisimpleEnergy
open scoped ContDiff

variable {H K Z F V M L E Y W Q S : Type*}
  [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  {adj : H ≃ₛₗ[starRingEnd ℂ] K}
  {D : GaugeDeformationComplex (Z := Z) (F := F) adj}
  [NormedAddCommGroup L] [NormedSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [Group Q]
  {fiber : E → Prop} {solution : W → Prop}
  [MulAction Q (Subtype fiber)] [MulAction Q (Subtype solution)]

/-- Apply the fixed-curve Hilbert slice to the cocycle from
`beltramiHiggs_closed` and include the resulting solution and gauge
curves into the relative solution space. -/
theorem OrbitTangentRepresentative.exists_ofThetaCocycle_fixedFiber
    (C : JointDeformation D V M) (B : HilbertDeformation (𝕜 := ℂ) L E Y)
    (oneCoordinates : E ≃ₗ[ℂ] H × K) (twoCoordinates : Y ≃ₗ[ℂ] F)
    (residual_formula : ∀ u, twoCoordinates (B.residual u) = D.doubleOne (oneCoordinates u))
    {n : WithTop ℕ∞} (x : Subtype fiber)
    (act : L × E → E) (group : L → Q) (group_zero : group 0 = 1)
    (agrees : (fun ξ => act (ξ, x.val)) =ᶠ[𝓝 (0 : L)] fun ξ => (group ξ • x).val)
    (P : SolutionProduct n act fiber x.val B.harmonicInclusion)
    (identity : ∀ᶠ u in 𝓝 (0 : B.Harmonic), act (0, P.sectionMap u) = P.sectionMap u)
    (action_derivative : HasFDerivAt (fun ξ => act (ξ, x.val)) B.gauge 0)
    {f : E → W} {J : E →L[ℂ] W}
    (incl : Subtype fiber → Subtype solution) (values : ∀ z, (incl z).val = f z.val)
    (equivariant : ∀ (g : Q) z, incl (g • z) = g • incl z)
    (derivative : HasFDerivAt f J x.val)
    (base : MulAction.orbitRel.Quotient Q (Subtype solution) → S)
    (sameBase : ∀ z, base (orbitMk (G := Q) (incl z)) = base (orbitMk (G := Q) (incl x)))
    {μ : M} (closed : D.doubleOne (C.beltramiHiggs μ) = 0) :
    ∃ b : OrbitTangentRepresentative (G := Q) (incl x)
      (J (oneCoordinates.symm (C.beltramiHiggs μ))),
      (base ∘ orbitMk (G := Q) ∘ b.path.curve) =ᶠ[𝓝 (0 : ℂ)]
        fun _ => base (orbitMk (G := Q) (incl x)) := by
  let v := oneCoordinates.symm (C.beltramiHiggs μ)
  have cocycle : B.residual v = 0 := by
    apply twoCoordinates.injective
    rw [map_zero, residual_formula]
    simpa only [v, oneCoordinates.apply_symm_apply] using closed
  obtain ⟨a, _, _⟩ := OrbitTangentRepresentative.exists_ofHilbertCocycle
    B x (ContinuousLinearEquiv.refl ℂ E) act group group_zero agrees P identity
    action_derivative cocycle
  exact a.exists_map_fixedBase incl values equivariant derivative base sameBase

end HilbertFiber

section CurveClasses

open SemisimpleEnergy
open scoped ContDiff

variable {H K Z F V M L W U Q : Type*}
  [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  {adj : H ≃ₛₗ[starRingEnd ℂ] K}
  {D : GaugeDeformationComplex (Z := Z) (F := F) adj}
  [NormedAddCommGroup L] [NormedSpace ℂ L]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]
  [Group Q] {solution : W → Prop} [MulAction Q (Subtype solution)] {n : WithTop ℕ∞}

local notation "Orbit" => MulAction.orbitRel.Quotient Q (Subtype solution)

/-- The differential of the orbit map kills the derivative of an
actual local gauge action. -/
theorem orbitDifferentialAt_eq_zero_of_gaugeDerivative
    (charts : Orbit → ManifoldOrbitChart (E := W) n Q solution U)
    (cover : ∀ q, q ∈ (charts q).chart.source)
    (act : Q → W → W) (acts : ∀ g (z : Subtype solution), (g • z).val = act g z.val)
    (hol : ∀ g z, ContMDiffAt 𝓘(ℂ,W) 𝓘(ℂ,W) n (act g) z) (hn : 1 ≤ n)
    (x : Subtype solution) (group : L → Q) (group_zero : group 0 = 1)
    (A : L →L[ℂ] W) (action_derivative : HasFDerivAt (fun ξ => (group ξ • x).val) A 0)
    (w : L) :
    orbitDifferentialAt charts cover act acts hol hn x (A w) = 0 := by
  let line := (ContinuousLinearMap.id ℂ ℂ).smulRight w
  have hline : HasFDerivAt (fun t : ℂ => t • w) line 0 := line.hasFDerivAt
  have houter : HasFDerivAt (fun ξ => (group ξ • x).val) A ((0 : ℂ) • w) := by
    simpa only [zero_smul] using action_derivative
  have hA : HasFDerivAt ((fun ξ => (group ξ • x).val) ∘ fun t : ℂ => t • w)
      (A.comp line) 0 :=
    houter.comp (0 : ℂ) hline
  have start : (fun t : ℂ => group (t • w)) 0 = 1 := by simp [group_zero]
  let d := SolutionCurveAt.ofGaugePath (x := x)
    (fun t : ℂ => group (t • w)) start hA.hasMFDerivAt.mdifferentiableAt
  have velocity : d.velocity = A w := by
    change mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,W) ((fun ξ => (group ξ • x).val) ∘ fun t : ℂ => t • w)
      (0 : ℂ) (1 : ℂ) = _
    rw [mfderiv_eq_fderiv, hA.fderiv]
    change A ((1 : ℂ) • w) = A w
    rw [one_smul]
  exact velocity ▸ d.orbitDifferentialAt_eq_zero_of_constant_projection charts cover act acts hol hn
    (SolutionCurveAt.ofGaugePath_constant _ start hA.hasMFDerivAt.mdifferentiableAt)

variable
    (charts : MulAction.orbitRel.Quotient Q (Subtype solution) →
      ManifoldOrbitChart (E := W) n Q solution U)
    (cover : ∀ q, q ∈ (charts q).chart.source)
    (act : Q → W → W) (acts : ∀ g (z : Subtype solution), (g • z).val = act g z.val)
    (hol : ∀ g z, ContMDiffAt 𝓘(ℂ,W) 𝓘(ℂ,W) n (act g) z) (hn : 1 ≤ n)
    (x : Subtype solution) (group : L → Q) (group_zero : group 0 = 1)
    (A : L →L[ℂ] W) (action_derivative : HasFDerivAt (fun ξ => (group ξ • x).val) A 0)
    (insert : H × K →ₗ[ℂ] W) (gaugeCoordinates : Z → L)
    (derivative_formula : ∀ z, insert (D.doubleZero z) = A (gaugeCoordinates z))

/-- Compare fixed-curve deformation cohomology with the tangent of the
regular relative quotient. Each Dolbeault boundary is realized by the
derivative of an actual gauge curve. -/
def fixedCohomologyToOrbitTangent : JointDeformation.FixedH1 D →ₗ[ℂ] U :=
  (JointDeformation.fixedBoundaries D).liftQ
    ((orbitDifferentialAt charts cover act acts hol hn x).toLinearMap.comp
      (insert.comp (LinearMap.ker D.doubleOne).subtype)) (by
        rintro _ ⟨z, rfl⟩
        change orbitDifferentialAt charts cover act acts hol hn x (insert (D.doubleZero z)) = 0
        rw [derivative_formula]
        exact orbitDifferentialAt_eq_zero_of_gaugeDerivative charts cover act acts hol hn x
          group group_zero A action_derivative (gaugeCoordinates z))

/-- The comparison evaluates the cohomological Higgs field on the
regular quotient by projecting the Beltrami contraction. -/
theorem fixedCohomologyToOrbitTangent_apply_theta
    (C : JointDeformation D V M) (closed : ∀ μ, D.doubleOne (C.beltramiHiggs μ) = 0) (μ : M) :
    fixedCohomologyToOrbitTangent charts cover act acts hol hn x group group_zero A
      action_derivative insert gaugeCoordinates derivative_formula
      (C.thetaOnCurveH1 closed ((LinearMap.range C.curveGauge).mkQ μ)) =
    orbitDifferentialAt charts cover act acts hol hn x (insert (C.beltramiHiggs μ)) := rfl

end CurveClasses

end NonlinearHodge.PaperGeometry.HitchinSlice
