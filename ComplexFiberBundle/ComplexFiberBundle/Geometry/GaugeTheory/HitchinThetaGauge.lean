import ComplexFiberBundle.Geometry.GaugeTheory.HitchinFixedGaugeSlice

/-! # Gauge transport of the Beltrami contraction -/

noncomputable section

open scoped ContDiff Manifold

namespace NonlinearHodge.PaperGeometry.HitchinSlice

variable {A H K Y E : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Contraction commutes with gauge action because the adjoint
representation acts on the value of the Higgs form and the Beltrami
differential acts on its tangent argument. -/
theorem contraction_conjugate
    {X : Type*} {Plus Minus Val : X → Type*}
    [∀ x, AddCommGroup (Val x)] [∀ x, Module ℂ (Val x)]
    (B : GaugeBimodule A H) (C : GaugeBimodule A K) (κ : K →L[ℂ] H)
    (beltrami : ∀ x, Minus x → Plus x)
    (evaluateH : H → ∀ x, Minus x → Val x) (faithful : Function.Injective evaluateH)
    (evaluateK : K → ∀ x, Plus x → Val x)
    (adjoint : Aˣ → ∀ x, Val x →ₗ[ℂ] Val x)
    (actsH : ∀ g β x b, evaluateH (B.conjugate g β) x b = adjoint g x (evaluateH β x b))
    (actsK : ∀ g ψ x a, evaluateK (C.conjugate g ψ) x a = adjoint g x (evaluateK ψ x a))
    (value : ∀ ψ x b, evaluateH (κ ψ) x b = (1 / (2 * Complex.I)) • evaluateK ψ x (beltrami x b))
    (g : Aˣ) (ψ : K) :
    κ (C.conjugate g ψ) = B.conjugate g (κ ψ) := by
  apply faithful
  funext x b
  rw [value, actsK, actsH, value, map_smul]

namespace DolbeaultGaugeModel

variable (M : DolbeaultGaugeModel A H K Y) (coordinates : E ≃L[ℂ] H × K)

/-- The derivative in the configuration variable of a fixed gauge
transformation is simultaneous conjugation of both components. -/
def gaugeTangent (g : Aˣ) : E →L[ℂ] E :=
  coordinates.symm.toContinuousLinearMap.comp
    (((M.connection.conjugate g).prodMap (M.higgs.conjugate g)).comp coordinates.toContinuousLinearMap)

theorem actInCoordinates_eq_affine (φ : K) (g : Aˣ) :
    M.actInCoordinates φ coordinates g =
      fun z => M.gaugeTangent coordinates g z + M.actInCoordinates φ coordinates g 0 := by
  funext z
  apply coordinates.injective
  rw [map_add]
  simp only [actInCoordinates, gaugeTangent, map_zero, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, coordinates.apply_symm_apply]
  refine Prod.ext ?_ ?_
  · simp [fixedGaugeTransform, sub_eq_add_neg]
  · change M.higgs.conjugate g (φ + (coordinates z).2) - φ =
      M.higgs.conjugate g (coordinates z).2 + (M.higgs.conjugate g (φ + 0) - φ)
    rw [map_add, add_zero]
    abel

theorem actInCoordinates_hasFDerivAt_configuration (φ : K) (g : Aˣ) (z : E) :
    HasFDerivAt (M.actInCoordinates φ coordinates g) (M.gaugeTangent coordinates g) z := by
  rw [M.actInCoordinates_eq_affine coordinates φ g]
  exact (M.gaugeTangent coordinates g).hasFDerivAt.add_const _

theorem actInCoordinates_contMDiffAt_configuration (φ : K) (g : Aˣ) (z : E) {n : WithTop ℕ∞} :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) n (M.actInCoordinates φ coordinates g) z := by
  rw [M.actInCoordinates_eq_affine coordinates φ g, contMDiffAt_iff_contDiffAt]
  exact ((M.gaugeTangent coordinates g).contDiff.add contDiff_const).contDiffAt

/-- The connection-only Beltrami direction in affine fixed-curve
coordinates, with the reference Higgs field restored. -/
def contractionTangent (φ : K) (κ : K →L[ℂ] H) (z : E) : E :=
  coordinates.symm (κ (φ + (coordinates z).2), 0)

theorem contractionTangent_act (φ : K) (κ : K →L[ℂ] H) (g : Aˣ)
    (equivariant : ∀ ψ, κ (M.higgs.conjugate g ψ) = M.connection.conjugate g (κ ψ))
    (z : E) :
    contractionTangent coordinates φ κ (M.actInCoordinates φ coordinates g z) =
      M.gaugeTangent coordinates g (contractionTangent coordinates φ κ z) := by
  simp only [contractionTangent, actInCoordinates, gaugeTangent, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, coordinates.apply_symm_apply,
    fixedGaugeTransform, map_zero]
  rw [show φ + (M.higgs.conjugate g (φ + (coordinates z).2) - φ) =
    M.higgs.conjugate g (φ + (coordinates z).2) by abel, equivariant]
  congr 1
  change (_, (0 : K)) = (_, M.higgs.conjugate g (0 : K))
  rw [map_zero]
  rfl

section Quotient

variable {Q U : Type*} [Group Q] [NormedAddCommGroup U] [NormedSpace ℂ U]
  (φ : K) (repr : Q →* Aˣ)

local notation "Solution" => Subtype (fun z => M.Equation φ coordinates z = 0)
variable [MulAction Q (Subtype (fun z => M.Equation φ coordinates z = 0))]
local notation "Orbit" => MulAction.orbitRel.Quotient Q Solution

/-- The contraction has the same projection at gauge-related solutions
on a regular fixed-curve quotient. -/
theorem contractionTangent_orbitDifferential_eq
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (charts : Orbit → ManifoldOrbitChart (E := E) n Q (fun z => M.Equation φ coordinates z = 0) U)
    (cover : ∀ q, q ∈ (charts q).chart.source)
    (acts : ∀ (g : Q) (z : Solution), (g • z).val = M.actInCoordinates φ coordinates (repr g) z.val)
    (κ : K →L[ℂ] H) (g : Q)
    (equivariant : ∀ ψ, κ (M.higgs.conjugate (repr g) ψ) = M.connection.conjugate (repr g) (κ ψ))
    (x : Solution) (a : OrbitTangentRepresentative (G := Q) x (contractionTangent coordinates φ κ x.val)) :
    let act := fun g : Q => M.actInCoordinates φ coordinates (repr g)
    let hol := fun g z => M.actInCoordinates_contMDiffAt_configuration coordinates φ (repr g) z (n := n)
    orbitDifferentialAt charts cover act acts hol hn (g • x)
      (contractionTangent coordinates φ κ (g • x).val) =
    orbitDifferentialAt charts cover act acts hol hn x (contractionTangent coordinates φ κ x.val) := by
  dsimp only
  have moved := acts g x
  have equiv := M.contractionTangent_act coordinates φ κ (repr g) equivariant x.val
  have derivative := (M.actInCoordinates_hasFDerivAt_configuration coordinates φ (repr g) x.val).fderiv
  let act := fun g : Q => M.actInCoordinates φ coordinates (repr g)
  have transported :=
    a.gauge_transport_projection charts cover act acts
      (fun g z => M.actInCoordinates_contMDiffAt_configuration coordinates φ (repr g) z) hn g
  rw [mfderiv_eq_fderiv, show fderiv ℂ (act g) x.val = M.gaugeTangent coordinates (repr g) from
    derivative] at transported
  rw [moved, equiv]
  exact transported

end Quotient

end DolbeaultGaugeModel

end NonlinearHodge.PaperGeometry.HitchinSlice
