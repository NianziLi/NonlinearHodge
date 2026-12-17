import ComplexFiberBundle.Geometry.HarmonicMetrics.SimpsonReduction

/-! # Change of compact real form in the harmonic reduction -/

noncomputable section
open Complex
namespace NonlinearHodge.PaperGeometry.SimpsonReduction

variable {L L' : Type*} [AddCommGroup L] [Module ℝ L] [Module ℂ L] [IsScalarTower ℝ ℂ L]
  [AddCommGroup L'] [Module ℝ L'] [Module ℂ L'] [IsScalarTower ℝ ℂ L']
  (K : Submodule ℝ L) (K' : Submodule ℝ L')
  (d : ∀ b : K, I • b.val ∈ K → b = 0) (s : Function.Surjective (ChernConnection.sumMap K))
  (d' : ∀ b : K', I • b.val ∈ K' → b = 0) (s' : Function.Surjective (ChernConnection.sumMap K'))
  (e : L →ₗ[ℂ] L') (preserve : ∀ z ∈ K, e z ∈ K')

include preserve in
/-- Changing unitary frame by a constant conjugation transports the
conjugation defined by the compact real form. -/
theorem conjugation_transport (z : L) :
    conjugation K' d' s' (e z) = e (conjugation K d s z) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := s z
  let a' : K' := ⟨e a.val, preserve a.val a.property⟩
  let b' : K' := ⟨e b.val, preserve b.val b.property⟩
  have h (a b : K) : e (ChernConnection.sumMap K (a,b)) = e a.val + I • e b.val := by
    change e (a.val + I • b.val) = _
    rw [map_add, map_smul]
  rw [conjugation_sum, h, h]
  change conjugation K' d' s' (ChernConnection.sumMap K' (a',b')) = _
  rw [conjugation_sum]
  change e a.val + I • -(e b.val) = e a.val + I • e (-b.val)
  rw [map_neg]

variable {T : Type*} [AddCommGroup T] [Module ℝ T] [Module ℂ T]
  (A : T →ₗ[ℝ] L)

omit [Module ℂ T] in
include preserve in
theorem unitaryPart_transport :
    unitaryPart K' d' s' ((e.restrictScalars ℝ).comp A) =
      (e.restrictScalars ℝ).comp (unitaryPart K d s A) := by
  ext v
  simp only [unitaryPart,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.comp_apply,
    LinearMap.restrictScalars_apply]
  rw [conjugation_transport K K' d s d' s' e preserve]
  exact ((e.restrictScalars ℝ).map_smul (1/2 : ℝ) _).symm ▸
    (congrArg ((1/2 : ℝ) • ·) (e.map_add _ _).symm)

omit [Module ℂ T] in
include preserve in
theorem selfAdjointPart_transport :
    selfAdjointPart K' d' s' ((e.restrictScalars ℝ).comp A) =
      (e.restrictScalars ℝ).comp (selfAdjointPart K d s A) := by
  ext v
  simp only [selfAdjointPart,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.comp_apply,
    LinearMap.restrictScalars_apply]
  rw [conjugation_transport K K' d s d' s' e preserve]
  exact ((e.restrictScalars ℝ).map_smul (1/2 : ℝ) _).symm ▸
    (congrArg ((1/2 : ℝ) • ·) (e.map_sub _ _).symm)

theorem plus_transport (v : T) :
    plus ((e.restrictScalars ℝ).comp A) v = e (plus A v) := by
  unfold plus
  rw [show e ((1/2 : ℝ) • (A v - I • A (I • v))) =
      (1/2 : ℝ) • e (A v - I • A (I • v)) from (e.restrictScalars ℝ).map_smul _ _,
    map_sub, map_smul e I (A (I • v))]
  rfl

theorem minus_transport (v : T) :
    minus ((e.restrictScalars ℝ).comp A) v = e (minus A v) := by
  unfold minus
  rw [show e ((1/2 : ℝ) • (A v + I • A (I • v))) =
      (1/2 : ℝ) • e (A v + I • A (I • v)) from (e.restrictScalars ℝ).map_smul _ _,
    map_add, map_smul e I (A (I • v))]
  rfl

include preserve in
/-- The Simpson coefficients commute with extension of the structure
group through a complex-linear map preserving the compact real forms. -/
theorem simpson_pair_transport (v : T) :
    let A' := (e.restrictScalars ℝ).comp A
    (plus (selfAdjointPart K' d' s' A') v, minus (unitaryPart K' d' s' A') v) =
      (e (plus (selfAdjointPart K d s A) v), e (minus (unitaryPart K d s A) v)) := by
  dsimp only
  rw [selfAdjointPart_transport K K' d s d' s' e preserve,
    unitaryPart_transport K K' d s d' s' e preserve, plus_transport, minus_transport]

/-- The Higgs and Dolbeault coefficients define the same associated pair
after a constant change of compact form. -/
theorem simpson_pair_independent_of_frame (e : L ≃ₗ[ℂ] L')
    (preserve : ∀ z ∈ K, e z ∈ K') (v : T) :
    let A' := (e.restrictScalars ℝ).toLinearMap.comp A
    (e.symm (plus (selfAdjointPart K' d' s' A') v),
      e.symm (minus (unitaryPart K' d' s' A') v)) =
      (plus (selfAdjointPart K d s A) v, minus (unitaryPart K d s A) v) := by
  have h := simpson_pair_transport K K' d s d' s' e.toLinearMap preserve A v
  simpa using congrArg (Prod.map e.symm e.symm) h

section FaithfulRepresentation

variable {B D V X ι : Type*}
  [AddCommGroup D] [Module ℂ D] [AddCommGroup V] [Module ℂ V]

/-- On the Hom bundle two connections induce on an endomorphism t the
zeroth-order term A₂t − tA₁; the same formula defines its Higgs field. -/
def homOperator (dρ : D →ₗ[ℂ] Module.End ℂ V) (a₁ a₂ : D)
    (t : Module.End ℂ V) : Module.End ℂ V := (dρ a₂).comp t - t.comp (dρ a₁)

/-- The holomorphic and Higgs equations of the identity section detect
both original operators through an injective infinitesimal representation.
In a common frame the derivative of the identity section is zero. -/
theorem eq_of_harmonicHom_identity (dρ : D →ₗ[ℂ] Module.End ℂ V)
    (injective : Function.Injective dρ)
    (U : ι → Set X) (covers : ∀ x, ∃ i, x ∈ U i)
    (A₁ A₂ φ₁ φ₂ : X → B → D)
    (hId : ∀ i x, x ∈ U i → ∀ b,
      homOperator dρ (A₁ x b) (A₂ x b) LinearMap.id = 0 ∧
      homOperator dρ (φ₁ x b) (φ₂ x b) LinearMap.id = 0) :
    A₁ = A₂ ∧ φ₁ = φ₂ := by
  have detect {a b : D} (h : homOperator dρ a b LinearMap.id = 0) : a = b := by
    apply injective
    exact (sub_eq_zero.mp (by simpa [homOperator] using h)).symm
  constructor
  · funext x b
    obtain ⟨i,hx⟩ := covers x
    exact detect (hId i x hx b).1
  · funext x b
    obtain ⟨i,hx⟩ := covers x
    exact detect (hId i x hx b).2

end FaithfulRepresentation
end NonlinearHodge.PaperGeometry.SimpsonReduction
