import ComplexFiberBundle.Geometry.WeilCriterion.WeilConnectionForms
import ComplexFiberBundle.Geometry.WeilCriterion.WeilSurface

/-! # Corollaries 1.5 and 3.24 on a curve in connection coordinates -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.Weil

open scoped Manifold

variable {G ι S P Q : Type*} [Group G] [TopologicalSpace S] [ChartedSpace ℂ S]
  [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q]
  [Module (MonoidAlgebra ℂ G) P] [Module (MonoidAlgebra ℂ G) Q]
  [IsScalarTower ℂ (MonoidAlgebra ℂ G) P] [IsScalarTower ℂ (MonoidAlgebra ℂ G) Q]
  {U : ι → TopologicalSpace.Opens S} {transition : ι → ι → S → G}
  {baseChange : ι → ι → S → ℂ →L[ℂ] ℂ} {shift : ι → ι → S → ℂ → P}

private theorem apply_on_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ →L[ℂ] E) (z : ℂ) : f z = z • f 1 := by
  simpa only [smul_eq_mul, mul_one] using f.map_smul z 1

/-- The local expression dA(u,v)+[A(u),A(v)] in complex curve coordinates. -/
def principalCurvature (a : ConnectionForms U transition baseChange shift)
    (br : P →ₗ[ℂ] P →ₗ[ℂ] P) (i : ι) (x : S) (u v : ℂ) : P :=
  let D : ℂ →L[ℂ] (ℂ →L[ℂ] P) := mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ, ℂ →L[ℂ] P) (a.coeff i) x
  (D u) v - (D v) u + br (a.coeff i x u) (a.coeff i x v)

omit [IsScalarTower ℂ (MonoidAlgebra ℂ G) P] in
/-- Both the exterior derivative and bracket terms vanish on a complex
line. The bracket is any complex bilinear alternating Lie bracket. -/
theorem principalCurvature_eq_zero (a : ConnectionForms U transition baseChange shift)
    (br : P →ₗ[ℂ] P →ₗ[ℂ] P) (alternating : ∀ y, br y y = 0) (i : ι) (x : S) (u v : ℂ) :
    principalCurvature a br i x u v = 0 := by
  let D : ℂ →L[ℂ] (ℂ →L[ℂ] P) := mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ, ℂ →L[ℂ] P) (a.coeff i) x
  have he (s t : ℂ) : D s t = (s*t) • D 1 1 := by
    rw [apply_on_line D s, ContinuousLinearMap.smul_apply, apply_on_line (D 1) t, smul_smul]
  change D u v - D v u + _ = 0
  rw [he u v, he v u, mul_comm v u, sub_self, zero_add]
  rw [apply_on_line (a.coeff i x) u, apply_on_line (a.coeff i x) v]
  simp only [map_smul, LinearMap.smul_apply, alternating, smul_zero]

variable [FiniteDimensional ℂ P] {A L : Type*} [CommGroup A] [Group L]
  (p : A × L →* G) (c : p.ker)
  {C I : Type*} (degree : C → ℤ) (character : C → (Additive p.ker →+ ℤ))
  (remakDegree : I → ℤ) (adjointConnection : Prop)

local notation "Principal" => ConnectionForms U transition baseChange shift

/-- Weil, Azad–Biswas and Ramanathan's character formula give the
sufficiency direction without assuming injectivity of the action. -/
theorem connectionForms_of_weil_numerical (τ : P →ₗ[MonoidAlgebra ℂ G] Q)
    (weil : adjointConnection ↔ ∀ j, remakDegree j = 0)
    (azadBiswas : Nonempty Principal ↔ adjointConnection ∧ ∀ χ, degree χ = 0)
    (ramanathanDegree : ∀ χ, degree χ = character χ (Additive.ofMul c))
    (hRemak : ∀ j, remakDegree j = 0) (hTorsion : IsOfFinOrder c) :
    Nonempty (ConnectionForms U transition baseChange (fun i j s v => τ (shift i j s v))) := by
  obtain ⟨a⟩ := azadBiswas.mpr ⟨weil.mpr hRemak, fun χ =>
    (ramanathanDegree χ).trans (integer_character_zero_of_torsion (character χ) _
      (isOfFinAddOrder_ofMul_iff.mpr hTorsion))⟩
  exact ⟨a.map τ⟩

/-- The equivalence for an effective action, on a holomorphic chart bundle.
The named comparison hypotheses are the three cited theorems, complete
reducibility, and the flat monodromy interpretation of the characteristic
class in the reductive covering group. -/
theorem connectionForms_iff_weil_numerical [FiniteDimensional ℂ Q]
    [IsSemisimpleModule (MonoidAlgebra ℂ G) Q]
    [Finite (p.comp (MonoidHom.inr A L)).ker] (g : ℕ)
    (τ : P →ₗ[MonoidAlgebra ℂ G] Q) (hτ : Function.Injective τ)
    (br : P →ₗ[ℂ] P →ₗ[ℂ] P) (alternating : ∀ y, br y y = 0)
    (weil : adjointConnection ↔ ∀ j, remakDegree j = 0)
    (azadBiswas : Nonempty Principal ↔ adjointConnection ∧ ∀ χ, degree χ = 0)
    (ramanathanDegree : ∀ χ, degree χ = character χ (Additive.ofMul c))
    (flatMonodromy : ∀ a : Principal, (∀ i x u v, principalCurvature a br i x u v = 0) →
      ∃ (ρ : SurfaceGroup g →* G) (lifts : Fin g × Bool → A × L)
        (hl : ∀ j, p (lifts j) = ρ (PresentedGroup.of j)), c = deckWord p ρ lifts hl) :
    Nonempty (ConnectionForms U transition baseChange (fun i j s v => τ (shift i j s v))) ↔
      (∀ j, remakDegree j = 0) ∧ IsOfFinOrder c := by
  constructor
  · intro h
    have hp := (connectionForms_iff_of_semisimple τ hτ).mpr h
    obtain ⟨a⟩ := hp
    obtain ⟨ρ, lifts, hl, eq⟩ := flatMonodromy a (principalCurvature_eq_zero a br alternating)
    exact ⟨weil.mp (azadBiswas.mp ⟨a⟩).1, eq ▸ deckWord_is_torsion p ρ lifts hl⟩
  · rintro ⟨hRemak, hTorsion⟩
    exact connectionForms_of_weil_numerical p c degree character remakDegree adjointConnection τ
      weil azadBiswas ramanathanDegree hRemak hTorsion

end NonlinearHodge.PaperGeometry.Weil
