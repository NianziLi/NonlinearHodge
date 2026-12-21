import NonlinearBKNMorphism.Examples.Projective537Curvature

/-!
# §5.37 – the actual subbundle inclusion and degree

In an adapted local unitary frame the inclusion is fixed and the ambient
connection is arbitrary. Its orthogonal compression is the induced
connection. The fiber integral below is evaluated on horizontal lifts for
this induced connection, with the normalized Hopf measure.
-/

noncomputable section

namespace NonlinearBKNMorphism.Subbundles.Projective537

open MeasureTheory
open scoped LinearAlgebra.Projectivization InnerProductSpace

variable {B E F : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

local instance finiteComplete {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] : CompleteSpace V := FiniteDimensional.completeSpace ℂ V

variable (A : Gauge B E) (j : F →ₗᵢ[ℂ] E)

/-- Orthogonal compression along an isometric embedding. -/
def compress (j : F →ₗᵢ[ℂ] E) : (E →L[ℂ] E) →L[ℝ] F →L[ℂ] F :=
  let J := j.toContinuousLinearMap
  (((ContinuousLinearMap.compL ℂ F E F) J.adjoint).comp
    ((ContinuousLinearMap.compL ℂ F E E).flip J)).restrictScalars ℝ

def induced : Gauge B F := fun x => (compress j).comp (A x)

theorem induced_differentiable {x : B} (h : DifferentiableAt ℝ A x) :
    DifferentiableAt ℝ (induced A j) x :=
  (differentiableAt_const (c := compress j)).clm_comp h

/-- The inclusion of representatives in an adapted frame. -/
def includeRep (j : F →ₗᵢ[ℂ] E) : (B × F) →L[ℝ] (B × E) :=
  (ContinuousLinearMap.fst ℝ B F).prod ((j.toContinuousLinearMap.restrictScalars ℝ).comp
    (ContinuousLinearMap.snd ℝ B F))

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
/-- The inclusion indeed projects to the inclusion of projective spaces. -/
theorem projective_inclusion (z : F) (hz : z ≠ 0) :
    Projectivization.map j.toLinearMap j.injective (Projectivization.mk ℂ z hz) =
    Projectivization.mk ℂ (j z) ((map_ne_zero_iff j j.injective).mpr hz) := rfl

theorem induced_inner (x a : B) (v w : F) :
    ⟪v, induced A j x a w⟫_ℂ = ⟪j v, A x a (j w)⟫_ℂ := by
  let J := j.toContinuousLinearMap
  change ⟪v, J.adjoint (A x a (J w))⟫_ℂ = ⟪J v, A x a (J w)⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right]

/-- Identification of the pulled-back connection on the tautological line
with the tautological connection computed inside the subbundle. -/
theorem induced_connection :
    lineConnection (pulled A) Prod.snd (includeRep (B := B) j) = coefficient (induced A j) := by
  funext y
  ext u
  rw [lineConnection, projectedConnection_apply, coefficient_eval,
    fderiv_comp y (differentiableAt_snd (𝕜 := ℝ) (p := includeRep j y))
      (includeRep (B := B) j).differentiableAt,
    fderiv_snd, ContinuousLinearMap.fderiv]
  change (‖j y.2‖^2)⁻¹ • ⟪j y.2, j (u 0).2 + A y.1 (u 0).1 (j y.2)⟫_ℂ = _
  rw [j.norm_map, inner_add_right, inner_add_right, j.inner_map_map, induced_inner]

/-- Horizontal evaluation of the *ambient* O(1) curvature after the inclusion. -/
def includedForm (x a b : B) (p : ℙ ℂ F) : ℝ :=
  chernForm ((-1 : ℝ) • coefficient A) (x,j p.rep)
    (includeRep j (lift (induced A j) x p.rep a))
    (includeRep j (lift (induced A j) x p.rep b))

theorem includedForm_eq {x : B} (h : DifferentiableAt ℝ A x) (a b : B) (p : ℙ ℂ F) :
    includedForm A j x a b p = lineForm (induced A j) x a b p := by
  let J := includeRep (B := B) j
  have hv : j p.rep ≠ 0 := (map_ne_zero_iff j j.injective).mpr p.rep_ne_zero
  have hd : DifferentiableAt ℝ (projectedConnection (pulled A) Prod.snd) (J (x,p.rep)) :=
    differentiable_coefficient A h hv
  have he := chern_pullback (pulled A) Prod.snd J (x := (x,p.rep)) contDiffAt_snd
    J.contDiff.contDiffAt hd (lift (induced A j) x p.rep a) (lift (induced A j) x p.rep b)
  rw [J.fderiv, induced_connection] at he
  unfold includedForm lineForm coefficient
  unfold chernForm at he ⊢
  simp only [extDeriv_smul, neg_smul, one_smul, ContinuousAlternatingMap.neg_apply,
    Complex.neg_im, neg_div, neg_neg] at he ⊢
  exact he

variable [Nontrivial F] [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace (ℙ ℂ F)] [BorelSpace (ℙ ℂ F)]

/-- The projective fiber integral of the horizontal form corrected by the
mean of the ambient curvature. -/
def transgressed (x a b : B) : ℝ :=
  ∫ p, (includedForm A j x a b p - (-firstChern A x a b / Module.finrank ℂ E)) ∂fs F

theorem transgressed_eq {x : B} (h : DifferentiableAt ℝ A x) (a b : B) :
    transgressed A j x a b =
      firstChern A x a b / Module.finrank ℂ E -
      firstChern (induced A j) x a b / Module.finrank ℂ F := by
  unfold transgressed
  simp_rw [includedForm_eq A j h]
  rw [transgressed_integral _ (induced_differentiable A j h)]
  ring

omit [Nontrivial F] [BorelSpace (ℙ ℂ F)] in
/-- The ambient mean correction is the normalized negative trace.
This version uses the actual integrals on both projective spaces. -/
theorem mean_normalized [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (ℙ ℂ E)] [BorelSpace (ℙ ℂ E)]
    {x : B} (h : DifferentiableAt ℝ A x) (a b : B) :
    (∫ p, (includedForm A j x a b p - ∫ q, lineForm A x a b q ∂fs E) ∂fs F) =
      transgressed A j x a b := by
  rw [lineForm_integral A h, transgressed]

/-- Proposition 5.37 in the horizontal integral model. The frame and adapted
chart may change at every base point. The two integrability hypotheses
concern the ordinary Chern contractions on the base only. -/
theorem projective_subbundle_degree {S : Type*} [MeasurableSpace S]
    [Module ℂ B] {n : ℕ} (μ : Measure S) (e : S → Module.Basis (Fin n) ℂ B)
    (D : S → Gauge B E) (i : S → F →ₗᵢ[ℂ] E)
    (h : ∀ s, DifferentiableAt ℝ (D s) 0)
    (hE : Integrable (fun s => Bochner.contraction (e s) (firstChern (D s) 0)) μ)
    (hF : Integrable (fun s => Bochner.contraction (e s)
      (firstChern (induced (D s) (i s)) 0)) μ) :
    Bochner.degree μ e (fun s => transgressed (D s) (i s) 0) =
      Bochner.degree μ e (fun s => firstChern (D s) 0) / Module.finrank ℂ E -
      Bochner.degree μ e (fun s => firstChern (induced (D s) (i s)) 0) / Module.finrank ℂ F := by
  have he (s : S) : Bochner.contraction (e s) (transgressed (D s) (i s) 0) =
      Bochner.contraction (e s) (firstChern (D s) 0) / Module.finrank ℂ E -
      Bochner.contraction (e s) (firstChern (induced (D s) (i s)) 0) /
        Module.finrank ℂ F := by
    simp only [Bochner.contraction, transgressed_eq (D s) (i s) (h s),
      Finset.sum_sub_distrib, Finset.sum_div]
  simp only [Bochner.degree, he, integral_div]
  rw [integral_sub (hE.div_const _) (hF.div_const _), integral_div, integral_div]
  ring

/-- The same proposition with the correction defined by fiberwise averaging. -/
theorem degree_of_mean [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (ℙ ℂ E)] [BorelSpace (ℙ ℂ E)] {S : Type*} [MeasurableSpace S]
    [Module ℂ B] {n : ℕ} (μ : Measure S) (e : S → Module.Basis (Fin n) ℂ B)
    (D : S → Gauge B E) (i : S → F →ₗᵢ[ℂ] E)
    (h : ∀ s, DifferentiableAt ℝ (D s) 0)
    (hE : Integrable (fun s => Bochner.contraction (e s) (firstChern (D s) 0)) μ)
    (hF : Integrable (fun s => Bochner.contraction (e s)
      (firstChern (induced (D s) (i s)) 0)) μ) :
    Bochner.degree μ e (fun s a b => ∫ p, (includedForm (D s) (i s) 0 a b p -
        ∫ q, lineForm (D s) 0 a b q ∂fs E) ∂fs F) =
      Bochner.degree μ e (fun s => firstChern (D s) 0) / Module.finrank ℂ E -
      Bochner.degree μ e (fun s => firstChern (induced (D s) (i s)) 0) / Module.finrank ℂ F := by
  refine Eq.trans ?_ (projective_subbundle_degree μ e D i h hE hF)
  apply congrArg (Bochner.degree μ e)
  funext s a b
  exact mean_normalized (D s) (i s) (h s) a b

end NonlinearBKNMorphism.Subbundles.Projective537
