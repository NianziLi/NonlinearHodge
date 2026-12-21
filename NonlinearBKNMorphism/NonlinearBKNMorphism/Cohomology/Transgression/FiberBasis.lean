import NonlinearBKNMorphism.Cohomology.Transgression.FiberPush
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The normalization of the vertical basis

The same determinant occurs in the relative coefficients and in the
conversion of Haar measures. They cancel for an arbitrary real change
of vertical basis, including an orientation-reversing one.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SubmersionAtlas

open MeasureTheory Filter Set Coupling.Global
open scoped Topology ContDiff Manifold

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [TopologicalSpace S]
    [MeasurableSpace B] [MeasurableSpace V] [MeasurableSpace X]
    {μ : Measure X} {τ : Measure B} {ν : Measure V} {f : X → S}
    {q : OpenPartialHomeomorph S B}
    (P : SubmersionAtlas μ τ ν f q)

omit [NormedSpace ℝ B] [NormedSpace ℝ V] [ChartedSpace (B × V) X] in
private theorem refactor_patch {σ σ' : Measure (B × V)} (h : σ = σ')
    (c : DensityChart μ σ) :
    ∃ d : DensityChart μ σ', d.chart = c.chart ∧ d.jac = c.jac := by
  subst σ'
  exact ⟨c,rfl,rfl⟩

/-- Re-factor the product measure while keeping all coordinate
maps and partition weights fixed. -/
theorem changeHaar_exists {τ' : Measure B} {ν' : Measure V} (h : τ.prod ν = τ'.prod ν') :
    ∃ Q : SubmersionAtlas μ τ' ν' f q, ∃ r : Fin P.count ≃ Fin Q.count,
      (∀ i, (Q.patch (r i)).chart = (P.patch i).chart) ∧ (∀ i, Q.weight (r i) = P.weight i) := by
  choose c hc hj using fun i => refactor_patch h (P.patch i)
  let Q : SubmersionAtlas μ τ' ν' f q := {
    count := P.count
    patch := c
    forward := fun i => by rw [hc]; exact P.forward i
    inverse := fun i => by rw [hc]; exact P.inverse i
    jac := fun i => by rw [hc,hj]; exact P.jac i
    projects := fun i => by rw [hc]; exact P.projects i
    reads := fun i => by rw [hc]; exact P.reads i
    weight := P.weight
    smooth := P.smooth
    support := fun i => by rw [hc]; exact P.support i
    compact := P.compact
    nonneg := P.nonneg
    partition := P.partition }
  exact ⟨Q, Equiv.refl _,hc,fun _ => rfl⟩

variable {d l : ℕ} [BorelSpace V] [FiniteDimensional ℝ V]
    (e b : Module.Basis (Fin d) ℝ V)

omit [BorelSpace V] [FiniteDimensional ℝ V] [MeasurableSpace B] [MeasurableSpace V] in
theorem relativeEval_basis (a : Fin l → B)
    (α : (B × V) [⋀^Fin (d+l)]→L[ℝ] ℝ) :
    relativeEval b a α = e.det b * relativeEval e a α := by
  let T := (e.equiv b (Equiv.refl _)).toLinearMap
  let L := (ContinuousLinearMap.inr ℝ B V).toLinearMap
  have h : T ∘ e = ⇑b := funext fun i => e.equiv_apply i b (Equiv.refl _)
  have hd := e.det_comp T e
  rw [h,e.det_self,mul_one] at hd
  have he := slots_det e L α.toAlternatingMap (fun i => (a i,0)) T
  rw [h,← hd] at he
  exact he

omit [MeasurableSpace B] in
theorem basisHaar_eq :
    e.addHaar = Real.toNNReal |e.det b| • b.addHaar := by
  have h : e.det b * b.det e = 1 := by
    have he : e.det e = e.det b * b.det e :=
      DFunLike.congr_fun (e.det.eq_smul_basis_det b) (⇑e)
    exact he.symm.trans e.det_self
  apply (e.addHaar_eq_iff _).mpr
  change (Real.toNNReal |e.det b| • b.addHaar) (parallelepiped e) = 1
  rw [smul_apply, Measure.addHaar_parallelepiped]
  change ENNReal.ofReal |e.det b| * ENNReal.ofReal |b.det e| = 1
  rw [← ENNReal.ofReal_mul (abs_nonneg _),← abs_mul,h,abs_one,ENNReal.ofReal_one]

omit [NormedAddCommGroup B] [NormedSpace ℝ B] in
theorem basisHaar_prod_eq :
    τ.prod e.addHaar = (Real.toNNReal |e.det b| • τ).prod b.addHaar := by
  rw [basisHaar_eq e b, Measure.prod_smul_right,Measure.prod_smul_left]

private theorem sign_det (x y : ℝ) :
    Real.sign (x * y) * x = |x| * Real.sign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg hx hy),Real.sign_of_neg hy]; ring
    · simp
    · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hx hy),Real.sign_of_pos hy]; ring
  · simp
  · rw [abs_of_pos hx]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hx hy),Real.sign_of_neg hy]; ring
    · simp
    · rw [Real.sign_of_pos (mul_pos hx hy),Real.sign_of_pos hy]; ring

variable [FiniteDimensional ℝ B] {k : ℕ}
    {e : Module.Basis (Fin (2*k)) ℝ V} (b : Module.Basis (Fin (2*k)) ℝ V)
    (P : SubmersionAtlas μ τ e.addHaar f q) (O : Subfibrations.TwoForm (B × V) X)
    (γ : X → (B × V) [⋀^Fin (2*k+l)]→L[ℝ] ℝ)

private theorem formCoeff_basis (a : Fin l → B) (i : Fin P.count) (t : B × V) :
    P.formCoeff b O γ a i t = |e.det b| * P.formCoeff e O γ a i t := by
  have h : P.verticalCoeff b O i t = e.det b * P.verticalCoeff e O i t :=
    relativeEval_basis e b (fun i : Fin 0 => i.elim0)
      (powerPlot O k (P.patch i).chart.symm t)
  unfold formCoeff orientation
  rw [h,relativeEval_basis e b a,← mul_assoc,sign_det,mul_assoc]

omit [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [MeasurableSpace B] in
private theorem integral_basis (g : V → ℝ) :
    (∫ z, g z ∂e.addHaar) = |e.det b| * ∫ z, g z ∂b.addHaar := by
  rw [basisHaar_eq e b, integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul,
    Real.coe_toNNReal _ (abs_nonneg _)]

private theorem compare_push {τ' : Measure B} (Q : SubmersionAtlas μ τ' b.addHaar f q)
    (r : Fin P.count ≃ Fin Q.count)
    (hc : ∀ i, (Q.patch (r i)).chart = (P.patch i).chart)
    (hw : ∀ i, Q.weight (r i) = P.weight i)
    (a : Fin l → B) (y : B) :
    Q.pushForm b O γ a y = P.pushForm e O γ a y := by
  unfold pushForm fiberIntegral integrate slice
  rw [← Equiv.sum_comp r]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (z : V) : Q.localize (Q.formCoeff b O γ a) (r i) (y,z) =
      |e.det b| * P.localize (P.formCoeff e O γ a) i (y,z) := by
    rw [localize, localize, ← mul_left_comm (P.cutoff i _) |e.det b|,
      ← formCoeff_basis b P O γ a i]
    unfold cutoff formCoeff orientation verticalCoeff inProduct
    rw [hc i, hw i]
  simp_rw [he,integral_const_mul]
  exact (integral_basis b _).symm

theorem exists_pushForm_basis :
    ∃ Q : SubmersionAtlas μ (Real.toNNReal |e.det b| • τ) b.addHaar f q,
      ∀ (a : Fin l → B) (y : B), Q.pushForm b O γ a y = P.pushForm e O γ a y := by
  obtain ⟨Q,r,hc,hw⟩ := P.changeHaar_exists (basisHaar_prod_eq e b)
  exact ⟨Q, compare_push b P O γ Q r hc hw⟩

end NonlinearBKNMorphism.Bochner.SubmersionAtlas

