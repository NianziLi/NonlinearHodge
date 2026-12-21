import NonlinearBKNMorphism.Cohomology.Transgression.FiberPush
import NonlinearBKNMorphism.Cohomology.Transgression.HorizontalSlots

/-!
# The differential form defined by a relative integral

The linearity of integration, applied to integrable chart summands,
gives a continuous alternating form in each base chart. The chart
representative is smooth on its actual domain.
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
    [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]
    {k : ℕ} (e : Module.Basis (Fin (2*k)) ℝ V)
    (O α : Subfibrations.TwoForm (B × V) X)
    {l : ℕ} (γ : X → (B × V) [⋀^Fin (2*k+l)]→L[ℝ] ℝ)
    (a : Fin l → B)

section Alternation

omit [MeasurableSpace B] in
private theorem alternating_continuous (F : B [⋀^Fin l]→ₗ[ℝ] ℝ) : Continuous F := by
  induction l with
  | zero =>
    have he : ⇑F = fun _ => F 0 := funext fun a => congrArg F (Subsingleton.elim _ _)
    rw [he]
    exact continuous_const
  | succ l ih =>
    let b := Module.finBasis ℝ B
    have he : (⇑F) = fun v : Fin (l+1) → B => ∑ i, b.coord i (v 0) *
        F.curryLeft (b i) (v ∘ Fin.succ) := by
      funext v
      let L := F.toMultilinearMap.toLinearMap v 0
      have h : L (v 0) = F v := by
        change F (Function.update v 0 (v 0)) = _
        rw [Function.update_eq_self]
      rw [← h]
      conv_lhs => rw [← b.sum_repr (v 0),map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
      have hu : Function.update v 0 (b i) = Fin.cons (b i) (v ∘ Fin.succ) := by
        funext j
        cases j using Fin.cases with
        | zero => simp
        | succ j => simp
      exact congrArg (_ * ·) (congrArg F hu)
    rw [he]
    apply continuous_finsetSum
    intro i _
    exact ((b.coord i).continuous_of_finiteDimensional.comp (continuous_apply 0)).mul
      ((ih (F.curryLeft (b i))).comp (continuous_pi fun j => continuous_apply j.succ))

variable {P e O γ}
    [BorelSpace V] [ν.IsAddHaarMeasure]

theorem Orients.exists_tensor (ho : P.Orients e O) (hg : P.RegularForm γ)
    {y : B} (hy : y ∈ q.target) :
    ∃ F : B [⋀^Fin l]→L[ℝ] ℝ, ∀ a, F a = P.pushForm e O γ a y := by
  let G (i : Fin P.count) (z : V) := (P.cutoff i (y,z) * P.orientation e O i (y,z)) •
    horizontalPart e (P.inProduct γ i (y,z))
  have hG (i : Fin P.count) (z : V) (a : Fin l → B) :
      G i z a = P.localize (P.formCoeff e O γ a) i (y,z) := by
    change (P.cutoff i (y,z) * P.orientation e O i (y,z)) *
      relativeEval e a (P.inProduct γ i (y,z)) = P.cutoff i (y,z) *
      (P.orientation e O i (y,z) * relativeEval e a (P.inProduct γ i (y,z)))
    rw [mul_assoc]
  have hi (i : Fin P.count) (a : Fin l → B) : Integrable (fun z => G i z a) ν := by
    simp_rw [hG]
    exact (P.localize_supported _).integrable (ho.form_regular a hg).localize hy i
  let F : B [⋀^Fin l]→ₗ[ℝ] ℝ := {
    toFun a := ∑ i, ∫ z, G i z a ∂ν
    map_update_add' := by
      intro _ a p x y
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [AlternatingMap.map_update_add]
      exact integral_add (hi i _) (hi i _)
    map_update_smul' := by
      intro _ a p r x
      simp only [AlternatingMap.map_update_smul, RingHom.id_apply,
        smul_eq_mul, integral_const_mul, Finset.mul_sum]
    map_eq_zero_of_eq' := by
      intro a i j h hij
      have hz (k z) : G k z a = 0 := (G k z).map_eq_zero_of_eq a h hij
      simp [hz] }
  refine ⟨⟨⟨F.toMultilinearMap, alternating_continuous F⟩, F.map_eq_zero_of_eq'⟩,fun a => ?_⟩
  change (∑ i, ∫ z, G i z a ∂ν) = _
  simp_rw [hG]
  rfl

end Alternation

/-- The unique continuous alternating form with the prescribed coefficients,
extended by zero where the integral does not represent a form. -/
def chartPush (y : B) : B [⋀^Fin l]→L[ℝ] ℝ := by
  classical
  exact if h : ∃ F : B [⋀^Fin l]→L[ℝ] ℝ, ∀ u, F u = P.pushForm e O γ u y
    then h.choose else 0

variable {P e O γ} [BorelSpace V] [ν.IsAddHaarMeasure]

theorem Orients.chartPush_apply (ho : P.Orients e O) (hg : P.RegularForm γ)
    {y : B} (hy : y ∈ q.target) :
    P.chartPush e O γ y a = P.pushForm e O γ a y := by
  unfold chartPush
  rw [dite_eq_left (ho.exists_tensor hg hy)]
  exact (ho.exists_tensor hg hy).choose_spec _

theorem Orients.chartPush_smooth (ho : P.Orients e O) (hg : P.RegularForm γ) :
    ContDiffOn ℝ ∞ (P.chartPush e O γ) q.target := by
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_of_exterior_eval
  intro u
  exact (((ho.pushForm_smooth u hg).congr
    (fun _ hz => ho.chartPush_apply u hg hz)).contDiffAt (q.open_target.mem_nhds hy))

end NonlinearBKNMorphism.Bochner.SubmersionAtlas

