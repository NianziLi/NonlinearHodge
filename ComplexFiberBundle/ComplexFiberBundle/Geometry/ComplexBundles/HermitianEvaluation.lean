import ComplexFiberBundle.Geometry.KahlerFibrations.FiberKahlerDescent
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Smooth evaluation of a Hermitian tensor on varying coordinate vectors -/
noncomputable section
open Set
open scoped Manifold Topology ContDiff BigOperators
namespace NonlinearHodge.PaperGeometry.SuspendedMetric
universe u
variable (Y : ComplexManifold.{u})
local notation "J" => 𝓘(ℂ,Y.model)
local instance evaluationRealModel : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model

private def coordinateFunctional (form : Tensor Y) (good : PositiveHermitian Y form)
    (φ : Y.model → Y.carrier) (z u : Y.model) : Y.model →ₗ[ℂ] ℂ where
  toFun v := coefficient Y form φ u v z
  map_add' v w := by unfold coefficient; erw [map_add, good.add]
  map_smul' c v := by
    unfold coefficient
    erw [map_smul (mfderiv J J φ z) c v, good.smul]
    rfl

private theorem basis_expansion (form : Tensor Y) (good : PositiveHermitian Y form)
    (φ : Y.model → Y.carrier) (z u v : Y.model) {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ Y.model) :
    (∑ i, b.coord i v * coefficient Y form φ u (b i) z) = coefficient Y form φ u v z := by
  have h := congrArg (fun x => coordinateFunctional Y form good φ z u x) (b.sum_repr v)
  simpa only [map_sum, map_smul, smul_eq_mul] using! h

/-- Fixed-vector smoothness of a finite-dimensional Kähler tensor implies
smoothness of its evaluation on two variable tangent vectors. -/
theorem Kahler.smooth_evaluation {form : Tensor Y} (good : Kahler Y form)
    {O : Set Y.model} (hO : IsOpen O) (φ : Y.model → Y.carrier) (hφ : MDifferentiableOn J J φ O) :
    ContDiffOn ℝ ∞ (fun q : Y.model × (Y.model × Y.model) =>
      coefficient Y form φ q.2.1 q.2.2 q.1) (O ×ˢ univ) := by
  classical
  let b := Module.finBasis ℂ Y.model
  have hc (i) : ContDiff ℝ ∞ (b.coord i) :=
    (((b.coord i).toContinuousLinearMap).restrictScalars ℝ).contDiff
  let value := fun q : Y.model × (Y.model × Y.model) =>
    ∑ j, (b.coord j q.2.2) * star (∑ i,
      b.coord i q.2.1 * coefficient Y form φ (b j) (b i) q.1)
  have hs : ContDiffOn ℝ ∞ value (O ×ˢ univ) := by
    apply ContDiffOn.sum
    intro j _
    apply ((hc j).comp (contDiff_snd.comp contDiff_snd)).contDiffOn.mul
    apply Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn
    apply ContDiffOn.sum
    intro i _
    apply ((hc i).comp (contDiff_fst.comp contDiff_snd)).contDiffOn.mul
    exact (good.smooth hO φ hφ (b j) (b i)).comp contDiff_fst.contDiffOn (fun q h => h.1)
  apply hs.congr
  intro q _
  symm
  change (∑ j, _ * star (∑ i, _ * _)) = _
  simp_rw [basis_expansion Y form good.toPositiveHermitian]
  rw [← basis_expansion Y form good.toPositiveHermitian φ q.1 q.2.1 q.2.2 b]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun t => b.coord j q.2.2 * t) (good.hermitian _ _ _).symm

end NonlinearHodge.PaperGeometry.SuspendedMetric
