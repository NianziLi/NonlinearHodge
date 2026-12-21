import NonlinearBKNMorphism.Cohomology.Transgression.FiberPowerIntegral
import NonlinearBKNMorphism.Cohomology.Transgression.PowerProjection

/-!
# Homogeneity of the fiber integrals

Scale the input two-form while keeping the same reference orientation.
The volume and the raw transgression have consecutive scaling exponents.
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

section Scaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem scaled_power (r : ℝ) (γ : Coupling.TwoForm E) (m : ℕ) (v : Fin (2*m) → E) :
    exteriorPower m (r • γ) v = r^m * exteriorPower m γ v := by
  have he : Graphs.Hamiltonian.bilinear (r • γ) = r • Graphs.Hamiltonian.bilinear γ := by
    ext a b
    rfl
  have hd : degreeTwo (r • γ) = r • degreeTwo γ := by
    simp only [degreeTwo, he, LinearMap.smul_apply, Finset.smul_sum, map_smul,
      mul_smul_comm, smul_comm (2:ℝ)⁻¹ r]
  rw [exteriorPower_apply,exteriorPower_apply,hd,smul_pow,map_smul,smul_eq_mul]

end Scaling

variable (r : ℝ)

theorem fiberVolume_smul (y : B) :
    P.fiberVolume e O (r • α) y = r^k * P.fiberVolume e O α y := by
  have he : P.volumeCoeff e O (r • α) = fun i t => r^k * P.volumeCoeff e O α i t := by
    funext i t
    have hw : plot (r • α) (P.patch i).chart.symm t =
        r • plot α (P.patch i).chart.symm t := rfl
    unfold volumeCoeff verticalCoeff powerPlot
    rw [hw, scaled_power,mul_left_comm]
  rw [fiberVolume,fiberVolume,he,fiberIntegral_scale]

theorem fiberPair_smul (a b y : B) :
    P.fiberPair e O (r • α) a b y = r^(k+1) * P.fiberPair e O α a b y := by
  have he : P.pairCoeff e O (r • α) a b = fun i t => r^(k+1) * P.pairCoeff e O α a b i t := by
    funext i t
    have hw : plot (r • α) (P.patch i).chart.symm t =
        r • plot α (P.patch i).chart.symm t := rfl
    unfold pairCoeff powerPlot
    rw [hw, scaled_power,mul_left_comm]
  rw [fiberPair,fiberPair,he,fiberIntegral_scale,mul_div_assoc]

end NonlinearBKNMorphism.Bochner.SubmersionAtlas

