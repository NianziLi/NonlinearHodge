import ComplexFiberBundle.Geometry.Mabuchi.BesselSecondData
import ComplexFiberBundle.Geometry.Mabuchi.BesselLocalData

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
namespace ComplexFiberBundle.Analysis.Elliptic.Bessel
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E ι I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] (b : Module.Basis ι ℝ E)

/- Differentiating a function vanishing near a point gives a zero germ there. -/
omit [Fintype ι] in
private theorem jet_zero {f : E → ℝ} {x : E} (h : ∀ᶠ y in 𝓝 x, f y = 0) (w : List ι) :
    ∀ᶠ y in 𝓝 x, jet b w f y = 0 := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    filter_upwards [eventually_eventually_nhds.mpr ih] with y hy
    have he : jet b w f =ᶠ[𝓝 y] fun _ => 0 := hy
    change fderiv ℝ (jet b w f) y (b i) = 0
    rw [he.fderiv_eq,fderiv_fun_const]
    rfl

private theorem second_zero {f : E → ℝ} {x : E} (h : ∀ᶠ y in 𝓝 x, f y = 0)
    (P : ι → ι → E → ℝ) (Q : ι → E → ℝ) : ∀ᶠ y in 𝓝 x, second b P Q f y = 0 := by
  have h₁ : ∀ᶠ y in 𝓝 x, ∀ i, jet b [i] f y = 0 :=
    eventually_all.mpr fun i => jet_zero b h [i]
  have h₂ : ∀ᶠ y in 𝓝 x, ∀ i j, jet b [j,i] f y = 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => jet_zero b h [j,i]
  filter_upwards [h₁,h₂] with y hy hz
  simp [second,hy,hz]

theorem fourth_zero_outside {f : E → ℝ} {U : Set E} (hf : TestOn U f)
    (P R : ι → ι → E → ℝ) (Q S : ι → E → ℝ) {x : E} (hx : x ∉ U) :
    fourth b P Q R S f x = 0 := by
  have hn : x ∉ tsupport f := fun h => hx (hf.2 h)
  have h : ∀ᶠ y in 𝓝 x, f y = 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hn] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [fourth,(second_zero b (second_zero b h P Q) P Q).self_of_nhds,
    (second_zero b h R S).self_of_nhds,mul_zero,add_zero]

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  [Fintype I]

omit [Fintype ι] in
theorem mul_test_memLp {u : E → ℝ} (hu : MemLp u 2 μ) {f : E → ℝ} (hf : Test f) :
    MemLp (u * f) 2 μ :=
  hu.mul (show MemLp f ⊤ μ from hf.1.continuous.memLp_of_hasCompactSupport hf.2)

/-- Integrate a finite jet expansion against the square-integrable unknown.
No differentiability or integrability of its derivatives is needed. -/
theorem integrate_expansion {u χ f F : E → ℝ} (hu : MemLp u 2 μ)
    (hχ : Test χ) (hf : Test f) (hF : (∫ x, u x * F x ∂μ) = 0)
    (d : I → E → ℝ) (w : I → List ι) (hd : ∀ i, Test (d i))
    {m : ℕ} (a : Fin m → E → ℝ) (v : Fin m → List ι) (ha : ∀ i, Test (a i))
    (hex : ∀ x, χ x * op b f x - F x =
      (∑ i, χ x * d i x * jet b (w i) f x) + ∑ j, a j x * jet b (v j) f x) :
    (∫ x, (u * χ) x * op b f x ∂μ) =
      (∑ i, ∫ x, ((u * χ) * d i) x * jet b (w i) f x ∂μ) +
        ∑ j, ∫ x, (u * a j) x * jet b (v j) f x ∂μ := by
  let A := fun x => (u * χ) x * op b f x
  let B := fun i x => ((u * χ) * d i) x * jet b (w i) f x
  let D := fun j x => (u * a j) x * jet b (v j) f x
  have hA : Integrable A μ :=
    (mul_test_memLp μ hu hχ).integrable_mul ((hf.op b).memLp μ)
  have hB (i) (_ : i ∈ Finset.univ) : Integrable (B i) μ := by
    have ht : Test (χ * d i) := ⟨hχ.1.mul (hd i).1,hχ.2.mul_right⟩
    unfold B
    rw [mul_assoc u χ]
    exact (mul_test_memLp μ hu ht).integrable_mul ((hf.jet b _).memLp μ)
  have hD (j) (_ : j ∈ Finset.univ) : Integrable (D j) μ :=
    (mul_test_memLp μ hu (ha j)).integrable_mul ((hf.jet b _).memLp μ)
  have he : (fun x => u x * F x) =
      fun x => A x - ((∑ i, B i x) + ∑ j, D j x) := by
    funext x
    have h := congrArg (u x * ·) (hex x)
    simp only [mul_sub,mul_add,Finset.mul_sum,mul_assoc] at h
    simp only [A,B,D,Pi.mul_apply,mul_assoc]
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (sub_eq_iff_eq_add.mp h).symm)
  have hBD : Integrable (fun x => (∑ i, B i x) + ∑ j, D j x) μ :=
    (integrable_finsetSum _ hB).add (integrable_finsetSum _ hD)
  rw [he,integral_sub hA hBD,
    integral_add (integrable_finsetSum _ hB) (integrable_finsetSum _ hD),
    integral_finsetSum _ hB,integral_finsetSum _ hD] at hF
  exact sub_eq_zero.mp hF

end ComplexFiberBundle.Analysis.Elliptic.Bessel
end
