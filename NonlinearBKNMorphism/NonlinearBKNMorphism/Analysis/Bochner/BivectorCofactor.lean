import NonlinearBKNMorphism.Analysis.Bochner.ExteriorPowerPlots

/-!
# The complementary exterior power in arbitrary real coordinates

For a positive Hermitian form the volume times the inverse skew matrix
gives the oriented coefficients of the penultimate power. Here the
coordinate change can be any real isomorphism. In particular the
projection charts used for integration need not be holomorphic.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.BivectorCofactor

open Matrix Coupling Coupling.Global
open scoped Manifold ContDiff

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]
    {Ω : Subfibrations.TwoForm B S} (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    {n d : ℕ} {fr : S → Module.Basis (Fin n) ℂ B} (hu : Unitary Ω fr)
    (b : Module.Basis (Fin d) ℝ B) (s : S) (e : B ≃L[ℝ] B)

local instance realBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance realDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

open private minusI minusI_apply det_minusI
  from NonlinearBKNMorphism.Analysis.Bochner.KahlerBalance

def skew (Ω : Subfibrations.TwoForm B S) (b : Module.Basis (Fin d) ℝ B)
    (s : S) (e : B ≃L[ℝ] B) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => val Ω s ![e.symm (b j),e.symm (b i)]

private theorem eval_neg (v w : B) :
    (baseMetric Ω hΩ).form s (minusI v) w = val Ω s ![w,v] := by
  rw [minusI_apply, map_neg, LinearMap.neg_apply, baseMetric_form Ω hΩ]
  exact (swap_two (val Ω s) w v).symm

include hΩ hu in
theorem top (hd : d = 2 * n) :
    |wedgeEval (e.symm ∘ b) (omegaTop Ω fr s)| =
      (n.factorial : ℝ) * Real.sqrt |(skew Ω b s e).det| := by
  subst d
  rw [omegaTop,exterior_fundamental hu,wedgeEval_eq_gram hΩ hu]
  let L := e.toLinearEquiv.toLinearMap
  let R := e.symm.toLinearEquiv.toLinearMap
  let K := (L.comp minusI).comp R
  let G := ((baseMetric Ω hΩ).form s).comp R R
  have hk (v : B) : K (K v) = -v := by
    change e (minusI (e.symm (e (minusI (e.symm v))))) = _
    rw [e.symm_apply_apply,minusI_apply,minusI_apply,smul_neg,smul_smul,
      Complex.I_mul_I,neg_one_smul,neg_neg,map_neg,e.apply_symm_apply]
  have he : skew Ω b s e = LinearMap.BilinForm.toMatrix b (G.comp K LinearMap.id) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    change val Ω s ![e.symm (b j),e.symm (b i)] =
      (baseMetric Ω hΩ).form s (e.symm (e (minusI (e.symm (b i))))) (e.symm (b j))
    rw [e.symm_apply_apply,eval_neg hΩ]
  rw [he,LinearMap.BilinForm.toMatrix_comp b b,Matrix.det_mul,Matrix.det_mul,
    Matrix.det_transpose,LinearMap.det_toMatrix,LinearMap.det_toMatrix,
    LinearMap.det_id,mul_one,abs_mul,det_minusI K hk,one_mul]
  congr 4
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply]
  rfl

def dual (b : Module.Basis (Fin d) ℝ B) (e : B ≃L[ℝ] B) (i : Fin d) : Module.Dual ℝ B :=
  (b.coord i).comp e.toLinearEquiv.toLinearMap

include hu hΩ in
theorem inverse (i j : Fin d) :
    contraction (fr s) (fun u v =>
      dual b e i u * dual b e j v - dual b e i v * dual b e j u) =
      (skew Ω b s e)⁻¹ i j := by
  let J := -minusI (B := B)
  have hJ (v : B) : J v = Complex.I • v := by simp [J,minusI_apply]
  let G := ((baseMetric Ω hΩ).form s).comp minusI LinearMap.id
  have unit (i j) : (baseMetric Ω hΩ).form s (realFrame (fr s) i) (realFrame (fr s) j) =
      if i = j then 1 else 0 := hu s i j
  have he (v : B) : ∑ i, G v (realFrame (fr s) i) • (Complex.I • realFrame (fr s) i) = v := by
    have h := congrArg J (unitary_expansion _ _ unit (minusI v))
    rw [map_sum, hJ (minusI v)] at h
    simp only [map_smul] at h
    simp only [hJ, minusI_apply, smul_neg, smul_smul, Complex.I_mul_I,
      neg_one_smul, neg_neg] at h
    simpa only [G, LinearMap.BilinForm.comp_apply, LinearMap.id_apply, minusI_apply] using h
  have inv := inverse_matrix b e.toLinearEquiv.toLinearMap e.symm.toLinearEquiv.toLinearMap
    e.symm_apply_apply e.apply_symm_apply _ _ G he
  have m : skew Ω b s e = Matrix.of fun i j => G (e.symm (b i)) (e.symm (b j)) := by
    ext i j
    exact (eval_neg hΩ s _ _).symm
  erw [m, Matrix.inv_eq_right_inv inv]
  simp only [Matrix.of_apply, Fintype.sum_sum_type, realFrame, Sum.elim_inl,
    Sum.elim_inr, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, mul_neg,
    Finset.sum_neg_distrib, contraction, dual, LinearMap.comp_apply,
    Finset.sum_add_distrib, sub_eq_add_neg]

include hΩ hu in
theorem complementary (hd : d = 2 * n) (hn : 0 < n)
    (hdet : (skew Ω b s e).det ≠ 0) (i j : Fin d) :
    let U := exterior (fr s) (fun a v => val Ω s ![a,v])
    let vol := wedgeEval (e.symm ∘ b) (U ^ n)
    ((n.factorial : ℝ) / n) * (Real.sqrt |(skew Ω b s e).det| * (skew Ω b s e)⁻¹ i j) =
      wedgeEval (e.symm ∘ b) (ExteriorAlgebra.ι ℝ (dual b e i) *
        ExteriorAlgebra.ι ℝ (dual b e j) * U ^ (n-1)) / vol * |vol| := by
  intro U vol
  have hv : |vol| = (n.factorial : ℝ) * Real.sqrt |(skew Ω b s e).det| :=
    top hΩ hu b s e hd
  have h0 : vol ≠ 0 := abs_pos.mp (hv.symm ▸
    mul_pos (by positivity) (Real.sqrt_pos.mpr (abs_pos.mpr hdet)))
  have eq :
      ExteriorAlgebra.ι ℝ (dual b e i) * ExteriorAlgebra.ι ℝ (dual b e j) * U ^ (n-1) =
      ((skew Ω b s e)⁻¹ i j / n) • U ^ n := by
    unfold U
    rw [← exterior_covectors (fr s),exterior_fundamental hu,wedge_contraction _ hn,
      inverse hΩ hu]
  rw [eq,map_smul,smul_eq_mul]
  change _ = _ * vol / vol * |vol|
  rw [mul_div_cancel_right₀ _ h0,hv]
  ring

end NonlinearBKNMorphism.Bochner.BivectorCofactor
