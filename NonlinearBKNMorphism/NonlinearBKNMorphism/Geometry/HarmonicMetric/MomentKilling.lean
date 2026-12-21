import NonlinearBKNMorphism.Geometry.HarmonicMetric.MetricPreservation

/-!
# Holomorphic Hamiltonian fields preserve the fiber metric

The differential of the moment function is prescribed by the form
and the field. It is continuously differentiable at the specified point.
Symmetry of its derivative cancels the two moment terms in Cartan's
identity. Complex linearity of the derivative of the field then gives
the Killing equation.
-/

noncomputable section

open Filter VectorField
open scoped ContDiff Topology

namespace NonlinearBKNMorphism.HarmonicMetric

open Coupling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℝ E] {X : E → E} {μ : E → ℝ}
    {W : E → TwoForm E} {g : E → E → E → ℝ}

/-- The first-order moment equation already implies the second-order
regularity needed for the symmetric Hessian. -/
theorem moment_c2 (hx : ContDiffAt ℝ 1 X 0) (hw : ContDiffAt ℝ 1 W 0)
    (hd : ∀ᶠ z in 𝓝 (0:E), DifferentiableAt ℝ μ z ∧
      ∀ a, fderiv ℝ μ z a = W z ![a,X z]) :
    ContDiffAt ℝ 2 μ 0 := by
  have hA (a : E) : ContDiffAt ℝ 1
      (fun z => (Graphs.Hamiltonian.bilinear (W z) a).toContinuousLinearMap) 0 := by
    rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
    intro b
    let ev : TwoForm E →L[ℝ] ℝ := ContinuousAlternatingMap.apply ℝ E ℝ ![a,b]
    exact (ev.contDiff.contDiffAt.comp (0:E) hw).contDiffWithinAt
  have hd' : ∀ᶠ z in 𝓝 (0:E), HasFDerivAt μ (fderiv ℝ μ z) z :=
    hd.mono fun z hz => hz.1.hasFDerivAt
  refine (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
    ⟨fderiv ℝ μ, ⟨_,hd',fun _ h => h⟩,?_⟩
  rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
  intro a
  rw [contDiffWithinAt_univ]
  exact ((hA a).clm_apply hx).congr_of_eventuallyEq (hd.mono fun z hz => hz.2 a)

/-- A holomorphic Hamiltonian vector field is Killing for the metric
associated to the closed two-form. Only local equations are needed. -/
theorem moment_killing (hx : ContDiffAt ℝ 1 X 0) (hh : DifferentiableAt ℂ X 0)
    (hw : ContDiffAt ℝ 1 W 0) (hc : extDeriv W 0 = 0)
    (hm : ∀ᶠ z in 𝓝 (0:E), ∀ a b, g z a b = W z ![a,Complex.I • b])
    (hd : ∀ᶠ z in 𝓝 (0:E), DifferentiableAt ℝ μ z ∧
      ∀ a, fderiv ℝ μ z a = W z ![a,X z])
    (a b : E) : metricLie g X 0 a b = 0 := by
  let V (v : E) (_ : E) := v
  let K (v : E) := lieBracket ℝ X (V v) 0
  have dv (v : E) : DifferentiableAt ℝ (V v) 0 := differentiableAt_const _
  have hk (v : E) : K v = -fderiv ℂ X 0 v := by
    unfold K V lieBracket
    rw [fderiv_fun_const, hh.fderiv_restrictScalars ℝ]
    simp
  have hj : K (Complex.I • b) = Complex.I • K b := by rw [hk,hk,map_smul,smul_neg]
  have hμ := moment_c2 hx hw hd
  have hs := hμ.isSymmSndFDerivAt (by simp)
  have hμ' : DifferentiableAt ℝ (fderiv ℝ μ) 0 :=
    (hμ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have dp (v w : E) : fderiv ℝ (pairing W X (V v)) 0 w =
      -fderiv ℝ (fderiv ℝ μ) 0 w v := by
    have he : pairing W X (V v) =ᶠ[𝓝 (0:E)] -(fun z => fderiv ℝ μ z v) := by
      filter_upwards [hd] with z hz
      exact (swap_two (W z) (X z) v).trans (congrArg Neg.neg (hz.2 v).symm)
    rw [he.fderiv_eq,fderiv_neg,fderiv_clm_apply hμ' (differentiableAt_const v)]
    simp
  have eq := cartan_two (hw.differentiableAt one_ne_zero) (hx.differentiableAt one_ne_zero)
    (dv a) (dv (Complex.I • b))
  have he : pairing W (V a) (V (Complex.I • b)) =ᶠ[𝓝 (0:E)] fun z => g z a b :=
    hm.mono fun z hz => (hz a b).symm
  have hv : lieBracket ℝ (V a) (V (Complex.I • b)) 0 = 0 := by simp [lieBracket,V]
  have h0 : W 0 ![0,X 0] = 0 := (W 0).map_coord_zero 0 rfl
  rw [hc, he.fderiv_eq,dp,dp,hv,h0] at eq
  change 0 = fderiv ℝ (fun z => g z a b) 0 (X 0) -
    -fderiv ℝ (fderiv ℝ μ) 0 a (Complex.I • b) +
    -fderiv ℝ (fderiv ℝ μ) 0 (Complex.I • b) a -
    W 0 ![K a,Complex.I • b] + W 0 ![K (Complex.I • b),a] - 0 at eq
  rw [hs.eq a (Complex.I • b),sub_add_cancel,hj,swap_two (W 0) (Complex.I • K b) a,
    ← hm.self_of_nhds,← hm.self_of_nhds,sub_zero,← sub_eq_add_neg] at eq
  exact eq.symm

end NonlinearBKNMorphism.HarmonicMetric
