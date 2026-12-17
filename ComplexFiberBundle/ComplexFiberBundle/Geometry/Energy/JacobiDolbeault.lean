import ComplexFiberBundle.Geometry.Energy.JacobiSmoothEvolution

/-!
Differentiate a frozen linear evolution in a complex parameter.
The conventions for the Dolbeault coefficient and time derivative
are tested against all linear functionals.
-/

noncomputable section
open Complex Filter
open scoped ContDiff Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Dirichlet.Evolution

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

private theorem scalar_value {f : ℂ → ℂ} {z d : ℂ} (h : ScalarBar f z d)
    {D : ℂ →L[ℝ] ℂ} (hd : HasFDerivAt f D z) :
    d = (2 : ℂ)⁻¹ * (D 1 + I * D I) := by
  obtain ⟨D',hD',he⟩ := h
  rw [← hd.unique hD'] at he
  rw [he, ← mul_assoc I I, Complex.I_mul_I]
  ring

private theorem scalar_bar_exists {f : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ ∞ f z) :
    ∃ d, ScalarBar f z d := by
  let D := fderiv ℝ f z
  refine ⟨(2 : ℂ)⁻¹ * (D 1 + I * D I), D, (h.differentiableAt (by simp)).hasFDerivAt,?_⟩
  have hi : (I : ℂ)^2 = -1 := by rw [pow_two, I_mul_I]
  ring_nf
  rw [hi]
  ring

private theorem partial_time (f : ℝ × ℂ → ℂ) (t : ℝ) (z : ℂ)
    (hf : DifferentiableAt ℝ f (t,z)) :
    HasDerivAt (fun r => f (r,z)) (fderiv ℝ f (t,z) (1,0)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))

private theorem partial_space (f : ℝ × ℂ → ℂ) (t : ℝ) (z : ℂ)
    (hf : DifferentiableAt ℝ f (t,z)) :
    HasFDerivAt (fun w => f (t,w))
      ((fderiv ℝ f (t,z)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) z := by
  have hv : HasFDerivAt (fun w : ℂ => (t,w)) (ContinuousLinearMap.inr ℝ ℝ ℂ) z :=
    (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
  exact hf.hasFDerivAt.comp z hv

private theorem mixed_rate (f : ℝ × ℂ → ℂ) (t : ℝ) (z : ℂ)
    (hf : ∀ r, ContDiffAt ℝ ∞ f (r,z)) (u : ℂ → ℂ)
    (ht : ∀ w, HasDerivAt (fun r => f (r,w)) (u w) t) :
    HasFDerivAt u
      (((fderiv ℝ (fderiv ℝ f) (t,z)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)).flip (1,0)) z := by
  let F := fderiv ℝ f
  let A := fderiv ℝ F (t,z)
  have e₁ : ∀ᶠ p in 𝓝 (t,z), DifferentiableAt ℝ f p :=
    (((hf t).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ h => h.differentiableAt (by simp)
  have e₂ : u =ᶠ[𝓝 z] fun w => F (t,w) (1,0) := by
    have hc : ContinuousAt (fun w : ℂ => (t,w)) z := continuousAt_const.prodMk_nhds continuousAt_id
    filter_upwards [hc.eventually e₁] with w he
    exact (ht w).unique (partial_time f t w he)
  have smooth : ContDiffAt ℝ ∞ F (t,z) := (hf t).fderiv_right (by simp)
  have hF : HasFDerivAt F A (t,z) := (smooth.differentiableAt (by simp)).hasFDerivAt
  have Hu : HasFDerivAt u
      ((A.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)).flip (1,0)) z := by
    have H : HasFDerivAt (fun w : ℂ => (t,w)) (ContinuousLinearMap.inr ℝ ℝ ℂ) z :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have g := (hF.comp z H).clm_apply (hasFDerivAt_const (1,0) z)
    apply HasFDerivAt.congr_of_eventuallyEq _ e₂
    simpa using g
  exact Hu

private theorem mixed_space (f : ℝ × ℂ → ℂ) (t : ℝ) (z : ℂ)
    (hf : ContDiffAt ℝ ∞ f (t,z)) (x : ℂ) :
    HasDerivAt (fun r => fderiv ℝ f (r,z) (0,x))
      ((fderiv ℝ (fderiv ℝ f) (t,z)) (1,0) (0,x)) t := by
  let F := fderiv ℝ f
  let A := fderiv ℝ F (t,z)
  have smooth : ContDiffAt ℝ ∞ F (t,z) := hf.fderiv_right (by simp)
  have hF : HasFDerivAt F A (t,z) := (smooth.differentiableAt (by simp)).hasFDerivAt
  have ht' : HasDerivAt (fun r : ℝ => (r,z)) ((1:ℝ),(0:ℂ)) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t z)
  have q := hF.comp_hasDerivAt t ht'
  have g := q.clm_apply (hasDerivAt_const t ((0:ℝ),x))
  simpa using g

/-- The spatial Dolbeault coefficient differentiates in time if the
function is jointly smooth, with derivative the Dolbeault coefficient
of its time derivative. -/
theorem scalar_bar_time (f : ℝ × ℂ → ℂ) (t : ℝ) (z : ℂ)
    (hf : ∀ r, ContDiffAt ℝ ∞ f (r,z)) (u : ℂ → ℂ)
    (ht : ∀ w, HasDerivAt (fun r => f (r,w)) (u w) t)
    (v : ℝ → ℂ) (hv : ∀ r, ScalarBar (fun w => f (r,w)) z (v r))
    (d : ℂ) (hd : ScalarBar u z d) : HasDerivAt v d t := by
  let A := fderiv ℝ (fderiv ℝ f) (t,z)
  have Hu := mixed_rate f t z hf u ht
  have H := mixed_space f t z (hf t)
  have symm : IsSymmSndFDerivAt ℝ f (t,z) := (hf t).isSymmSndFDerivAt (by simp)
  have e : d = (2 : ℂ)⁻¹ * (A (1,0) (0,1) + I * A (1,0) (0,I)) := by
    rw [show A (1,0) (0,I)=A (0,I) (1,0) from symm _ _,
      show A (1,0) (0,1)=A (0,1) (1,0) from symm _ _]
    have hh := scalar_value hd Hu
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply] at hh
    exact hh
  have he (r : ℝ) : v r = (2 : ℂ)⁻¹ * (fderiv ℝ f (r,z) (0,1) +
      I * fderiv ℝ f (r,z) (0,I)) := by
    have hh := scalar_value (hv r) (partial_space f r z ((hf r).differentiableAt (by simp)))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hh
    exact hh
  rw [e, show v = _ from funext he]
  exact ((H 1).add ((H I).const_mul I)).const_mul ((2 : ℂ)⁻¹)

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

theorem Smooth.dbar {f : ℂ → L} {z : ℂ} (h : Smooth f z) : ∃ d, DbarAt f z d := by
  let b := Module.finBasis ℂ L
  choose a ha using fun i => scalar_bar_exists (h (b.coord i))
  refine ⟨∑ i, a i • b i,?_⟩
  intro l
  have e (w : ℂ) : l (f w) = ∑ i, l (b i) * b.coord i (f w) := by
    conv_lhs => rw [← b.sum_repr (f w)]
    simp only [map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [show (fun w => l (f w)) = _ from funext e, map_sum]
  simp only [map_smul,smul_eq_mul]
  have hv : (∑ i, a i * l (b i)) = ∑ i, l (b i) * a i :=
    Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [hv]
  exact ScalarBar.sum _ (fun i w => l (b i) * b.coord i (f w))
    (fun i => l (b i) * a i) (fun i => (ha i).scale (l (b i)))

theorem dbar_apply {f : ℂ → Module.End ℂ L} {g : Module.End ℂ L} {z : ℂ}
    {y : ℂ → L} {u : L} (h : ∀ v, DbarAt (fun w => f w v) z (g v))
    (k : DbarAt y z u) :
    DbarAt (fun w => f w (y w)) z (f z u + g (y z)) := by
  intro l
  let b := Module.finBasis ℂ L
  have ex (A : Module.End ℂ L) (x : L) :
      l (A x) = ∑ i, b.coord i x * l (A (b i)) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum,map_smul,smul_eq_mul]
    rfl
  rw [show (fun w => l (f w (y w))) = _ from funext fun w => ex (f w) (y w),
    map_add, ex (f z), ex g, add_comm, ← Finset.sum_add_distrib]
  exact ScalarBar.sum _ (fun i w => b.coord i (y w) * l (f w (b i)))
    (fun i => b.coord i (y z) * l (g (b i)) + b.coord i u * l (f z (b i)))
    (fun i => (k (b.coord i)).mul (h (b i) l))

/-- Dolbeault differentiation of the actual evolution with constant
initial vector. The endomorphism Dolbeault derivative may be tested
on each fixed vector. -/
theorem solution_dbar {f : ℂ → Module.End ℂ L} {g : Module.End ℂ L} {z : ℂ}
    (hf : Smooth f z) (hg : ∀ v, DbarAt (fun w => f w v) z (g v)) (x : L) :
    ∃ u : ℝ → L, u 0 = 0 ∧ ∀ t,
      DbarAt (fun w => solve (f w) x t) z (u t) ∧
      Velocity u (f z (u t) + g (solve (f z) x t)) t := by
  let T : ℝ × ℂ → L := fun p => solve (f p.2) x p.1
  have hs (t : ℝ) : Smooth T (t,z) := by
    have h : Smooth (fun p : ℝ × ℂ => f p.2) (t,z) :=
      by
        intro l
        have snd : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => p.2) (t,z) := contDiffAt_snd
        have h' := (hf l).comp (t,z) snd
        exact h'
    exact smooth_solve h (u := fun _ => x) (fun _ => contDiffAt_const) contDiffAt_fst
  have h (t : ℝ) : Smooth (fun w => T (t,w)) z := by
    intro l
    have ins : ContDiffAt ℝ ∞ (fun w : ℂ => (t,w)) z := contDiffAt_const.prodMk contDiffAt_id
    have h' := (hs t l).comp z ins
    exact h'
  choose u hu using fun t => (h t).dbar
  refine ⟨u,?_,?_⟩
  · let b := Module.finBasis ℂ L
    apply b.repr.injective
    ext i
    change b.coord i (u 0) = b.coord i 0
    have h0 := hu 0 (b.coord i)
    simp only [T,initial] at h0
    rw [map_zero, scalar_value h0 (hasFDerivAt_const _ _)]
    simp
  · intro t
    refine ⟨hu t,?_⟩
    intro l
    exact scalar_bar_time (fun p => l (T p)) t z (fun r => hs r l)
      (fun w => l (f w (T (t,w)))) (fun w => velocity (f w) x t l)
      (fun r => l (u r)) (fun r => hu r l) _ (dbar_apply hg (hu t) l)

theorem solution_dbar_at {f : ℂ → Module.End ℂ L} {g : Module.End ℂ L} {z : ℂ}
    (hf : Smooth f z) (hg : ∀ l : Module.End ℂ L →ₗ[ℂ] ℂ,
      ScalarBar (fun w => l (f w)) z (l g)) (x : L) :
    ∃ u : ℝ → L, u 0 = 0 ∧ ∀ t,
      DbarAt (fun w => solve (f w) x t) z (u t) ∧
      Velocity u (f z (u t) + g (solve (f z) x t)) t :=
  solution_dbar hf (fun v l => hg (l.comp (LinearMap.applyₗ v))) x

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Dirichlet.Evolution
end
