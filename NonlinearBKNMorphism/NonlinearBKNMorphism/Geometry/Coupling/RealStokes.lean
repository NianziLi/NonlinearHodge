import NonlinearBKNMorphism.Analysis.Bochner.MetricCharts
import NonlinearBKNMorphism.Analysis.Bochner.KahlerBalance
import NonlinearBKNMorphism.Analysis.Integration.SymplecticDensity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Hamiltonian integration by parts on a compact real fiber

In a real chart the weighted Hamiltonian field is the contraction of the
density-weighted inverse of the two-form with the differential of the
Hamiltonian. Closedness annihilates the derivatives of the weighted inverse,
and skew-symmetry annihilates the Hessian. This also gives the required
regularity directly from the Hamiltonian equation.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Bochner MeasureTheory Filter TopologicalSpace
open scoped Manifold ContDiff Topology Matrix

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace RealStokes

variable {d : ℕ} (b : Module.Basis (Fin d) ℝ V)
  {W : V → TwoForm V} {x : V} {h : V → ℝ}

private theorem skew_inv (M : Matrix (Fin d) (Fin d) ℝ)
    (hs : M.transpose = -M) (hn : M.det ≠ 0) (i j : Fin d) :
    M⁻¹ i j = -M⁻¹ j i := by
  have he : -(M⁻¹).transpose * M = 1 := by
    have e := congrArg Matrix.transpose (Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hn))
    rw [Matrix.transpose_mul, hs, Matrix.transpose_one, Matrix.mul_neg] at e
    rw [Matrix.neg_mul]
    exact e
  exact congrArg (fun A => A i j) (Matrix.inv_eq_left_inv he)

private def column (b : Module.Basis (Fin d) ℝ V) (W : V → TwoForm V)
    (c : ℝ) (h : V → ℝ) (j : Fin d) (y : V) : ℝ :=
  ∑ l, KahlerMatrix.weighted (verticalMatrix b ∘ W) c j l y * fderiv ℝ h y (b l)

private theorem column_reg (c : ℝ)
    (hw : ContDiffAt ℝ 1 W x) (hc : extDeriv W x = 0)
    (hn : (verticalMatrix b (W x)).det ≠ 0) (hh : ContDiffAt ℝ 2 h x) :
    (∀ j, ContDiffAt ℝ 1 (column b W c h j) x) ∧
      (∑ j, fderiv ℝ (column b W c h j) x (b j)) = 0 := by
  let A := verticalMatrix b ∘ W
  let D := KahlerMatrix.weighted A c
  have ha (i j : Fin d) : ContDiffAt ℝ 1 (fun y => A y i j) x :=
    (ContinuousAlternatingMap.apply ℝ V ℝ ![b i,b j]).contDiff.contDiffAt.comp x hw
  have hs : (A x).transpose = -A x := by
    ext i j
    exact swap_two (W x) (b j) (b i)
  have hi := skew_inv (A x) hs hn
  have closed (i j k : Fin d) :
      fderiv ℝ (fun y => A y j k) x (b i) - fderiv ℝ (fun y => A y i k) x (b j) =
        fderiv ℝ (fun y => A y j i) x (b k) := by
    have e := extDeriv_constant_triple x (hw.differentiableAt one_ne_zero) (b j) (b i) (b k)
    rw [hc] at e
    change (0 : ℝ) = fderiv ℝ (fun y => A y i k) x (b j) -
      fderiv ℝ (fun y => A y j k) x (b i) + fderiv ℝ (fun y => A y j i) x (b k) at e
    linarith only [e]
  have hD (j l : Fin d) : ContDiffAt ℝ 1 (D j l) x :=
    KahlerMatrix.smooth_weighted ha hn c j l
  have hd : ContDiffAt ℝ 1 (fderiv ℝ h) x := hh.fderiv_right le_rfl
  refine ⟨fun j => ContDiffAt.sum fun l _ =>
    (hD j l).mul (hd.clm_apply contDiffAt_const), ?_⟩
  have product (j : Fin d) :
      fderiv ℝ (column b W c h j) x (b j) =
        ∑ l, (fderiv ℝ (D j l) x (b j) * fderiv ℝ h x (b l) +
          D j l x * fderiv ℝ (fderiv ℝ h) x (b j) (b l)) := by
    have hp (l : Fin d) := ((hD j l).differentiableAt one_ne_zero).hasFDerivAt.mul
      ((hd.differentiableAt one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const (b l) x))
    have eq := HasFDerivAt.fun_sum (u := Finset.univ) (fun l _ => hp l)
    refine (DFunLike.congr_fun eq.fderiv (b j)).trans ?_
    simp [mul_comm, add_comm]
  have div (l : Fin d) : ∑ j, fderiv ℝ (D j l) x (b j) = 0 :=
    KahlerMatrix.divergence_zero ha hn b c hi closed l
  simp_rw [product, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j l => fderiv ℝ (D j l) x (b j) * fderiv ℝ h x (b l))]
  simp only [← Finset.sum_mul, div, zero_mul, Finset.sum_const_zero, zero_add]
  let F (j l : Fin d) := D j l x * fderiv ℝ (fderiv ℝ h) x (b j) (b l)
  have anti (j l : Fin d) : F j l = - F l j := by
    have skew : D j l x = -D l j x := by
      simp only [D,KahlerMatrix.weighted, hi j l,mul_neg]
    unfold F
    rw [skew,neg_mul,hh.isSymmSndFDerivAt (by simp) (b j) (b l)]
  have es : (∑ j, ∑ l, F j l) = -(∑ j, ∑ l, F j l) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => anti l j
  change (∑ j, ∑ l, F j l) = 0
  linarith only [es]

private theorem column_value (c : ℝ) (v : V)
    (hn : (verticalMatrix b (W x)).det ≠ 0)
    (he : ∀ w, fderiv ℝ h x w = -W x ![v,w]) (j : Fin d) :
    column b W c h j x =
      (c * Real.sqrt |(verticalMatrix b (W x)).det|) * b.repr v j := by
  let A := verticalMatrix b (W x)
  have eq : (fun l => fderiv ℝ h x (b l)) = A *ᵥ (fun l => b.repr v l) := by
    funext l
    let K := (ContinuousAlternatingMap.apply ℝ V ℝ ![b l]).comp (W x).curryLeft
    have hk := congrArg K (b.sum_repr v)
    simp only [map_sum, map_smul, smul_eq_mul] at hk
    rw [he]
    change -K v = ∑ i, A l i * b.repr v i
    rw [← hk,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change -(b.repr v i * W x ![b i,b l]) = W x ![b l,b i] * b.repr v i
    rw [swap_two, mul_neg, neg_neg, mul_comm]
  have hsol : A⁻¹ *ᵥ (fun l => fderiv ℝ h x (b l)) = (fun l => b.repr v l) := by
    rw [eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),
      Matrix.one_mulVec]
  simp only [column,KahlerMatrix.weighted,KahlerMatrix.root,Function.comp_apply,
    ← mul_assoc]
  rw [show b.repr v j = _ from (congrFun hsol j).symm, Matrix.mulVec,
    dotProduct, Finset.mul_sum]
  simp only [← mul_assoc,A]

private theorem product_div (F : Fin d → V → ℝ) (a : V → ℝ) (v : V) (r : ℝ)
    (ha : DifferentiableAt ℝ a x) (hf : ∀ j, ContDiffAt ℝ 1 (F j) x)
    (hd : ∑ j, fderiv ℝ (F j) x (b j) = 0)
    (he : ∀ j, F j x = r * b.repr v j) :
    (∑ j, fderiv ℝ (fun y => a y * F j y) x (b j)) = r * fderiv ℝ a x v := by
  have hv := congrArg (fderiv ℝ a x) (b.sum_repr v)
  simp only [map_sum, map_smul, smul_eq_mul] at hv
  simp only [fderiv_fun_mul ha ((hf _).differentiableAt one_ne_zero), add_apply,
    smul_apply, smul_eq_mul, he, Finset.sum_add_distrib, ← Finset.mul_sum, hd, mul_zero,
    zero_add, mul_assoc, hv]

end RealStokes

variable [FiniteDimensional ℝ V] [TopologicalSpace Y] [ChartedSpace V Y]
    [IsManifold 𝓘(ℝ,V) ∞ Y]

/-- Compatibility of a metric volume with the top symplectic power, in
arbitrary smooth coordinates. The factorial uses the normalization of
the metric volume. -/
def RealSymplecticVolume (g : MetricTensor V Y) (Ω : Subfibrations.TwoForm V Y) (n : ℕ) : Prop :=
  let b := Module.finBasis ℝ V
  ∀ c : OpenPartialHomeomorph Y V, ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ c c.source →
    ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ c.symm c.target → ∀ y ∈ c.source,
    0 < (verticalMatrix (fun i => MetricTensor.chartInverse c y (b i)) (val Ω y)).det ∧
    g.chartDensity b n c y = n.factorial *
      Real.sqrt (verticalMatrix (fun i => MetricTensor.chartInverse c y (b i)) (val Ω y)).det

namespace RealStokes

variable {Ω : Subfibrations.TwoForm V Y} {g : MetricTensor V Y} {n : ℕ}
  {T : Y → V} {h : Y → ℝ} (c : OpenPartialHomeomorph Y V)
  (hf : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ c c.source)
  (hb : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ c.symm c.target)
  {y : Y}

omit [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ,V) ∞ Y] in
include hb in
private theorem pull_scalar (hh : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ h)
    (hy : y ∈ c.source) (v : V) :
    fderiv ℝ (h ∘ c.symm) (c y) v = D V ℝ h y (MetricTensor.chartInverse c y v) := by
  have hp := (hb.contMDiffAt (c.open_target.mem_nhds (c.map_source hy))).mdifferentiableAt
    (by simp)
  have he := mfderiv_comp (c y) ((hh _).mdifferentiableAt (by simp)) hp
  rw [mfderiv_eq_fderiv] at he
  have ht : fderiv ℝ (h ∘ c.symm) (c y) v =
      D V ℝ h (c.symm (c y)) (MetricTensor.chartInverse c y v) := DFunLike.congr_fun he v
  rwa [c.left_inv hy] at ht

include hf hb in
private theorem local_density (hd : RealSymplecticVolume g Ω n) (hy : y ∈ c.source) :
    let b := Module.finBasis ℝ V
    let A := verticalMatrix b (plot Ω c.symm (c y))
    0 < A.det ∧ g.chartDensity b n c y = n.factorial * Real.sqrt A.det := by
  let b := Module.finBasis ℝ V
  have eq : verticalMatrix b (plot Ω c.symm (c y)) =
      verticalMatrix (fun i => MetricTensor.chartInverse c y (b i)) (val Ω y) := by
    ext i j
    change val Ω (c.symm (c y)) (MetricTensor.chartInverse c y ∘ ![b i,b j]) =
      val Ω y ![MetricTensor.chartInverse c y (b i),MetricTensor.chartInverse c y (b j)]
    rw [c.left_inv hy]
    apply congrArg (val Ω y)
    ext k
    fin_cases k <;> rfl
  dsimp only
  rw [eq]
  exact hd c hf hb y hy

include hf hb in
private theorem local_value (hd : RealSymplecticVolume g Ω n)
    (hh : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ h)
    (hT : ∀ s v, D V ℝ h s v = -val Ω s ![T s,v]) (hy : y ∈ c.source) :
    let b := Module.finBasis ℝ V
    ∀ j, column b (plot Ω c.symm) n.factorial (h ∘ c.symm) j (c y) =
      g.chartDensity b n c y * b.repr (D V V c y (T y)) j := by
  let b := Module.finBasis ℝ V
  have hd' := local_density c hf hb hd hy
  have he (w : V) : fderiv ℝ (h ∘ c.symm) (c y) w =
      -plot Ω c.symm (c y) ![D V V c y (T y),w] := by
    rw [pull_scalar c hb hh hy, hT]
    change _ = -val Ω (c.symm (c y)) (MetricTensor.chartInverse c y ∘ ![D V V c y (T y),w])
    rw [c.left_inv hy]
    congr 1
    apply congrArg (val Ω y)
    ext k
    fin_cases k
    · exact (MetricTensor.chartInverse_forward c hf hb y hy (T y)).symm
    · rfl
  dsimp only
  intro j
  rw [column_value b _ _ hd'.1.ne' he, abs_of_pos hd'.1,hd'.2]

end RealStokes

open RealStokes

variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [CompactSpace Y] [T2Space Y]

/-- The Hamiltonian derivative of a smooth function integrates to zero on a
compact real fiber. No regularity of the assigned vectors is required. -/
theorem real_hamiltonian_stokes (g : MetricTensor V Y) (Ω : Subfibrations.TwoForm V Y) (n : ℕ)
    (hΩ : Subfibrations.SmoothTwo Ω) (hc : Subfibrations.ClosedTwo Ω)
    (hd : RealSymplecticVolume g Ω n) {a h : Y → ℝ} {T : Y → V}
    (ha : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ a) (hh : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ h)
    (hT : ∀ y v, D V ℝ h y v = -val Ω y ![T y,v]) :
    Integrable (fun y => D V ℝ a y (T y)) (g.volume (Module.finBasis ℝ V) n) ∧
      (∫ y, D V ℝ a y (T y) ∂g.volume (Module.finBasis ℝ V) n) = 0 := by
  let b := Module.finBasis ℝ V
  let C := VolumeCover.fromJacobians _ _ (g.inverseDensity b n)
  let L : (y : Y) → TangentSpace 𝓘(ℝ,V) y := fun y => a y • T y
  let c : Y → OpenPartialHomeomorph Y V := chartAt V
  let F (p : Y) := column b (plot Ω (c p).symm) n.factorial (h ∘ (c p).symm)
  have reg (p : Y) (z : V) (hz : z ∈ (c p).target) :
      (∀ j, ContDiffAt ℝ 1 (F p j) z) ∧ (∑ j, fderiv ℝ (F p j) z (b j)) = 0 := by
    have hw := smooth_closed_plot hΩ hc (c p).open_target (p := (c p).symm) contMDiffOn_chart_symm
    have hp := local_density (c p) contMDiffOn_chart contMDiffOn_chart_symm hd
      ((c p).map_target hz)
    have hn := hp.1.ne'
    rw [(c p).right_inv hz] at hn
    exact column_reg b _ ((hw.1.contDiffAt ((c p).open_target.mem_nhds hz)).of_le (by simp))
      (hw.2 z hz) hn ((contMDiffAt_iff_contDiffAt.mp
        ((hh.comp_contMDiffOn contMDiffOn_chart_symm).contMDiffAt
          ((c p).open_target.mem_nhds hz))).of_le (by simp))
  have smooth (p : Y) (z : V) (hz : z ∈ (c p).target) :
      ContDiffAt ℝ 1 (a ∘ (c p).symm) z :=
    (contMDiffAt_iff_contDiffAt.mp ((ha.comp_contMDiffOn contMDiffOn_chart_symm).contMDiffAt
      ((c p).open_target.mem_nhds hz))).of_le (by simp)
  have jac (p y : Y) (hy : y ∈ (c p).source) :
      (C.patch p).jac y = (g.density b n p y)⁻¹ := Set.indicator_of_mem hy _
  have value (p y : Y) (hy : y ∈ (c p).source) (j : Fin (Module.finrank ℝ V)) :
      F p j (c p y) = g.density b n p y * b.repr (D V V (c p) y (T y)) j := by
    have hv := local_value (c p) contMDiffOn_chart contMDiffOn_chart_symm hd hh hT hy j
    rw [g.chartDensity_chartAt b n p y hy] at hv
    exact hv
  have germ (p : Y) (j : Fin (Module.finrank ℝ V)) (z : V) (hz : z ∈ (c p).target) :
      C.weighted b L p j =ᶠ[𝓝 z] fun w => (a ∘ (c p).symm) w * F p j w := by
    filter_upwards [(c p).open_target.eventually_mem hz] with w hw
    have hy := (c p).map_target hw
    have hv := value p _ hy j
    rw [(c p).right_inv hw] at hv
    change b.repr (D V V (c p) ((c p).symm w) (a ((c p).symm w) • T ((c p).symm w))) j /
      (C.patch p).jac ((c p).symm w) = a ((c p).symm w) * F p j w
    rw [hv,jac p _ hy,div_inv_eq_mul,map_smul,map_smul,Finsupp.smul_apply,smul_eq_mul]
    ring
  refine C.stokes b L (fun y => D V ℝ a y (T y)) ?_ ?_
  · intro p j z hz
    exact ((smooth p z hz).mul ((reg p z hz).1 j)).congr_of_eventuallyEq (germ p j z hz)
  · intro p y hy
    have hz := (c p).map_source hy
    have hdv := product_div b (F p) (a ∘ (c p).symm) (D V V (c p) y (T y)) (g.density b n p y)
      ((smooth p _ hz).differentiableAt one_ne_zero) (reg p _ hz).1 (reg p _ hz).2 (value p y hy)
    have back : MetricTensor.chartInverse (c p) y (D V V (c p) y (T y)) = T y :=
      MetricTensor.chartInverse_forward (c p) contMDiffOn_chart contMDiffOn_chart_symm y hy _
    rw [pull_scalar (c p) contMDiffOn_chart_symm ha hy, back] at hdv
    change D V ℝ a y (T y) = (C.patch p).jac y *
      ∑ j, fderiv ℝ (C.weighted b L p j) (c p y) (b j)
    simp_rw [(germ p _ _ hz).fderiv_eq (𝕜 := ℝ)]
    rw [hdv,jac p y hy,inv_mul_cancel_left₀ (g.density_pos b n p y hy).ne']

end NonlinearBKNMorphism.Coupling.Global
