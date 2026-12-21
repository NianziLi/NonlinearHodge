module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# The quadratic Omori–Yau estimate

We compute the two real directional derivatives along each complex coordinate
line in a unitary basis at the centre of a chart. For ω = (i/2) ∑ dzⱼ ∧ dżⱼ,
the real Laplacian is twice iΛ∂∂̄ and the squared real gradient norm is four
times the squared ∂-norm. The proof only needs a real C² atlas. On a complex
manifold, take its holomorphic charts and represent the Hermitian metric by
a choice of unitary basis at each centre. No smooth choices of frames are
needed. The resulting estimate also works for arbitrary real C² atlases with
the indicated chart operators.
-/

public noncomputable section

open Filter Set
open scoped Topology Manifold

namespace NonlinearBKNMorphism.Schwarz

variable {M E ι : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [ChartedSpace E M] [Fintype ι]

/-- Real line through the centre of a chart in direction v. -/
def chartLine (p : M) (v : E) (t : ℝ) : M :=
  (chartAt E p).symm (chartAt E p p + t • v)

@[simp] theorem chartLine_zero (p : M) (v : E) : chartLine p v 0 = p := by
  simp [chartLine, (chartAt E p).left_inv (mem_chart_source E p)]

variable [IsManifold 𝓘(ℝ, E) 2 M]

theorem chartLine_smooth (p : M) (v : E) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2 (chartLine p v) 0 := by
  have ha : ContDiffAt ℝ 2 (fun t : ℝ => chartAt E p p + t • v) 0 := by fun_prop
  refine ContMDiffAt.comp 0 ?_ ha.contMDiffAt
  exact contMDiffOn_chart_symm.contMDiffAt <| (chartAt E p).open_target.mem_nhds <|
    by simp

theorem chartLine_contDiff {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 f)
    (p : M) (v : E) :
    ContDiffAt ℝ 2 (f ∘ chartLine p v) 0 :=
  ((hf _).comp 0 (chartLine_smooth p v)).contDiffAt

/-- The real and imaginary axes of all the unitary coordinate lines. -/
def axis (B : M → Module.Basis ι ℂ E) (p : M) (i : ι × Bool) : ℝ → M :=
  chartLine p (if i.2 then Complex.I • B p i.1 else B p i.1)

/-- The operator iΛ∂∂̄ in the chart at p. -/
def laplacian (B : M → Module.Basis ι ℂ E) (f : M → ℝ) (p : M) : ℝ :=
  (∑ i, deriv (deriv (f ∘ axis B p i)) 0) / 2

/-- The norm of the (1,0) differential of a real-valued function. -/
def partialNorm (B : M → Module.Basis ι ℂ E) (f : M → ℝ) (p : M) : ℝ :=
  Real.sqrt ((∑ i, deriv (f ∘ axis B p i) 0 ^ 2) / 4)

/-- Definition 3.17. The j-th point is indexed by j − 1 in ℕ. -/
def OmoriYau (B : M → Module.Basis ι ℂ E) : Prop :=
  ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 f → BddBelow (range f) →
    ∃ p : ℕ → M, Tendsto (f ∘ p) atTop (𝓝 (sInf (range f))) ∧
      (∀ j : ℕ, partialNorm B f (p j) < ((j : ℝ) + 1)⁻¹) ∧
      (∀ j : ℕ, -((j : ℝ) + 1)⁻¹ < laplacian B f (p j))

private theorem deriv_deriv_nonneg {f : ℝ → ℝ} {x : ℝ} (h : IsLocalMin f x)
    (hc : ContinuousAt f x) : 0 ≤ deriv (deriv f) x := by
  by_contra! hn
  have hmax := isLocalMax_of_deriv_deriv_neg hn h.deriv_eq_zero hc
  have heq : f =ᶠ[𝓝 x] (fun _ => f x) := by
    filter_upwards [h, hmax] with y hmin hmax' using le_antisymm hmax' hmin
  have hz := heq.deriv.deriv_eq
  simp at hz
  exact hn.ne hz

/-- The compact case of the principle uses attained minima and ordinary
one-variable second derivatives. -/
theorem omoriYau_of_compact [Nonempty M] (B : M → Module.Basis ι ℂ E)
    (hM : CompactSpace M) : OmoriYau B := by
  intro f hf hbd
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuous.continuousOn
  have hfx : f x = sInf (range f) := by
    exact le_antisymm (le_csInf (range_nonempty f) (by rintro _ ⟨y, rfl⟩; exact hx (mem_univ y)))
      (csInf_le hbd (mem_range_self x))
  have hmin (i : ι × Bool) : IsLocalMin (f ∘ axis B x i) 0 := by
    apply Eventually.of_forall
    intro t
    simpa [Function.comp_def, axis] using hx (mem_univ (axis B x i t))
  have hzero : partialNorm B f x = 0 := by
    simp [partialNorm, fun i => (hmin i).deriv_eq_zero]
  have hnonneg : 0 ≤ laplacian B f x := by
    apply div_nonneg _ (by norm_num)
    exact Finset.sum_nonneg fun i _ =>
      deriv_deriv_nonneg (hmin i) (chartLine_contDiff hf x _).continuousAt
  refine ⟨fun _ => x, hfx ▸ tendsto_const_nhds, fun j => ?_, fun j => ?_⟩
  · rw [hzero]; positivity
  · exact lt_of_lt_of_le (neg_lt_zero.mpr (by positivity)) hnonneg

private theorem inverse_sqrt_deriv {u v : ℝ → ℝ}
    (hu : ContDiffAt ℝ 2 u 0) (hv : ContDiffAt ℝ 2 v 0)
    (h : ∀ t, v t ^ 2 * (u t + 1) = 1) :
    v 0 ^ 4 * deriv (deriv u) 0 + 2 * v 0 * deriv (deriv v) 0 = 6 * deriv v 0 ^ 2 := by
  have hd : (fun t => (deriv v t * v t + v t * deriv v t) * (u t + 1) +
      v t * v t * deriv u t) =ᶠ[𝓝 0] (fun _ => (0 : ℝ)) := by
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with t hut hvt
    have dvt := (hvt.differentiableAt (by norm_num)).hasDerivAt
    have dut := (hut.differentiableAt (by norm_num)).hasDerivAt
    have d := ((dvt.mul dvt).mul (dut.add_const 1)).deriv
    have hc : (v * v * (fun x => u x + 1)) = (fun _ => (1 : ℝ)) :=
      funext fun x => by simpa [sq, Pi.mul_apply] using h x
    rw [hc, deriv_const] at d
    exact d.symm
  have hv' := (hv.differentiableAt (by norm_num)).hasDerivAt
  have hu' := (hu.differentiableAt (by norm_num)).hasDerivAt
  have hv'' := ((hv.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hu'' := ((hu.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hdd := ((((hv''.mul hv').add (hv'.mul hv'')).mul (hu'.add_const 1)).add
    ((hv'.mul hv').mul hu'')).deriv
  erw [hd.deriv_eq, deriv_const] at hdd
  have he := hd.eq_of_nhds
  simp only [Pi.mul_apply, Pi.add_apply] at he hdd
  linear_combination -(v 0)^2 * hdd - 4 * v 0 * deriv v 0 * he -
    (2 * v 0 * deriv (deriv v) 0 - 6 * deriv v 0 ^ 2) * h 0

/-- The chain rule in a form that stays bounded even along divergent values of u. -/
theorem inverse_sqrt_laplacian (B : M → Module.Basis ι ℂ E) {u v : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 u)
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 v)
    (h : ∀ p, v p ^ 2 * (u p + 1) = 1) (p : M) :
    v p ^ 4 * laplacian B u p + 2 * v p * laplacian B v p = 12 * partialNorm B v p ^ 2 := by
  unfold laplacian partialNorm
  rw [Real.sq_sqrt (by positivity)]
  simp only [← mul_div_assoc]
  rw [← add_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hi (i : ι × Bool) :
      v p ^ 4 * deriv (deriv (u ∘ axis B p i)) 0 +
      2 * v p * deriv (deriv (v ∘ axis B p i)) 0 = 6 * deriv (v ∘ axis B p i) 0 ^ 2 := by
    simpa [axis, Function.comp_def] using
      inverse_sqrt_deriv (u := u ∘ axis B p i) (v := v ∘ axis B p i)
        (chartLine_contDiff hu p _) (chartLine_contDiff hv p _) (fun t => h _)
  simp_rw [hi]
  rw [← Finset.mul_sum]
  ring

private theorem estimate_at {a b s e δ g L : ℝ}
    (hse : s ^ 2 * (e + 1) = 1) (hs : 0 ≤ s)
    (hd : 0 ≤ g) (hg : g < δ) (hL : -δ < L)
    (hq : s ^ 4 * (-a * e + b * e ^ 2) + 2 * s * L ≤ 12 * g ^ 2) :
    (1 - s ^ 2) * (b * (1 - s ^ 2) - a * s ^ 2) ≤ 12 * δ ^ 2 + 2 * s * δ := by
  have h : 1 - s ^ 2 = s ^ 2 * e := by linarith
  rw [h]
  have eg := pow_le_pow_left₀ hd hg.le 2
  have el := mul_le_mul_of_nonneg_left hL.le hs
  linarith

/-- Lemma 3.18. The change of variable ψ = 1 / √(e+1) permits a single
limit argument in both the bounded and unbounded cases. -/
theorem quadraticOmoriYau (B : M → Module.Basis ι ℂ E) {a b : ℝ} {e : M → ℝ}
    (hb : 0 < b) (hc : CompactSpace M ∨ OmoriYau B)
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 e) (hn : ∀ x, 0 ≤ e x)
    (hΔ : ∀ x, -a * e x + b * e x ^ 2 ≤ laplacian B e x) (x : M) :
    e x ≤ b⁻¹ * max a 0 := by
  let _ : Nonempty M := ⟨x⟩
  have hoy := hc.elim (omoriYau_of_compact B) id
  let ψ : M → ℝ := fun p => (Real.sqrt (e p + 1))⁻¹
  have hp (p : M) : 0 < e p + 1 := by linarith [hn p]
  have hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 ψ := by
    intro p
    have h : ContDiffAt ℝ 2 (fun t : ℝ => (Real.sqrt (t + 1))⁻¹) (e p) :=
      ((contDiffAt_id.add contDiffAt_const).sqrt (hp p).ne').inv (Real.sqrt_ne_zero'.mpr (hp p))
    exact h.contMDiffAt.comp p (he p)
  have hψp (p : M) : 0 < ψ p := inv_pos.mpr (Real.sqrt_pos.mpr (hp p))
  have hψe (p : M) : ψ p ^ 2 * (e p + 1) = 1 := by
    unfold ψ
    rw [inv_pow, Real.sq_sqrt (hp p).le, inv_mul_cancel₀ (hp p).ne']
  have hlow : 0 ∈ lowerBounds (range ψ) := by
    rintro _ ⟨p, rfl⟩
    exact (hψp p).le
  obtain ⟨p, hlim, hgrad, hlap⟩ := hoy ψ hψ ⟨0, hlow⟩
  let c := sInf (range ψ)
  have hc0 : 0 ≤ c := le_csInf (range_nonempty ψ) hlow
  have hcx : c ≤ ψ x := csInf_le ⟨0, hlow⟩ (mem_range_self x)
  let δ : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [one_div, δ] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have heach (j : ℕ) :
      (1 - (ψ (p j)) ^ 2) * (b * (1 - (ψ (p j)) ^ 2) - a * (ψ (p j)) ^ 2) ≤
      12 * δ j ^ 2 + 2 * ψ (p j) * δ j := by
    refine estimate_at (g := partialNorm B ψ (p j)) (hψe (p j)) (hψp _).le (Real.sqrt_nonneg _) (hgrad j) (hlap j) ?_
    rw [← inverse_sqrt_laplacian B he hψ hψe]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (hΔ _) (by positivity)) _
  have ht := tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ))
  have hi : (1 - c ^ 2) * (b * (1 - c ^ 2) - a * c ^ 2) ≤ 0 := by
    have hu := ht.sub (hlim.pow 2)
    have h := le_of_tendsto_of_tendsto'
      (hu.mul ((hu.const_mul b).sub ((hlim.pow 2).const_mul a)))
      (((hδ.pow 2).const_mul 12).add ((hlim.const_mul 2).mul hδ)) heach
    simpa [c] using h
  rw [← div_eq_inv_mul, le_div_iff₀ hb]
  by_contra! h
  have hex : 0 < e x := pos_of_mul_pos_left (lt_of_le_of_lt (le_max_right a 0) h) hb.le
  have hsmall := pow_le_pow_left₀ hc0 hcx 2
  have hstrict : 0 < 1 - c ^ 2 := by
    have hp2 := mul_pos (pow_pos (hψp x) 2) hex
    linarith [hψe x]
  have hle := nonpos_of_mul_nonpos_right hi hstrict
  have hab := mul_le_mul_of_nonneg_right (le_max_left a 0) (sq_nonneg c)
  have hh := mul_le_mul_of_nonneg_left hsmall (le_max_right a 0)
  have hh' := mul_le_mul_of_nonneg_left hsmall hb.le
  have hh'' := mul_lt_mul_of_pos_right h (pow_pos (hψp x) 2)
  linarith [congrArg (fun t => b * t) (hψe x)]

end NonlinearBKNMorphism.Schwarz
