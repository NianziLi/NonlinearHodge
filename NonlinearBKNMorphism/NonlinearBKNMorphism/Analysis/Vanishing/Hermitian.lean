import NonlinearBKNMorphism.Analysis.Vanishing.Maximum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The Levi form, its holomorphic pullback and the Hermitian maximum principle

In a complex chart the value of i∂∂̄φ on (v,iv) is one half the
sum of the real second derivatives in directions v and iv. The
second derivatives of a holomorphic change of variables cancel.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing
open Filter Topology Complex
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F]

local instance realSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

def levi (φ : E → ℝ) (x v : E) : ℝ :=
  (second φ x v + second φ x (I • v)) / 2

private theorem line_deriv (x v : E) (t : ℝ) :
    HasDerivAt (fun r : ℝ => x + r • v) v t := by
  simpa using! ((hasDerivAt_id' t).smul_const v).const_add x

private theorem second_eq {φ : E → ℝ} {x : E} (hφ : ContDiffAt ℝ 2 φ x) (v : E) :
    second φ x v = fderiv ℝ (fderiv ℝ φ) x v v := by
  have ht : Tendsto (fun r : ℝ => x + r • v) (𝓝 0) (𝓝 x) := by
    simpa [ContinuousAt] using (line_deriv x v 0).continuousAt
  have h : deriv (fun r : ℝ => φ (x + r • v)) =ᶠ[𝓝 0]
      fun t => fderiv ℝ φ (x + t • v) v := by
    filter_upwards [ht.eventually (hφ.eventually (by simp))] with t h
    exact ((h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      (line_deriv x v t)).deriv
  unfold second
  rw [h.deriv_eq]
  have h₁ := ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_deriv x v 0) (by simp)
  simpa [Function.comp_def] using! (h₁.clm_apply (hasDerivAt_const (0 : ℝ) v)).deriv

theorem second_comp_real {u : E → F} {φ : F → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hφ : ContDiffAt ℝ 2 φ (u x)) (v : E) :
    second (φ ∘ u) x v =
      second φ (u x) (fderiv ℝ u x v) +
        fderiv ℝ φ (u x) (fderiv ℝ (fderiv ℝ u) x v v) := by
  have ht : Tendsto (fun r : ℝ => x + r • v) (𝓝 0) (𝓝 x) := by
    simpa [ContinuousAt] using (line_deriv x v 0).continuousAt
  have h : deriv (fun r : ℝ => (φ ∘ u) (x + r • v)) =ᶠ[𝓝 0]
      fun t => fderiv ℝ φ (u (x + t • v)) (fderiv ℝ u (x + t • v) v) := by
    filter_upwards [ht.eventually (hu.eventually (by simp)),
      (hu.continuousAt.tendsto.comp ht).eventually (hφ.eventually (by simp))] with t h₁ h₂
    have h₃ := ((h₁.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt
      t (line_deriv x v t)
    exact ((h₂.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t h₃).deriv
  rw [second_eq hφ]
  unfold second
  rw [h.deriv_eq]
  have hu' := ((hu.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt_of_eq
    0 (line_deriv x v 0) (by simp)
  have h₁ := ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hu' (by simp)
  have h₂ := (((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const v x))
  have h₃ := h₂.comp_hasDerivAt_of_eq 0 (line_deriv x v 0) (by simp)
  simpa [Function.comp_def, add_comm] using! (h₁.clm_apply h₃).deriv


/-- The real chain rule version requires the Cauchy–Riemann relation
near the evaluation point, not a supplied complex second derivative. -/
theorem levi_comp_real {u : E → F} {φ : F → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hφ : ContDiffAt ℝ 2 φ (u x))
    (hCR : ∀ᶠ y in 𝓝 x, ∀ v : E, fderiv ℝ u y (I • v) = I • fderiv ℝ u y v)
    (v : E) :
    levi (φ ∘ u) x v = levi φ (u x) (fderiv ℝ u x v) := by
  have h₁ := ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h₂ (w : E) :
      fderiv ℝ (fderiv ℝ u) x w (I • v) = I • fderiv ℝ (fderiv ℝ u) x w v := by
    have ha := h₁.clm_apply (hasFDerivAt_const (I • v) x)
    have hb := (h₁.clm_apply (hasFDerivAt_const v x)).const_smul I
    have he : (fun y => fderiv ℝ u y (I • v)) =ᶠ[𝓝 x] fun y => I • fderiv ℝ u y v :=
      hCR.mono fun _ h => h v
    have h' := ha.unique (hb.congr_of_eventuallyEq he)
    simpa using DFunLike.congr_fun h' w
  have h₃ := hu.isSymmSndFDerivAt (by simp) (I • v) v
  unfold levi
  rw [second_comp_real hu hφ, second_comp_real hu hφ, hCR.self_of_nhds,
    h₂, h₃, h₂, smul_smul, I_mul_I, neg_one_smul, map_neg]
  ring

theorem second_comp {u : E → F} {φ : F → ℝ} {x : E}
    (hu : ContDiffAt ℂ 2 u x) (hφ : ContDiffAt ℝ 2 φ (u x)) (v : E) :
    second (φ ∘ u) x v =
      second φ (u x) (fderiv ℂ u x v) +
        fderiv ℝ φ (u x) (fderiv ℂ (fderiv ℂ u) x v v) := by
  have ht : Tendsto (fun r : ℝ => x + r • v) (𝓝 0) (𝓝 x) := by
    simpa [ContinuousAt] using (line_deriv x v 0).continuousAt
  have h : deriv (fun r : ℝ => (φ ∘ u) (x + r • v)) =ᶠ[𝓝 0]
      fun t => fderiv ℝ φ (u (x + t • v)) (fderiv ℂ u (x + t • v) v) := by
    filter_upwards [ht.eventually (hu.eventually (by simp)),
      (hu.continuousAt.tendsto.comp ht).eventually (hφ.eventually (by simp))] with t h₁ h₂
    have h₃ := ((h₁.differentiableAt (by norm_num)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
      t (line_deriv x v t)
    exact ((h₂.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t h₃).deriv
  rw [second_eq hφ]
  unfold second
  rw [h.deriv_eq]
  have hu' := ((hu.differentiableAt (by norm_num)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq
    0 (line_deriv x v 0) (by simp)
  have h₁ := ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hu' (by simp)
  have h₂ := (((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.clm_apply
    (hasFDerivAt_const v x)).restrictScalars ℝ
  have h₃ := h₂.comp_hasDerivAt_of_eq 0 (line_deriv x v 0) (by simp)
  simpa [Function.comp_def, add_comm] using! (h₁.clm_apply h₃).deriv

/-- Holomorphic naturality of i∂∂̄, in diagonal form. -/
theorem levi_comp {u : E → F} {φ : F → ℝ} {x : E}
    (hu : ContDiffAt ℂ 2 u x) (hφ : ContDiffAt ℝ 2 φ (u x)) (v : E) :
    levi (φ ∘ u) x v = levi φ (u x) (fderiv ℂ u x v) := by
  unfold levi
  rw [second_comp hu hφ, second_comp hu hφ]
  simp only [map_smul, smul_apply, smul_smul, I_mul_I, neg_one_smul, map_neg]
  ring


theorem second_congr {φ ψ : E → ℝ} {x : E} (h : φ =ᶠ[𝓝 x] ψ) (v : E) :
    second φ x v = second ψ x v := by
  have ht : Tendsto (fun r : ℝ => x + r • v) (𝓝 0) (𝓝 x) := by
    simpa [ContinuousAt] using (line_deriv x v 0).continuousAt
  exact (h.comp_tendsto ht).deriv.deriv_eq

theorem levi_congr {φ ψ : E → ℝ} {x : E} (h : φ =ᶠ[𝓝 x] ψ) (v : E) :
    levi φ x v = levi ψ x v := by
  simp only [levi, second_congr h]

theorem levi_of_constant {φ : E → ℝ} {x : E} {c : ℝ}
    (h : φ =ᶠ[𝓝 x] fun _ => c) (v : E) : levi φ x v = 0 := by
  rw [levi_congr h]
  simp [levi, second]

variable {n : ℕ}

/-- The scalar Hermitian Laplacian in a local unitary frame. -/
def laplacian (φ : E → ℝ) (x : E) (e : Module.Basis (Fin n) ℂ E) : ℝ :=
  ∑ i, levi φ x (e i)

private theorem detects (e : Module.Basis (Fin n) ℂ E) (w : E) (hne : w ≠ 0) :
    ∃ i : Fin n ⊕ Fin n, ⟪w, Sum.elim (fun i => e i) (fun i => I • e i) i⟫ ≠ 0 := by
  by_contra! ha
  have h (i : Fin n) : inner ℂ w (e i) = 0 := by
    have h₁ : (inner ℂ w (e i)).re = 0 := ha (.inl i)
    have h₂ : (inner ℂ w (I • e i)).re = 0 := ha (.inr i)
    apply Complex.ext
    · exact h₁
    · simpa [inner_smul_right] using h₂
  have hw : inner ℂ w w = 0 := by
    calc
      _ = inner ℂ w (∑ i, e.repr w i • e i) := by rw [e.sum_repr]
      _ = 0 := by simp only [inner_sum, inner_smul_right, h, mul_zero, Finset.sum_const_zero]
  exact hne (inner_self_eq_zero.mp hw)

theorem hermitian_maximum [ProperSpace E] {φ : E → ℝ}
    {e : E → Module.Basis (Fin n) ℂ E} {U : Set E}
    (ho : IsOpen U) (hc : ∀ y ∈ U, ContDiffAt ℝ 2 φ y)
    (he : ∀ y ∈ U, ∀ i, ContinuousAt (fun z => e z i) y)
    (hΔ : ∀ y ∈ U, 0 ≤ laplacian φ y (e y))
    {p : E} (hp : p ∈ U) (hM : ∀ y ∈ U, φ y ≤ φ p) :
    ∀ᶠ y in 𝓝 p, φ y = φ p := by
  let v : E → Fin n ⊕ Fin n → E :=
    fun y => Sum.elim (fun i => e y i) (fun i => I • e y i)
  refine strong_maximum (v := v) ho hc ?_ (fun y _ => detects (e y)) ?_ hp hM
  · intro y hy i
    cases i with
    | inl i => exact he y hy i
    | inr i => exact continuousAt_const.smul (he y hy i)
  · intro y hy
    have h := hΔ y hy
    simp only [laplacian, levi, ← Finset.sum_div, Finset.sum_add_distrib] at h
    rw [Fintype.sum_sum_type]
    simp only [v, Sum.elim_inl, Sum.elim_inr]
    linarith


/-- Strong maximum principle on a compact connected space covered by
complex charts. The frame is chosen locally, with no assumption on a
global coframe or on closedness of the Hermitian form. -/
theorem compact_hermitian_maximum [ProperSpace E]
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [ConnectedSpace S]
    {f : S → ℝ} (hf : Continuous f)
    (charts : ∀ p : S, ∃ (c : OpenPartialHomeomorph S E) (e : E → Module.Basis (Fin n) ℂ E),
      p ∈ c.source ∧
      ∀ y ∈ c.target, ContDiffAt ℝ 2 (f ∘ c.symm) y ∧
        (∀ i, ContinuousAt (fun z => e z i) y) ∧ 0 ≤ laplacian (f ∘ c.symm) y (e y)) :
    ∃ a, ∀ s, f s = a := by
  obtain ⟨p, _, hM⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  have hop : IsOpen {s | f s = f p} := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro s hs
    change f s = f p at hs
    obtain ⟨c,e,hcs,h⟩ := charts s
    have hm : ∀ y ∈ c.target, (f ∘ c.symm) y ≤ (f ∘ c.symm) (c s) := by
      intro y _
      simp only [Function.comp_apply, c.left_inv hcs, hs]
      exact hM (Set.mem_univ _)
    have ha := hermitian_maximum (φ := f ∘ c.symm) (e := e) c.open_target
      (fun y hy => (h y hy).1) (fun y hy => (h y hy).2.1)
      (fun y hy => (h y hy).2.2) (c.map_source hcs) hm
    filter_upwards [(c.continuousAt hcs).eventually ha, c.open_source.mem_nhds hcs] with t ht ht'
    simpa only [Function.comp_apply, c.left_inv ht', c.left_inv hcs, hs] using ht
  have hcl : IsClopen {s | f s = f p} := ⟨isClosed_eq hf continuous_const, hop⟩
  have hu := hcl.eq_univ ⟨p, rfl⟩
  exact ⟨f p, fun s => (show s ∈ {t | f t = f p} from hu.symm ▸ Set.mem_univ s)⟩

end NonlinearBKNMorphism.Vanishing
