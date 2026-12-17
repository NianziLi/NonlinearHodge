import Mathlib

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation

/-- For a finite selection, the real derivative at the center is the
derivative of one of the branches. Differentiability is required only at
the center, and the choice of a branch can vary from point to point. -/
theorem finite_selection_fderiv {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Finite ι] {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x) (g : ι → E → F)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x)
    (he : ∀ᶠ y in 𝓝 x, ∃ i, f y = g i y) :
    ∃ i, fderiv ℝ f x = fderiv ℝ (g i) x := by
  let K (i : ι) : Submodule ℝ E :=
    LinearMap.ker (fderiv ℝ f x - fderiv ℝ (g i) x).toLinearMap
  by_contra! hn
  have hK (i : ι) : K i ≠ ⊤ := by
    intro hi
    apply hn i
    ext v
    have hv : v ∈ K i := hi.symm ▸ Submodule.mem_top
    exact sub_eq_zero.mp (show fderiv ℝ f x v - fderiv ℝ (g i) x v = 0 from hv)
  obtain ⟨v,hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top K hK
  let c (t : ℝ) := x + t • v
  have hc : HasDerivAt c v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have h₀ : c 0 = x := by simp [c]
  have ht : Tendsto c (𝓝[≠] 0) (𝓝 x) := by
    simpa only [h₀] using hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  have hh : ∃ᶠ t in 𝓝[≠] (0 : ℝ), ∃ i, f (c t) = g i (c t) :=
    (ht.eventually he).frequently
  obtain ⟨i,hi⟩ := frequently_exists.mp hh
  have hd : HasFDerivAt (fun z => f z - g i z)
      (fderiv ℝ f x - fderiv ℝ (g i) x) (c 0) := by
    rw [h₀]
    exact hf.hasFDerivAt.sub (hg i).hasFDerivAt
  have hzero : deriv ((fun z => f z - g i z) ∘ c) 0 = 0 :=
    deriv_zero_of_frequently_const (c := 0) (hi.mono fun _ h => sub_eq_zero.mpr h)
  exact hv i (((hd.comp_hasDerivAt 0 hc).deriv).symm.trans hzero)

/-- A real differentiable finite selection of maps that are complex
differentiable at the center is complex differentiable there. -/
theorem finite_selection_complex {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [Finite ι] {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x) (g : ι → E → F)
    (hg : ∀ i, DifferentiableAt ℂ (g i) x)
    (he : ∀ᶠ y in 𝓝 x, ∃ i, f y = g i y) : DifferentiableAt ℂ f x := by
  obtain ⟨i,hi⟩ := finite_selection_fderiv hf g (fun i => (hg i).restrictScalars ℝ) he
  rw [differentiableAt_iff_restrictScalars ℝ hf]
  exact ⟨fderiv ℂ (g i) x,((hg i).fderiv_restrictScalars ℝ).symm.trans hi.symm⟩

theorem finite_holomorphic_selection {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Finite ι] {f : E → ℂ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (g : ι → E → ℂ)
    (hg : ∀ i, ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ (g i) y)
    (he : ∀ᶠ y in 𝓝 x, ∃ i, f y = g i y) : DifferentiableAt ℂ f x :=
  finite_selection_complex (hf.differentiableAt (by simp)) g
    (fun i => (hg i).self_of_nhds) he

end ComplexFiberBundle.Geometry.HodgeVariation
end

