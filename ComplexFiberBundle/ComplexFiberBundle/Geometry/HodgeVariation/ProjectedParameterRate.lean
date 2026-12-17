import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalFlowDescent

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E M W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Differentiate the intertwining relation with a fixed surjection.
Lifting the input vector suffices to descend the parameter equation. -/
theorem projected_parameter_rate {J : W → E →L[ℝ] E} {j : W → M →L[ℝ] M}
    {t : W} {L : E →L[ℝ] M} (hs : Function.Surjective L)
    (hJ : DifferentiableAt ℝ J t) (hj : DifferentiableAt ℝ j t)
    (he : ∀ᶠ u in 𝓝 t, ∀ v, L (J u v) = j u (L v))
    (hCR : ∀ b v, fderiv ℝ J t (Complex.I • b) v = J t (fderiv ℝ J t b v))
    (b : W) (w : M) :
    fderiv ℝ j t (Complex.I • b) w = j t (fderiv ℝ j t b w) := by
  obtain ⟨v,rfl⟩ := hs w
  have h₁ := L.hasFDerivAt.comp t
    (hJ.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v t))
  have h₂ := hj.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (L v) t)
  have h := h₁.unique (h₂.congr_of_eventuallyEq (he.mono fun _ hu => hu v))
  have hd (a : W) : L (fderiv ℝ J t a v) = fderiv ℝ j t a (L v) := by
    simpa using DFunLike.congr_fun h a
  rw [← hd,← hd,hCR,he.self_of_nhds]

/-- Locally a smooth section recovers the full family as
Dρ(σ(y)) J(t,σ(y)) Dσ(y), including all mixed parameter derivatives. -/
theorem projected_contDiffAt {J : W × E → E →L[ℝ] E} {j : W × M → M →L[ℝ] M}
    {p : W × M} {ρ : E → M} {σ : M → E}
    (hJ : ContDiffAt ℝ ∞ J (p.1,σ p.2))
    (hs : ∀ᶠ y in 𝓝 p.2, ContDiffAt ℝ ∞ σ y ∧ ContDiffAt ℝ ∞ ρ (σ y) ∧ ρ (σ y) = y)
    (he : ∀ᶠ q in 𝓝 p, ∀ v, fderiv ℝ ρ (σ q.2) (J (q.1,σ q.2) v) =
      j q (fderiv ℝ ρ (σ q.2) v)) :
    ContDiffAt ℝ ∞ j p := by
  have hσ := hs.self_of_nhds.1
  have hπ := hs.self_of_nhds.2.1
  have hF : ContDiffAt ℝ ∞ (fun q : W × M => σ q.2) p :=
    hσ.comp p (f := Prod.snd) contDiffAt_snd
  have hh : ContDiffAt ℝ ∞ (fun q : W × M => (q.1,σ q.2)) p :=
    contDiffAt_fst.prodMk hF
  have hL : ContDiffAt ℝ ∞ (fun q : W × M => fderiv ℝ ρ (σ q.2)) p :=
    (hπ.fderiv_right (m := ∞) (by simp)).comp p hF
  have hR : ContDiffAt ℝ ∞ (fun q : W × M => fderiv ℝ σ q.2) p :=
    (hσ.fderiv_right (m := ∞) (by simp)).comp p (f := Prod.snd) contDiffAt_snd
  apply (hL.clm_comp ((hJ.comp p hh).clm_comp hR)).congr_of_eventuallyEq
  filter_upwards [he,continuousAt_snd.tendsto.eventually hs.eventually_nhds] with q hq hs'
  have hi : ρ ∘ σ =ᶠ[𝓝 q.2] id := hs'.mono fun _ h => h.2.2
  have h := hs'.self_of_nhds
  have hd := ((h.2.1.differentiableAt (by simp)).hasFDerivAt.comp q.2
    (h.1.differentiableAt (by simp)).hasFDerivAt).unique
      ((hasFDerivAt_id (𝕜 := ℝ) q.2).congr_of_eventuallyEq hi)
  ext w
  change j q w = fderiv ℝ ρ (σ q.2) (J (q.1,σ q.2) (fderiv ℝ σ q.2 w))
  rw [hq]
  exact congrArg (j q) (DFunLike.congr_fun hd w).symm

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
