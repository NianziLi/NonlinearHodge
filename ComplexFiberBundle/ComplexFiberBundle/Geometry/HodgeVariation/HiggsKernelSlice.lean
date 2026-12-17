import ComplexFiberBundle.Geometry.HodgeVariation.HiggsRankSplitting
noncomputable section
open Set Filter Metric Module
open scoped Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam
set_option maxHeartbeats 2400000
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {S : Set E} {f : E → F} {x : E}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem parallel_slice {g : E → F} {L : E →L[ℝ] F} {c : E}
    (h : ∀ᶠ y in 𝓝 c, DifferentiableAt ℝ g y ∧ ∀ v, L v = 0 → fderiv ℝ g y v = 0) :
    ∀ᶠ y in 𝓝 c, L y = L c → g y = g c := by
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds c hδ] with y hy
  intro he
  have hv : L (y - c) = 0 := by rw [map_sub,he,sub_self]
  let γ := AffineMap.lineMap (k := ℝ) c y
  have hc : c ∈ Metric.ball c δ := Metric.mem_ball_self hδ
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (g ∘ γ) 0 t := by
    have h₁ : γ t ∈ Metric.ball c δ := (convex_ball c δ).lineMap_mem hc hy ht
    obtain ⟨h₂,h₃⟩ := hs h₁
    have hγ : HasDerivAt γ (y - c) t := AffineMap.hasDerivAt_lineMap
    have hm := h₂.hasFDerivAt.comp_hasDerivAt t hγ
    rwa [h₃ _ hv] at hm
  have hb := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (f := g ∘ γ) (C := 0) (fun t ht => (hd t ht).differentiableAt)
    (fun t ht => by rw [(hd t ht).deriv,norm_zero]) (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  simp only [Function.comp_apply,γ,AffineMap.lineMap_apply_one,AffineMap.lineMap_apply_zero,
    zero_mul] at hb
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))

omit [FiniteDimensional ℝ F] in
theorem rank_slice {g : E → F} {L : E →L[ℝ] F} {P : F →L[ℝ] F} {c : E}
    (hs : ∀ᶠ y in 𝓝 c, DifferentiableAt ℝ g y ∧ opRank (fderiv ℝ g y) ≤ opRank L)
    (hp : (P ∘ g) =ᶠ[𝓝 c] L) :
    ∀ᶠ y in 𝓝 c, L y = L c → g y = g c := by
  apply parallel_slice
  filter_upwards [hs,hp.eventuallyEq_nhds] with y hy he
  have hd := P.hasFDerivAt.comp y hy.1.hasFDerivAt
  have hm : P.comp (fderiv ℝ g y) = L := hd.unique (L.hasFDerivAt.congr_of_eventuallyEq he)
  exact ⟨hy.1,projected_kernel hy.2 hm⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem isolated_linear {L : E →L[ℝ] F} {c : E}
    (h : ∀ᶠ y in 𝓝 c, L y = L c → y = c) : Function.Injective L := by
  intro x y he
  let p (t : ℝ) := c + t • (x - y)
  have hc : Tendsto p (𝓝 0) (𝓝 c) := by
    have hc' : ContinuousAt p 0 := by unfold p; fun_prop
    simpa only [p,zero_smul,add_zero] using hc'.tendsto
  have hn : ∀ᶠ t in 𝓝[>] (0 : ℝ), L (p t) = L c → p t = c :=
    (hc.eventually h).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,h₁⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and hn).exists
  have h₂ : L (p t) = L c := by
    unfold p
    rw [map_add,map_smul,map_sub,he,sub_self,smul_zero,add_zero]
  have hv : t • (x - y) = 0 := add_left_cancel ((h₁ h₂).trans (add_zero c).symm)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hv).resolve_left (show 0 < t from ht).ne')

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam
end
