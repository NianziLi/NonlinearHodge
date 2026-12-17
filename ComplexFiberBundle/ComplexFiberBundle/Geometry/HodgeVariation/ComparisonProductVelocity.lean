import ComplexFiberBundle.Geometry.HodgeVariation.HodgeTangentDimension

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison


section Paths

variable {M N B : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {U : Set M} {V : Set N} {x : M} {y : N} {F : M → N} {G : N → M}

private theorem range_speed (hf : DifferentiableAt ℝ F x)
    (hv : ∀ᶠ z in 𝓝 x, F z ∈ V) (v : M) : Speed V (F x) (fderiv ℝ F x v) := by
  let γ : ℝ → M := fun t => x + t • v
  have hγ : HasDerivAt γ v 0 := by
    simpa only [γ,one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have h₀ : γ 0 = x := by simp [γ]
  have ht : Tendsto γ (𝓝 0) (𝓝 x) := h₀ ▸ hγ.continuousAt.tendsto
  exact ⟨F ∘ γ,congrArg F h₀,hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ h₀.symm,
    ht.eventually hv⟩

private theorem speed_left (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G (F x))
    (he : ∀ᶠ z in 𝓝 x, z ∈ U → G (F z) = z) {v : M} (hv : Speed U x v) :
    fderiv ℝ G (F x) (fderiv ℝ F x v) = v := by
  obtain ⟨γ,hx,hγ,hu⟩ := hv
  have ht : Tendsto γ (𝓝 0) (𝓝 x) := hx ▸ hγ.continuousAt.tendsto
  have h : γ =ᶠ[𝓝 0] G ∘ F ∘ γ := by
    filter_upwards [ht.eventually he,hu] with t h h'
    exact (h h').symm
  have hd := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hx.symm
  have hd' := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (congrArg F hx.symm)
  exact (hd'.congr_of_eventuallyEq h).unique hγ

/-- A product with a fixed fiber, including its actual tangent
subspace. No ambient extension of a fiber tangent is part of the data. -/
theorem product_velocity
    (p : M →ₗ[ℝ] B) (P : Submodule ℝ N) (hp : Function.Surjective p)
    (hm : ∀ v, p v = 0 ↔ Speed U x v)
    (hn : ∀ w, w ∈ P ↔ Speed V y w)
    (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G y)
    (hxy : F x = y) (hyx : G y = x)
    (hv : ∀ᶠ z in 𝓝 x, F z ∈ V ∧ (z ∈ U → G (F z) = z))
    (hu : ∀ᶠ z in 𝓝 y, G z ∈ U ∧ (z ∈ V → F (G z) = z)) :
    ∃ e : M ≃ₗ[ℝ] (B × ↥P), ∀ v,
      (e v).1 = p v ∧ (e v).2.val = fderiv ℝ F x v := by
  have h₁ (v : M) : fderiv ℝ F x v ∈ P := by
    apply (hn _).mpr
    rw [← hxy]
    exact range_speed hf (hv.mono fun _ h => h.1) v
  have h₂ (w : N) : p (fderiv ℝ G y w) = 0 := by
    apply (hm _).mpr
    rw [← hyx]
    exact range_speed hg (hu.mono fun _ h => h.1) w
  have h₃ (v : M) (h : p v = 0) :
      fderiv ℝ G y (fderiv ℝ F x v) = v := by
    rw [← hxy] at hg ⊢
    exact speed_left hf hg (hv.mono fun _ h => h.2) ((hm v).mp h)
  have h₄ (w : N) (h : w ∈ P) :
      fderiv ℝ F x (fderiv ℝ G y w) = w := by
    rw [← hyx] at hf ⊢
    exact speed_left hg hf (hu.mono fun _ h => h.2) ((hn w).mp h)
  let a := p.prod ((fderiv ℝ F x).toLinearMap.codRestrict P h₁)
  have hi : Function.Injective a := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v h
    have h₀ : p v = 0 := congrArg Prod.fst h
    have h₀' : fderiv ℝ F x v = 0 := congrArg (fun t => t.2.val) h
    have hv := h₃ v h₀
    rw [h₀',map_zero] at hv
    exact hv.symm
  have hs : Function.Surjective a := by
    rintro ⟨b,w⟩
    obtain ⟨u,hb⟩ := hp b
    let z := w.val - fderiv ℝ F x u
    have hz : z ∈ P := P.sub_mem w.property (h₁ u)
    refine ⟨fderiv ℝ G y z + u,Prod.ext ?_ (Subtype.ext ?_)⟩
    · change p (fderiv ℝ G y z + u) = b
      rw [map_add,h₂,hb,zero_add]
    · change fderiv ℝ F x (fderiv ℝ G y z + u) = w.val
      rw [map_add,h₄ z hz]
      exact sub_add_cancel _ _
  exact ⟨LinearEquiv.ofBijective a ⟨hi,hs⟩,fun _ => ⟨rfl,rfl⟩⟩

end Paths

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
