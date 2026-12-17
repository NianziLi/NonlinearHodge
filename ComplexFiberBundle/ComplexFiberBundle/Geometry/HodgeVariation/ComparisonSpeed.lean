import ComplexFiberBundle.Geometry.HodgeVariation.HodgeComparisonReadout

/-! Tangent equivalence on individual fibers. The two representatives
are only required to be differentiable within the fiber coordinate
sets. They have no prescribed behavior in any transverse direction. -/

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
variable {M N : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N]
    {U : Set M} {V : Set N} {x : M} {y : N} {F : M → N} {G : N → M}

def Speed (U : Set M) (x v : M) : Prop :=
  ∃ γ : ℝ → M, γ 0 = x ∧ HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ U

theorem inverse_speed (hf : DifferentiableWithinAt ℝ F U x)
    (hg : DifferentiableWithinAt ℝ G V y) (h₀ : F x = y)
    (he : ∀ᶠ z in 𝓝 x, z ∈ U → F z ∈ V ∧ G (F z) = z)
    {v : M} (hv : Speed U x v) :
    Speed V y (fderivWithin ℝ F U x v) ∧
      fderivWithin ℝ G V y (fderivWithin ℝ F U x v) = v := by
  obtain ⟨γ,hx,hγ,hu⟩ := hv
  have ht : Tendsto γ (𝓝 0) (𝓝 x) := hx ▸ hγ.continuousAt.tendsto
  have h : ∀ᶠ t in 𝓝 (0:ℝ), F (γ t) ∈ V ∧ G (F (γ t)) = γ t := by
    filter_upwards [ht.eventually he,hu] with t he' hu'
    exact he' hu'
  have hy : (F ∘ γ) 0 = y := by rw [Function.comp_apply,hx,h₀]
  have hd := hf.hasFDerivWithinAt.comp_hasDerivAt_of_eq 0 hγ hu hx.symm
  refine ⟨⟨F ∘ γ,hy,hd,h.mono fun _ h => h.1⟩,?_⟩
  have hd' := hg.hasFDerivWithinAt.comp_hasDerivAt_of_eq 0 hd (h.mono fun _ h => h.1) hy.symm
  exact (hd'.congr_of_eventuallyEq (show γ =ᶠ[𝓝 0] G ∘ F ∘ γ from
    h.mono fun _ h => h.2.symm)).unique hγ

theorem speed_equiv {P : Submodule ℝ M} {Q : Submodule ℝ N}
    (hp : ∀ v, v ∈ P ↔ Speed U x v) (hq : ∀ w, w ∈ Q ↔ Speed V y w)
    (hf : DifferentiableWithinAt ℝ F U x) (hg : DifferentiableWithinAt ℝ G V y)
    (hf₀ : F x = y) (hg₀ : G y = x)
    (hL : ∀ᶠ z in 𝓝 x, z ∈ U → F z ∈ V ∧ G (F z) = z)
    (hR : ∀ᶠ z in 𝓝 y, z ∈ V → G z ∈ U ∧ F (G z) = z) :
    ∃ e : P ≃ₗ[ℝ] Q, (∀ v : P, (e v).val = fderivWithin ℝ F U x v.val) ∧
      ∀ w : Q, (e.symm w).val = fderivWithin ℝ G V y w.val := by
  have hf' (v : P) := inverse_speed hf hg hf₀ hL ((hp _).mp v.property)
  have hg' (w : Q) := inverse_speed hg hf hg₀ hR ((hq _).mp w.property)
  let a := ((fderivWithin ℝ F U x).toLinearMap.comp P.subtype).codRestrict Q
    (fun v => (hq _).mpr (hf' v).1)
  let b := ((fderivWithin ℝ G V y).toLinearMap.comp Q.subtype).codRestrict P
    (fun w => (hp _).mpr (hg' w).1)
  have h₁ : Function.LeftInverse b a := fun v => Subtype.ext (hf' v).2
  have h₂ : Function.RightInverse b a := fun w => Subtype.ext (hg' w).2
  exact ⟨LinearEquiv.ofLinearMap a b (LinearMap.ext h₂) (LinearMap.ext h₁),
    fun _ => rfl,fun _ => rfl⟩
end Paths


end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
