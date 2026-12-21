import NonlinearBKNMorphism.Geometry.Correspondence.MatrixHolomorphic
import NonlinearBKNMorphism.Geometry.Correspondence.CompactRealCoefficients

/-!
# Regularity of holomorphic representations of a connected linear group

Compact averaging gives polynomial representatives for all coefficients
on a compact real form. Analytic continuation in the affine matrix
presentation proves equality with the original coefficients everywhere.
-/

noncomputable section
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

open NonlinearBKNMorphism GroupAtlas Set Filter
open ComplexFiberBundle.Geometry.FlatBundles.AffineCoordinates
open scoped Topology

variable (G : ReductiveGroup)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

omit [NormedSpace ℂ V] in
/-- The exponential coordinates also detect continuity with respect
to the topology induced by the affine embedding. -/
theorem continuous_of_parameter {X : Type*} [TopologicalSpace X]
    (p : X → G.Points) (hp : Continuous (G.coord ∘ p))
    {f : G.Points → V} (hf : ∀ g, Continuous (f ∘ G.param g)) :
    Continuous (f ∘ p) := by
  rw [continuous_iff_continuousAt]
  intro x
  let g := p x
  obtain ⟨b⟩ := G.ambientLaw.exists_log
  let z := G.ambientMul (G.coord g⁻¹) ∘ (G.coord ∘ p)
  have he (y : X) : z y = G.coord (g⁻¹ * p y) := G.ambientMul_coord _ _
  have h₀ : z x = G.ambientLaw.e := by
    change z x = G.coord 1
    rw [he,show p x = g from rfl,inv_mul_cancel]
  have hz : Tendsto z (𝓝 x) (𝓝 G.ambientLaw.e) := by
    rw [← h₀]
    exact ((G.ambientMul (G.coord g⁻¹)).continuous.comp hp).continuousAt
  have hd : ContinuousAt (b.log ∘ z) x := by
    exact (show ContinuousAt b.log (z x) from h₀.symm ▸ b.diff.continuousAt).comp
      ((G.ambientMul (G.coord g⁻¹)).continuous.comp hp).continuousAt
  apply ((hf g).continuousAt.comp hd).congr_of_eventuallyEq
  filter_upwards [hz.eventually b.right] with y hy
  refine congrArg f (G.coord_injective ?_)
  refine ((G.coord_param g (b.log (z y))).trans ?_).symm
  change G.ambientMul (G.coord g) (G.ambientLaw.exponential (b.log (z y))) = G.coord (p y)
  refine (congrArg (G.ambientMul (G.coord g))
    ((hy ⟨_,(he y).symm⟩).trans (he y))).trans ?_
  rw [G.ambientMul_coord,mul_inv_cancel_left]

theorem diff_param {f : G.Points → V}
    (hf : ∀ (d : ℕ) (p : (Fin d → ℂ) → G.Points),
      Differentiable ℂ (G.coord ∘ p) → Differentiable ℂ (f ∘ p))
    (g : G.Points) : Differentiable ℂ (f ∘ G.param g) := by
  let L := (Module.finBasis ℂ G.Lie).equivFun.toContinuousLinearEquiv
  have h := hf _ (G.param g ∘ L.symm) ((G.param_diff g).comp L.symm.differentiable)
  have e : (f ∘ (G.param g ∘ L.symm)) ∘ L = f ∘ G.param g := by ext y; simp
  rw [← e]
  exact h.comp L.differentiable

variable [FiniteDimensional ℂ V]

theorem regular_coeff (hc : IsPreconnected (range G.coord))
    (K : Subgroup G.Points) (hk : G.CompactRealForm (K : Set G.Points))
    (ρ : G.Points →* Module.End ℂ V)
    (hρ : ∀ (d : ℕ) (p : (Fin d → ℂ) → G.Points), Differentiable ℂ (G.coord ∘ p) →
      ∀ v, Differentiable ℂ (fun z => ρ (p z) v))
    (ℓ : V →ₗ[ℂ] ℂ) (v : V) :
    IsPoly G.coord (fun g => ℓ (ρ g v)) := by
  have h (w : V) (g : G.Points) : Differentiable ℂ (fun z => ρ (G.param g z) w) :=
    G.diff_param (f := fun a => ρ a w) (fun d p hp => hρ d p hp w) g
  have r : G.ContinuousRestriction K ρ := by
    let _ := G.subgroupTopology K
    intro w
    exact G.continuous_of_parameter K.subtype (G.subgroup_coord_continuous K)
      (f := fun a => ρ a w) (fun g => (h w g).continuous)
  obtain ⟨P,hP⟩ := G.coefficient_on_compactRealForm K hk ρ r ℓ v
  let F (g : G.Points) := MvPolynomial.eval (G.coord g) P - ℓ (ρ g v)
  have hf (g : G.Points) : Differentiable ℂ (F ∘ G.param g) :=
    ((G.polynomial_diff P).comp (G.param_diff g)).sub
      (ℓ.toContinuousLinearMap.differentiable.comp (h v g))
  exact ⟨P,fun g => sub_eq_zero.mp
    (G.compact_unique hc K hk hf (fun x hx => sub_eq_zero.mpr (hP x hx)) g)⟩

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
