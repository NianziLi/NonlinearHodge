import NonlinearBKNMorphism.Geometry.Correspondence.PlotRepresentation
import NonlinearBKNMorphism.Geometry.Correspondence.ProjectiveFrame
import NonlinearBKNMorphism.Geometry.Correspondence.ProjectiveOrbits

/-!
# Projective representations on invariant subspaces

It suffices for the image to contain a projective frame of the subspace.
No choice of scalings has to work simultaneously on distinct components.
-/

noncomputable section
open NzLean.NonlinearHarmonicMetrics.Definition520
open Filter Set
open scoped Topology

namespace NonlinearBKNMorphism.ProjectiveMonodromy.LinearOrbits

universe u
variable {I J : Type} [Fintype I] [Fintype J] {K : KahlerBase.{u}}
  {L : ReductiveOfKahlerType K} {c : Coordinates L.Y I}
  (h : LinearOrbits L c)
  (e : (J → ℂ) →ₗ[ℂ] (I → ℂ)) (he : Function.Injective e)
  (R : L.G.Points → (J → ℂ) ≃ₗ[ℂ] (J → ℂ))
  (hR : ∀ g v, e (R g v) = h.matrix g (e v))

omit [Fintype J] in
include he hR in
theorem line_product (g k : L.G.Points)
    (v : J → ℂ) (hv : ∃ y : L.Y.carrier, ∃ a : ℂ, a ≠ 0 ∧ e v = a • (c.lift y).ofLp) :
    ∃ b : ℂ, b ≠ 0 ∧ R (g*k) v = b • R g (R k v) := by
  obtain ⟨y,a,_,ea⟩ := hv
  obtain ⟨b,hb,eb⟩ := h.product_line g k y
  refine ⟨b,hb,he ?_⟩
  rw [hR,map_smul,hR,hR,ea,map_smul,map_smul,map_smul,eb,smul_comm a b]

omit [Fintype J] in
include he hR in
theorem line_lift {n : ℕ} (p : (Fin n → ℂ) → L.G.Points)
    (hp : Differentiable ℂ (L.G.coord ∘ p)) (z : Fin n → ℂ)
    (v : J → ℂ) (hv : ∃ y : L.Y.carrier, ∃ a : ℂ, a ≠ 0 ∧ e v = a • (c.lift y).ofLp) :
    ∃ f : (Fin n → ℂ) → J → ℂ, DifferentiableAt ℂ f z ∧
      ∀ᶠ t in 𝓝 z, ∃ b : ℂ, b ≠ 0 ∧ f t = b • R (p t) v := by
  obtain ⟨y,a,ha,ea⟩ := hv
  obtain ⟨q,dq,hq⟩ := h.local_line y p hp z
  let P := e.leftInverse.toContinuousLinearMap
  have hP (w : J → ℂ) : P (e w) = w :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr he) w
  refine ⟨P ∘ q,P.differentiableAt.comp z dq,?_⟩
  filter_upwards [hq] with t ht
  obtain ⟨b,hb,eb⟩ := ht
  refine ⟨b/a,div_ne_zero hb ha,?_⟩
  rw [Function.comp_apply,← hP (R (p t) v),hR,ea,map_smul,eb,map_smul,
    map_smul,smul_smul,div_mul_cancel₀ _ ha]

include he hR in
theorem representation (b : Module.Basis J ℂ (J → ℂ))
    (hb : ∀ v ∈ insert (∑ i, b i) (range b), ∃ y : L.Y.carrier, ∃ a : ℂ, a ≠ 0 ∧
      e v = a • (c.lift y).ofLp) :
    ∃ r : PlotRepresentation L J, r.matrix = R := by
  have hi (i : J) := hb (b i) (mem_insert_of_mem _ (mem_range_self i))
  have hs := hb _ (mem_insert _ _)
  refine ⟨⟨R,?_,?_⟩,rfl⟩
  · intro g k
    exact proportional_frame b (R (g*k)) ((R k).trans (R g))
      (fun i => h.line_product e he R hR g k _ (hi i))
      (h.line_product e he R hR g k _ hs)
  · intro n p hp z
    choose f df hf using fun i => h.line_lift e he R hR p hp z _ (hi i)
    obtain ⟨f₀,d₀,h₀⟩ := h.line_lift e he R hR p hp z _ hs
    exact localLift_frame b (fun t => R (p t)) z f f₀ df d₀ hf h₀

end NonlinearBKNMorphism.ProjectiveMonodromy.LinearOrbits
