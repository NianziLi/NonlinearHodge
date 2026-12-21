import NonlinearBKNMorphism.Geometry.HarmonicMetric.HarmonicMetricDescent

/-! # Closedness of the descended fiberwise Kähler form in holomorphic coordinates -/

noncomputable section
open Filter Set
open scoped Manifold Topology ContDiff
namespace NonlinearHodge.PaperGeometry.SuspendedMetric

universe u
variable {G Γ E : Type u} [Group G] [Group Γ] [MulAction Γ E]
variable (Y : ComplexManifold.{u})
local notation "J" => 𝓘(ℂ,Y.model)
local instance : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model

/-- Coefficient of the Hermitian tensor pulled back along a coordinate
parametrization, evaluated on constant coordinate vectors. -/
def coefficient (form : Tensor Y) (φ : Y.model → Y.carrier) (u v : Y.model) (z : Y.model) : ℂ :=
  form.eval (φ z, mfderiv J J φ z u, mfderiv J J φ z v)

/-- Smooth Hermitian coefficients and the exterior derivative of their
imaginary part on constant real coordinate vectors. Testing on arbitrary
holomorphic parametrizations includes all local holomorphic coordinate charts. -/
structure Kahler (form : Tensor Y) : Prop extends PositiveHermitian Y form where
  smooth {O : Set Y.model} (hO : IsOpen O) (φ : Y.model → Y.carrier)
    (hφ : MDifferentiableOn J J φ O) (u v : Y.model) :
    ContDiffOn ℝ ∞ (coefficient Y form φ u v) O
  closed {O : Set Y.model} (hO : IsOpen O) (φ : Y.model → Y.carrier)
    (hφ : MDifferentiableOn J J φ O) (x : Y.model) (hx : x ∈ O) (u v w : Y.model) :
    fderiv ℝ (fun z => (coefficient Y form φ v w z).im) x u +
    fderiv ℝ (fun z => (coefficient Y form φ w u z).im) x v +
    fderiv ℝ (fun z => (coefficient Y form φ u v z).im) x w = 0

variable [MulAction G Y.carrier]
  (hol : ∀ g : G, MDifferentiable (𝓘(ℂ,Y.model)) (𝓘(ℂ,Y.model)) (fun y : Y.carrier => (g • y : Y.carrier)))

theorem coefficient_pull_eqOn (g : G) (form : Tensor Y) {O : Set Y.model} (hO : IsOpen O)
    (φ : Y.model → Y.carrier) (hφ : MDifferentiableOn J J φ O) (u v : Y.model) :
    EqOn (coefficient Y ((pullAction Y hol).smul g form) φ u v)
      (coefficient Y form ((fun y : Y.carrier => g⁻¹ • y) ∘ φ) u v) O := by
  intro x hx
  unfold coefficient
  have hd := (hφ x hx).mdifferentiableAt (hO.mem_nhds hx)
  rw [mfderiv_comp x (hol g⁻¹ _) hd]
  rfl

/-- Positive definiteness, smoothness and closedness are all preserved by
pullback through the given biholomorphic action. -/
theorem kahler_pull (g : G) (form : Tensor Y) (good : Kahler Y form) :
    Kahler Y ((pullAction Y hol).smul g form) where
  toPositiveHermitian := positiveHermitian_pull Y hol g form good.toPositiveHermitian
  smooth hO φ hφ u v := by
    have h := (hol g⁻¹).comp_mdifferentiableOn hφ
    exact (good.smooth hO _ h u v).congr (coefficient_pull_eqOn Y hol g form hO φ hφ u v)
  closed hO φ hφ x hx u v w := by
    have h := (hol g⁻¹).comp_mdifferentiableOn hφ
    have eq (a b : Y.model) :
        fderiv ℝ (fun z => (coefficient Y ((pullAction Y hol).smul g form) φ a b z).im) x =
        fderiv ℝ (fun z =>
          (coefficient Y form ((fun y : Y.carrier => g⁻¹ • y) ∘ φ) a b z).im) x := by
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [hO.mem_nhds hx] with z hz
      exact congrArg Complex.im (coefficient_pull_eqOn Y hol g form hO φ hφ a b hz)
    rw [eq,eq,eq]
    exact good.closed hO _ h x hx u v w

variable (ρ : Γ →* G) (form : Tensor Y)
local notation "K" => @MulAction.stabilizer G (Tensor Y) _ (pullAction Y hol) form

/-- Existence in the fiberwise Kähler class of the model orbit, from the
Donaldson–Corlette harmonic-map existence statement. The descended tensor
and its Kähler property on every fiber are constructed. -/
theorem exists_harmonic_fiber_kahler
    (harmonic : (E → G ⧸ K) → Prop)
    (donaldsonCorlette : ∃ H, harmonic H ∧ ∀ γ x, H (γ • x) = ρ γ • H x)
    (good : Kahler Y form) :
    ∃ w : VerticalPairs Y hol ρ E → ℂ, ∃ H : E → G ⧸ K, harmonic H ∧
      (∀ γ x, H (γ • x) = ρ γ • H x) ∧
      (∀ x t, w (Quotient.mk _ (x,t)) = (family Y hol form H x).eval t) ∧
      ∀ x : E, Kahler Y (⟨fun t => w (Quotient.mk _ (x,t))⟩ : Tensor Y) := by
  obtain ⟨H,hh,he⟩ := donaldsonCorlette
  refine ⟨descend Y hol ρ form H he,H,hh,he,fun _ _ => rfl, ?_⟩
  intro x
  letI := pullAction Y hol
  change Kahler Y (MulAction.ofQuotientStabilizer G form (H x))
  obtain ⟨g,hg⟩ := MulAction.ofQuotientStabilizer_mem_orbit G form (H x)
  rw [← hg]
  exact kahler_pull Y hol g form good

end NonlinearHodge.PaperGeometry.SuspendedMetric
