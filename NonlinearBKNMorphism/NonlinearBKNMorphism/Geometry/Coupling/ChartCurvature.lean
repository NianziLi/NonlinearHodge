import NonlinearBKNMorphism.Geometry.Linearization.Curvature

/-!
# The mixed curvature decomposition in adapted local coordinates

The vertical coefficient bracket and Wirtinger projections are those
of the first paper. The order of the arguments is holomorphic first.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling

open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Linearization

universe u
variable {B V : Type u}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]

/-- The mixed coefficient of the prime pseudocurvature. -/
def mixedPrime (Γ β : B × V → V) (y : B × V) (v : B) :=
  delta true (fun t => β (t,y.2)) y.1 v +
    fieldBracket (fun z => Γ (y.1,z)) (fun z => β (y.1,z)) y.2

omit [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [NormedSpace ℝ V] in
/-- Addition of two relatively holomorphic fields preserves the local
lifting condition. -/
theorem lifted_sum {Γ θ : B × V → V} {x : B} {z : V}
    (hΓ : DifferentiableAt ℂ (fun t => Γ (x,t)) z)
    (hθ : DifferentiableAt ℂ (fun t => θ (x,t)) z) :
    DifferentiableAt ℂ (fun t => (Γ + θ) (x,t)) z := hΓ.add hθ

theorem delta_additive (p : Bool) {f g : B → V} {x : B}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : B) :
    delta p (fun t => f t + g t) x v = delta p f x v + delta p g x v := by
  unfold delta
  rw [fderiv_fun_add hf hg, add_apply, add_apply, splitC_add]

/-- Lemma 4.9 for an arbitrary pair of constant coordinate directions.
Γ, Δ are the coefficients of the old connection. θ, β are the two
Higgs corrections. Only the derivatives actually evaluated are needed. -/
theorem chart_curvature_decomposition {Γ Δ θ β : B × V → V} {x : B} {z : V}
    (hsΓ : DifferentiableAt ℝ (fun t => Γ (t,z)) x)
    (hsΔ : DifferentiableAt ℝ (fun t => Δ (t,z)) x)
    (hsθ : DifferentiableAt ℝ (fun t => θ (t,z)) x)
    (hsβ : DifferentiableAt ℝ (fun t => β (t,z)) x)
    (hΓ : DifferentiableAt ℂ (fun t => Γ (x,t)) z)
    (hΔ : DifferentiableAt ℂ (fun t => Δ (x,t)) z)
    (hθ : DifferentiableAt ℂ (fun t => θ (x,t)) z)
    (hβ : DifferentiableAt ℂ (fun t => β (x,t)) z) (v w : B) :
    chartCurvature true false (Γ + θ) (Δ + β) (x,z) v w =
      chartCurvature true false Γ Δ (x,z) v w + mixedPrime Γ β (x,z) v +
      mixedPseudo Δ θ (x,z) w +
      fieldBracket (fun t => θ (x,t)) (fun t => β (x,t)) z := by
  simp only [chartCurvature, mixedPrime, mixedPseudo, Pi.add_apply,
    delta_additive true hsΔ hsβ, delta_additive false hsΓ hsθ,
    fieldBracket, fderiv_fun_add hΓ hθ, fderiv_fun_add hΔ hβ, add_apply, map_add]
  abel

end NonlinearBKNMorphism.Coupling
