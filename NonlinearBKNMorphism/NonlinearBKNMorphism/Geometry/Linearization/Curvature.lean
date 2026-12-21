import NonlinearBKNMorphism.Geometry.Linearization.HiggsSection

/-!
# Local formulas for the connection and the two curvatures

Use the order (base, fiber) and `delta` of the first paper. The tags `true`
and `false` indicate (1,0) and (0,1) respectively. Each of Γ, Δ and θ denotes
a vertical coefficient contracted against a fixed base direction.
-/

noncomputable section
open NzLean.DifferentialGeometry.Lemma232

namespace NonlinearBKNMorphism.Linearization

universe u
variable {B V : Type u}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]

/-- Curvature of the horizontal lifts on a pair of constant base fields.
Here Γ is contracted against `v` of type `p`, Δ against `w` of type `q`. -/
def chartCurvature (p q : Bool) (Γ Δ : B × V → V) (y : B × V) (v w : B) :=
  delta p (fun t => Δ (t,y.2)) y.1 v - delta q (fun t => Γ (t,y.2)) y.1 w +
    fieldBracket (fun z => Γ (y.1,z)) (fun z => Δ (y.1,z)) y.2

/-- The mixed pseudo-curvature in holomorphic-first order. -/
def mixedPseudo (Γ θ : B × V → V) (y : B × V) (w : B) :=
  -delta false (fun t => θ (t,y.2)) y.1 w -
    fieldBracket (fun z => Γ (y.1,z)) (fun z => θ (y.1,z)) y.2

/-- A coefficient of ∂u or ∂̄u. -/
def defect (p : Bool) (Γ : B × V → V) (u : B → V) (v x : B) :=
  delta p u x v - Γ (x,u x)

/-- The pullback connection on a coefficient σ. The horizontal bracket
contributes the negative vertical derivative of Γ. The last term is the
fiber connection in the vertical part of the section differential. -/
def pullbackD (p : Bool) (A : B × V → V →L[ℂ] V →L[ℂ] V)
    (Γ : B × V → V) (u : B → V) (v : B) (σ : B → V) (x : B) :=
  delta p σ x v - verticalD Γ (x,u x) (σ x) +
    A (x,u x) (defect p Γ u v x) (σ x)

/-- The exterior covariant derivative on the pair of constant base fields. -/
def exteriorSecond (p q : Bool) (A : B × V → V →L[ℂ] V →L[ℂ] V)
    (Γ Δ : B × V → V) (u : B → V) (v w x : B) :=
  pullbackD p A Γ u v (defect q Δ u w) x -
    pullbackD q A Δ u w (defect p Γ u v) x

end NonlinearBKNMorphism.Linearization
