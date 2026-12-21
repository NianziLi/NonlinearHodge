import NonlinearBKNMorphism.Algebra.LieTheory.HamiltonianIdentity
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Algebra.Lie.Prod

/-!
# Split Hamiltonian fields on the product

In §6.1 the domain of the comoment is the direct sum of the two domains,
even when each of them consists of *all* Hamiltonian fields. The product
does not need an extension of the comoment to nonsplit fields.
-/
noncomputable section

namespace NonlinearBKNMorphism.Products

open Coupling
variable {E F L M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [LieRing L] [LieAlgebra ℂ L] [Module ℝ L]
  [LieRing M] [LieAlgebra ℂ M] [Module ℝ M]
  (d : Direction E L) (e : Direction F M)

/-- The bracket, real form, evaluation in the orthogonal sum, and
fiberwise comoment on split fields, in one unitary direction. -/
def product : Direction (WithLp 2 (E × F)) (L × M) where
  A := (d.A, e.A)
  B := (d.B, e.B)
  X := (d.X, e.X)
  Y := (d.Y, e.Y)
  k := d.k.prod e.k
  totallyReal z hz hi := Prod.ext (d.totallyReal z.1 hz.1 hi.1)
    (e.totallyReal z.2 hz.2 hi.2)
  x_mem := ⟨d.x_mem, e.x_mem⟩
  y_mem := ⟨d.y_mem, e.y_mem⟩
  ev := (WithLp.linearEquiv 2 ℂ (E × F)).symm.toLinearMap.comp (d.ev.prodMap e.ev)
  μ := d.μ.coprod e.μ
  equivariant x hx y hy := by
    change d.μ ⁅x.1, y.1⁆ + e.μ ⁅x.2, y.2⁆ =
      (inner ℂ (WithLp.toLp 2 (d.ev x.1, e.ev x.2))
        (WithLp.toLp 2 (d.ev y.1, e.ev y.2))).im
    rw [d.equivariant _ hx.1 _ hy.1, e.equivariant _ hx.2 _ hy.2,
      WithLp.prod_inner_apply, Complex.add_im]

theorem product_theta : (product d e).theta = (d.theta, e.theta) := rfl

theorem product_conjugate : (product d e).thetaBar = (d.thetaBar, e.thetaBar) := rfl

/-- The mixed formulas of Lemma 6.2. -/
theorem product_curvature :
    (product d e).curvature = (d.curvature, e.curvature) ∧
    (product d e).pseudoDouble = (d.pseudoDouble, e.pseudoDouble) ∧
    (product d e).pseudoPrime = (d.pseudoPrime, e.pseudoPrime) := ⟨rfl, rfl, rfl⟩

theorem product_harmonic (hd : d.curvature = 0) (gd : d.pseudoDouble = 0)
    (he : e.curvature = 0) (ge : e.pseudoDouble = 0) :
    (product d e).curvature = 0 ∧ (product d e).pseudoDouble = 0 :=
  ⟨Prod.ext hd he, Prod.ext gd ge⟩

theorem product_preserves (hd : d.Preserves) (he : e.Preserves) :
    (product d e).Preserves := by
  intro v hv
  obtain ⟨h1,h2⟩ := hd v.1 hv.1
  obtain ⟨h3,h4⟩ := he v.2 hv.2
  exact ⟨⟨h1,h3⟩, ⟨h2,h4⟩⟩

theorem product_comoment (v : L × M) :
    (product d e).μ v = d.μ v.1 + e.μ v.2 := rfl

/-- The base correction in minimal coupling is additive. -/
theorem product_zeta (H₁ H₂ ζ₁ ζ₂ : ℝ)
    (hd : H₁ = -d.μ (diag ⁅d.A, d.B⁆) + ζ₁)
    (he : H₂ = -e.μ (diag ⁅e.A, e.B⁆) + ζ₂) :
    H₁ + H₂ = -(product d e).μ (diag ⁅(product d e).A, (product d e).B⁆) + (ζ₁ + ζ₂) := by
  change H₁ + H₂ = -(d.μ (diag ⁅d.A, d.B⁆) + e.μ (diag ⁅e.A, e.B⁆)) + (ζ₁ + ζ₂)
  rw [hd, he]
  abel

end NonlinearBKNMorphism.Products
