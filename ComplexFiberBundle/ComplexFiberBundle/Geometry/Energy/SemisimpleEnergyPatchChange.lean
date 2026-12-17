import ComplexFiberBundle.Geometry.Energy.EnergyLeviCoordinateChange

/-! # Energy Levi form in product coordinates

The derivative of a product chart is block diagonal. On the base the
intertwining identity follows from complex differentiability, leaving
only the fiber identity to check in a neighborhood.
-/

open Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

variable {B V W : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Pullback of the energy Levi form by a holomorphic base change
and a fiber chart intertwining the two complex structures. -/
theorem energyLevi_product_change (J : V →L[ℝ] V) (A : W → W →L[ℝ] W)
    {γ : B → B} {ψ : V → W} {E : B × V → ℝ} {F : B × W → ℝ} {s : B} {z : V}
    (hγ : ContDiffAt ℂ 2 γ s) (hψ : ContDiffAt ℝ 2 ψ z)
    (hF : ContDiffAt ℝ 2 F (γ s, ψ z)) (hA : DifferentiableAt ℝ A (ψ z))
    (energy : E =ᶠ[𝓝 (s,z)] F ∘ Prod.map γ ψ)
    (hol : ∀ᶠ y in 𝓝 z, ∀ v, fderiv ℝ ψ y (J v) = A (ψ y) (fderiv ℝ ψ y v))
    (u v : B × V) :
    energyLeviTwoForm E (Complex.I • ContinuousLinearMap.id ℝ B) (fun _ => J) (s,z) u v =
      energyLeviTwoForm F (Complex.I • ContinuousLinearMap.id ℝ B) A (γ s, ψ z)
        (fderiv ℝ γ s u.1, fderiv ℝ ψ z u.2) (fderiv ℝ γ s v.1, fderiv ℝ ψ z v.2) := by
  let I := Complex.I • ContinuousLinearMap.id ℝ B
  have diff (q : B × V) (hg : ContDiffAt ℂ 2 γ q.1) (hp : ContDiffAt ℝ 2 ψ q.2) :
      fderiv ℝ (Prod.map γ ψ) q = (fderiv ℝ γ q.1).prodMap (fderiv ℝ ψ q.2) :=
    (HasFDerivAt.prodMap q ((hg.restrict_scalars ℝ).differentiableAt (by norm_num)).hasFDerivAt
      (hp.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have intertwine : ∀ᶠ q in 𝓝 (s,z), ∀ a,
      fderiv ℝ (Prod.map γ ψ) q ((I.prodMap J) a) =
        (I.prodMap (A (ψ q.2))) (fderiv ℝ (Prod.map γ ψ) q a) := by
    have base : ContinuousAt Prod.fst (s,z) := continuousAt_fst
    have fiber : ContinuousAt Prod.snd (s,z) := continuousAt_snd
    filter_upwards [base.tendsto.eventually (hγ.eventually (by simp)),
      fiber.tendsto.eventually (hψ.eventually (by simp)), fiber.tendsto.eventually hol]
        with q hg hp hq a
    rw [diff q hg hp]
    refine Prod.ext ?_ (hq a.2)
    change fderiv ℝ γ q.1 (Complex.I • a.1) = Complex.I • fderiv ℝ γ q.1 a.1
    rw [(hg.differentiableAt (by norm_num)).fderiv_restrictScalars ℝ]
    exact (fderiv ℂ γ q.1).map_smul Complex.I a.1
  have h := energyLeviTwoForm_changeCoordinates I (fun _ => J) I A
    ((hγ.restrict_scalars ℝ).prodMap hψ) hF hA energy intertwine u v
  rw [diff (s,z) hγ hψ] at h
  exact h

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
