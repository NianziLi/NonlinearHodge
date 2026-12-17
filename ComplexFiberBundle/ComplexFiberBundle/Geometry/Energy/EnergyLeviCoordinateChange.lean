import ComplexFiberBundle.Geometry.Energy.EnergySymplecticConnection

/-! # The energy two-form under changes of complex coordinates -/

noncomputable section

open Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.RelativeSymplectic

section OneForm

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Exterior differentiation commutes with pullback of a covector field.
The two symmetric second-derivative terms of the coordinate change cancel. -/
theorem alternatingFDeriv_pullback {g : P → Q} {p : P}
    {α : Q → Q →L[ℝ] ℝ} {β : P → P →L[ℝ] ℝ}
    (hg : ContDiffAt ℝ 2 g p) (hα : DifferentiableAt ℝ α (g p))
    (pullback : β =ᶠ[𝓝 p] fun q => (α (g q)).comp (fderiv ℝ g q))
    (u v : P) :
    fderiv ℝ β p u v - fderiv ℝ β p v u =
      fderiv ℝ α (g p) (fderiv ℝ g p u) (fderiv ℝ g p v) -
      fderiv ℝ α (g p) (fderiv ℝ g p v) (fderiv ℝ g p u) := by
  let D := fderiv ℝ g
  have hD : DifferentiableAt ℝ D p :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hαg : HasFDerivAt (fun q => α (g q)) ((fderiv ℝ α (g p)).comp (D p)) p :=
    hα.hasFDerivAt.comp p (hg.differentiableAt (by norm_num)).hasFDerivAt
  have deriv := (hαg.clm_comp hD.hasFDerivAt).fderiv
  have applyDeriv (a b : P) :
      fderiv ℝ β p a b =
        fderiv ℝ α (g p) (D p a) (D p b) + α (g p) (fderiv ℝ D p a b) := by
    have eq := congrArg (fun L : P →L[ℝ] P →L[ℝ] ℝ => L a b) (pullback.fderiv_eq.trans deriv)
    simpa only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply,ContinuousLinearMap.flip_apply,add_comm] using eq
  rw [applyDeriv u v,applyDeriv v u,(hg.isSymmSndFDerivAt (by simp)).eq u v]
  ring

end OneForm

section Product

variable {P W S V : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ W] [FiniteDimensional ℝ V]

/-- A linear change of product tangent coordinates over an invertible
base map carries the energy-orthogonal lift to the energy-orthogonal
lift whenever it carries the two-form. -/
theorem horizontalLift_changeCoordinates
    (g : (P × W) ≃L[ℝ] (S × V)) (base : P ≃L[ℝ] S)
    (over : ∀ q, (g q).1 = base q.1)
    (ω : Form (P × W)) (η : Form (S × V))
    (hω : FiberNondegenerate ω) (hη : FiberNondegenerate η)
    (forms : ∀ u v, ω u v = η (g u) (g v)) (b : P) :
    g (horizontalLift ω hω b) = horizontalLift η hη (base b) := by
  let z := g (horizontalLift ω hω b)
  have hz : z.1 = base b := over _
  rw [← hz]
  apply (eq_horizontalLift_iff η hη z).mpr
  intro v
  let w := g.symm (0,v)
  have wZero : w.1 = 0 := by
    apply base.injective
    rw [map_zero,← over]
    exact congrArg Prod.fst (g.apply_symm_apply (0,v))
  have wEq : w = (0,w.2) := Prod.ext wZero rfl
  have ortho := horizontalLift_horizontal ω hω b w.2
  rw [← wEq,forms,g.apply_symm_apply] at ortho
  exact ortho

end Product

end NonlinearHodge.PaperGeometry.RelativeSymplectic

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

variable {P W S V : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

set_option maxHeartbeats 1800000 in
/-- The full energy Levi form is natural under a nonlinear change of
coordinates intertwining the varying complex structures. -/
theorem energyLeviTwoForm_changeCoordinates {g : P × W → S × V} {p : P × W}
    {E₁ : P × W → ℝ} {E₂ : S × V → ℝ}
    (I₁ : P →L[ℝ] P) (A₁ : W → W →L[ℝ] W)
    (I₂ : S →L[ℝ] S) (A₂ : V → V →L[ℝ] V)
    (hg : ContDiffAt ℝ 2 g p) (hE₂ : ContDiffAt ℝ 2 E₂ (g p))
    (hA₂ : DifferentiableAt ℝ A₂ (g p).2)
    (energy : E₁ =ᶠ[𝓝 p] E₂ ∘ g)
    (holomorphic : ∀ᶠ q in 𝓝 p, ∀ a,
      fderiv ℝ g q ((I₁.prodMap (A₁ q.2)) a) =
        (I₂.prodMap (A₂ (g q).2)) (fderiv ℝ g q a)) (u v : P × W) :
    energyLeviTwoForm E₁ I₁ A₁ p u v =
      energyLeviTwoForm E₂ I₂ A₂ (g p) (fderiv ℝ g p u) (fderiv ℝ g p v) := by
  have nearG : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ g q :=
    (hg.eventually (by simp)).mono fun _ h => h.differentiableAt (by norm_num)
  have nearE : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ E₂ (g q) :=
    hg.continuousAt.tendsto.eventually
      ((hE₂.eventually (by simp)).mono fun _ h => h.differentiableAt (by norm_num))
  have pull : dCEOneForm E₁ I₁ A₁ =ᶠ[𝓝 p]
      fun q => (dCEOneForm E₂ I₂ A₂ (g q)).comp (fderiv ℝ g q) := by
    filter_upwards [energy.eventuallyEq_nhds,holomorphic,nearG,nearE] with q he hJ dh de
    apply ContinuousLinearMap.ext
    intro a
    simp only [dCEOneForm,ContinuousLinearMap.neg_apply,ContinuousLinearMap.comp_apply]
    rw [he.fderiv_eq,fderiv_comp q de dh,ContinuousLinearMap.comp_apply,hJ a]
  have h := RelativeSymplectic.alternatingFDeriv_pullback hg
    (dCEOneForm_differentiableAt E₂ I₂ A₂ (g p).1 (g p).2 hE₂ hA₂) pull u v
  simpa only [energyLeviTwoForm,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.flip_apply,smul_eq_mul] using congrArg (fun t : ℝ => (2 : ℝ)⁻¹ * t) h

end NonlinearHodge.PaperGeometry.SemisimpleEnergy