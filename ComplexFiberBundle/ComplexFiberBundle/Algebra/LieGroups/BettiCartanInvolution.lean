import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinQuotientInvolution
import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinRepresentedOrbitGerm
import ComplexFiberBundle.Geometry.GaugeTheory.HitchinHolonomyGaugeConverse
import Mathlib.Topology.Algebra.Module.Star

/-! # Cartan involution on the surface representation quotient -/

noncomputable section

open Set
open scoped Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

open HitchinSlice

variable {A : Type*} [NormedRing A]
  {g : ℕ} {H : Subgroup Aˣ} (σ : H ≃* H)

/-- Postcomposition on generator values preserves the surface relation. -/
def representedSurfacePostcomp (x : RepresentedSurface g H) : RepresentedSurface g H :=
  ⟨σ ∘ x.val, by
    change Weil.handleWord (σ.toMonoidHom ∘ x.val) (List.finRange g) = 1
    rw [← Weil.map_handleWord]
    have h : Weil.handleWord x.val (List.finRange g) = 1 := x.property
    rw [h,map_one]⟩

theorem representedSurfacePostcomp_involutive (hσ : Function.Involutive σ) :
    Function.Involutive (representedSurfacePostcomp (g := g) σ) := by
  intro x
  exact Subtype.ext (funext fun j => hσ (x.val j))

theorem representedSurfacePostcomp_smul (a : H) (x : RepresentedSurface g H) :
    representedSurfacePostcomp σ (a • x) = σ a • representedSurfacePostcomp σ x := by
  apply Subtype.ext
  funext j
  change σ (a * x.val j * a⁻¹) = σ a * σ (x.val j) * (σ a)⁻¹
  simp only [map_mul,map_inv]

theorem continuous_representedSurfacePostcomp (hσ : Continuous σ) :
    Continuous (representedSurfacePostcomp (g := g) σ) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun j => hσ.comp ((continuous_apply j).comp continuous_subtype_val)

/-- An involutive Cartan automorphism induces an involution on the
conjugation quotient of the actual surface representation space. -/
def representedSurfaceOrbitInvolution (self : Function.Involutive σ) (continuousσ : Continuous σ) :
    MulAction.orbitRel.Quotient H (RepresentedSurface g H) ≃ₜ
      MulAction.orbitRel.Quotient H (RepresentedSurface g H) :=
  orbitInvolution (representedSurfacePostcomp σ) σ (representedSurfacePostcomp_involutive σ self)
    (representedSurfacePostcomp_smul σ) (continuous_representedSurfacePostcomp σ continuousσ)

theorem representedSurfaceOrbitInvolution_involutive
    (self : Function.Involutive σ) (continuousσ : Continuous σ) :
    Function.Involutive (representedSurfaceOrbitInvolution (g := g) σ self continuousσ) :=
  orbitInvolution_involutive (representedSurfacePostcomp σ) σ
    (representedSurfacePostcomp_involutive σ self) (representedSurfacePostcomp_smul σ)
    (continuous_representedSurfacePostcomp σ continuousσ)

@[simp] theorem representedSurfaceOrbitInvolution_representation
    [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]
    (self : Function.Involutive σ) (continuousσ : Continuous σ)
    (ρ : Weil.SurfaceGroup g →* H) :
    representedSurfaceOrbitInvolution σ self continuousσ (orbitMk (G := H) (representedSurfacePoint ρ)) =
      orbitMk (G := H) (representedSurfacePoint (σ.toMonoidHom.comp ρ)) := rfl

section AdjointCartan

variable [StarMul A]

/-- The inverse adjoint on a subgroup preserved by the adjoint operation. -/
def adjointCartan (closedStar : ∀ x : Aˣ, x ∈ H → star x ∈ H) : H ≃* H := by
  let c : H → H := fun x => ⟨(star x.val)⁻¹,H.inv_mem (closedStar x.val x.property)⟩
  have square : Function.Involutive c := by
    intro x
    apply Subtype.ext
    change (star ((star x.val)⁻¹))⁻¹ = x.val
    simp only [star_inv,star_star,inv_inv]
  refine ⟨⟨c,c,square,square⟩,?_⟩
  intro x y
  apply Subtype.ext
  change (star (x.val * y.val))⁻¹ = (star x.val)⁻¹ * (star y.val)⁻¹
  rw [star_mul,mul_inv_rev]

theorem adjointCartan_involutive (closedStar : ∀ x : Aˣ, x ∈ H → star x ∈ H) :
    Function.Involutive (adjointCartan closedStar) := (adjointCartan closedStar).left_inv

variable [ContinuousStar A]

theorem continuous_adjointCartan (closedStar : ∀ x : Aˣ, x ∈ H → star x ∈ H) :
    Continuous (adjointCartan closedStar) := by
  apply Continuous.subtype_mk
  exact (continuous_star.comp continuous_subtype_val).inv

/-- Cartan conjugation of the holonomies descends to the conjugation
orbit quotient. In a matrix algebra the star is the conjugate transpose. -/
def representedSurfaceAdjointCartan (closedStar : ∀ x : Aˣ, x ∈ H → star x ∈ H) :
    MulAction.orbitRel.Quotient H (RepresentedSurface g H) ≃ₜ
      MulAction.orbitRel.Quotient H (RepresentedSurface g H) :=
  representedSurfaceOrbitInvolution (adjointCartan closedStar)
    (adjointCartan_involutive closedStar) (continuous_adjointCartan closedStar)

end AdjointCartan

section Transport

variable [StarRing A] [ContinuousStar A]

/-- The Cartan transform of the coefficient of the framed transport equation. -/
def cartanCoefficient (a : C(Time,A)) : C(Time,A) :=
  ⟨fun t => -star (a t),(continuous_star.comp a.continuous).neg⟩

/-- In a unitary frame, the skew-adjoint coefficient is fixed and the
self-adjoint Higgs contribution changes sign. -/
theorem cartanCoefficient_add (unitary higgs : C(Time,A))
    (hUnitary : ∀ t, star (unitary t) = -unitary t)
    (hHiggs : ∀ t, star (higgs t) = higgs t) :
    cartanCoefficient (unitary + higgs) = unitary - higgs := by
  ext t
  change -star (unitary t + higgs t) = unitary t - higgs t
  rw [star_add,hUnitary,hHiggs,neg_add,neg_neg,sub_eq_add_neg]

variable [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A]

/-- In the right trivialization, the derivative of Cartan conjugation
is minus the adjoint on the Lie algebra. -/
theorem adjointCartan_hasDerivAt
    {a : ℝ → A} {t : ℝ} (u : Aˣ) (hu : a t = u) (v : A)
    (ha : HasDerivAt a (v * (u : A)) t) :
    HasDerivAt (fun s => star (Ring.inverse (a s)))
      ((-star v) * star (↑u⁻¹ : A)) t := by
  let adj := (starL' ℝ (A := A)).toContinuousLinearMap
  have hInv := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [← hu] at hInv
  have h := adj.hasFDerivAt.comp_hasDerivAt t (hInv.comp_hasDerivAt t ha)
  change HasDerivAt (fun s => star (Ring.inverse (a s)))
    (star (-((↑u⁻¹ : A) * (v * ↑u) * ↑u⁻¹))) t at h
  simpa only [mul_assoc,Units.mul_inv, mul_one,star_neg,star_mul,neg_mul] using h

/-- The Cartan transform of a coefficient acts by the inverse adjoint on
parallel transport along the whole framed segment. -/
theorem solution_cartanCoefficient (a : C(Time,A)) (t : Time) :
    solution (cartanCoefficient a) t = star (inverseSolution a t) := by
  let v : C(Time,A) := ⟨fun s => star (inverseSolution a s),
    continuous_star.comp (inverseSolution a).continuous⟩
  have initial : v zeroTime = 1 := by
    change star (Ring.inverse (solution a zeroTime)) = 1
    rw [solution_initial,Ring.inverse_one,star_one]
  have ode (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (extend v) (extend (cartanCoefficient a) s * extend v s) s := by
    let adj := (starL' ℝ (A := A)).toContinuousLinearMap
    have d := adj.hasFDerivAt.comp_hasDerivAt s (inverseSolution_hasDerivAt a hs)
    change HasDerivAt (fun q => star (extend (inverseSolution a) q))
      (star (-(extend (inverseSolution a) s * extend a s))) s at d
    simpa only [extend, v, cartanCoefficient, ContinuousMap.coe_mk,Function.comp_def,star_neg,star_mul,neg_mul] using d
  exact (DFunLike.congr_fun (solution_eq_of_ode (cartanCoefficient a) v initial ode) t).symm

/-- Cartan conjugation is compatible with concatenation of framed segments. -/
theorem pathTransport_cartanCoefficient (pieces : List C(Time,A)) :
    pathTransport (pieces.map cartanCoefficient) = star (Ring.inverse (pathTransport pieces)) := by
  have unit (l : List C(Time,A)) : IsUnit (pathTransport l) := by
    induction l with
    | nil => exact isUnit_one
    | cons a rest h => exact h.mul (isUnit_solution_endTime a)
  induction pieces with
  | nil => simp only [List.map_nil,pathTransport,Ring.inverse_one,star_one]
  | cons a rest h =>
    simp only [List.map_cons,pathTransport,h,solution_cartanCoefficient]
    change star (Ring.inverse (pathTransport rest)) * star (Ring.inverse (solution a endTime)) =
      star (Ring.inverse (pathTransport rest * solution a endTime))
    let u := (unit rest).unit
    let v := (isUnit_solution_endTime a).unit
    have eu : (u : A) = pathTransport rest := (unit rest).unit_spec
    have ev : (v : A) = solution a endTime := (isUnit_solution_endTime a).unit_spec
    rw [← eu,← ev,← Units.val_mul,Ring.inverse_unit,Ring.inverse_unit,Ring.inverse_unit]
    rw [mul_inv_rev,Units.val_mul,star_mul]

/-- A unit-valued lift of the framed endpoint undergoes the corresponding
Cartan automorphism whenever the lift is in the chosen structure group. -/
theorem adjointCartan_transport
    (closedStar : ∀ x : Aˣ, x ∈ H → star x ∈ H)
    (a : C(Time,A)) (u : H) (hu : ((u.val : Aˣ) : A) = solution a endTime) :
    ((((adjointCartan closedStar u).val : Aˣ) : A)) = solution (cartanCoefficient a) endTime := by
  rw [solution_cartanCoefficient]
  change ((↑(star u.val)⁻¹ : A)) = star (Ring.inverse (solution a endTime))
  rw [← hu,Ring.inverse_unit,Units.coe_star_inv]

/-- If the framed generator paths of the two representations are related
by the Cartan transform, their points in the conjugation quotient are
related by the descended Cartan involution. -/
theorem representedSurfaceAdjointCartan_of_framedTransport
    (closedStar : ∀ x : Aˣ, x ∈ H → star x ∈ H)
    (x y : RepresentedSurface g H) (pieces : Fin g × Bool → List C(Time,A))
    (hx : ∀ j, (↑(x.val j).val : A) = pathTransport (pieces j))
    (hy : ∀ j, (↑(y.val j).val : A) = pathTransport ((pieces j).map cartanCoefficient)) :
    representedSurfaceAdjointCartan closedStar (orbitMk (G := H) x) = orbitMk (G := H) y := by
  change orbitMk (G := H) (representedSurfacePostcomp (adjointCartan closedStar) x) =
    orbitMk (G := H) y
  congr 1
  apply Subtype.ext
  funext j
  apply Subtype.ext
  apply Units.ext
  change (↑(star (x.val j).val)⁻¹ : A) = (↑(y.val j).val : A)
  rw [hy,pathTransport_cartanCoefficient,← hx,Ring.inverse_unit,Units.coe_star_inv]

/-- A relative monodromy map intertwines Higgs reflection with Cartan
conjugation if its framed generator coefficients are related by Cartan
conjugation. The base marking stays fixed. -/
theorem relativeMonodromy_higgsReflection
    {S Q M E : Type*} [Group Q] [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E M] {n : WithTop ℕ∞} {solves : M → Prop} [MulAction Q (Subtype solves)]
    {τ : Q ≃* Q} (R : SolutionInvolution (E := E) n solves τ)
    (closedStar : ∀ x : Aˣ, x ∈ H → star x ∈ H)
    (F : MulAction.orbitRel.Quotient Q (Subtype solves) →
      S × MulAction.orbitRel.Quotient H (RepresentedSurface g H))
    (represent : Subtype solves → RepresentedSurface g H)
    (pieces : Subtype solves → Fin g × Bool → List C(Time,A))
    (over : ∀ q, (F (R.onOrbit q)).1 = (F q).1)
    (F_mk : ∀ x, (F (orbitMk (G := Q) x)).2 = orbitMk (G := H) (represent x))
    (before : ∀ x j, (↑((represent x).val j).val : A) = pathTransport (pieces x j))
    (after : ∀ x j, (↑((represent (R.onSolution x)).val j).val : A) =
      pathTransport ((pieces x j).map cartanCoefficient)) :
    ∀ q, F (R.onOrbit q) = ((F q).1,representedSurfaceAdjointCartan closedStar (F q).2) := by
  intro q
  refine Prod.ext (over q) ?_
  induction q using Quotient.inductionOn with
  | _ x =>
    change (F (R.onOrbit (orbitMk (G := Q) x))).2 =
      representedSurfaceAdjointCartan closedStar (F (orbitMk (G := Q) x)).2
    rw [R.onOrbit_mk,F_mk,F_mk]
    exact (representedSurfaceAdjointCartan_of_framedTransport closedStar
      (represent x) (represent (R.onSolution x)) (pieces x) (before x) (after x)).symm

end Transport

/-- The infinitesimal Cartan map is conjugate-linear for the complex
structure on the represented Lie algebra. -/
theorem adjointCartan_infinitesimal_I [StarRing A] [NormedSpace ℂ A]
    [StarModule ℂ A] (v : A) :
    -star (Complex.I • v) = -(Complex.I • (-star v)) := by
  simp only [star_smul,Complex.star_def,Complex.conj_I,neg_smul,smul_neg,neg_neg]

end NonlinearHodge.PaperGeometry.RelativeHolonomy
