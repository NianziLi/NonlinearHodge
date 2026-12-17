import ComplexFiberBundle.Algebra.InvariantTheory.AffineGITOrbits
import ComplexFiberBundle.Algebra.InvariantTheory.HitchinSurfaceGITTopology
import ComplexFiberBundle.Algebra.LieGroups.BettiCartanInvolution
import Mathlib.Topology.Instances.Matrix

/-! # Antiregular involutions on reduced affine quotients -/

noncomputable section

open Set

set_option synthInstance.maxHeartbeats 250000

namespace NonlinearHodge.PaperGeometry

variable {X V : Type*} (coordinates : X → V → ℂ) (r : X → X)

local notation "A" => polynomialFunctionAlgebra coordinates

/-- It suffices to test antiregularity on the ambient generators. -/
theorem conjugatePullback_mem_polynomialFunctionAlgebra
    (regular : ∀ v, (fun x => star (coordinates (r x) v)) ∈ A)
    {a : X → ℂ} (ha : a ∈ A) :
    (fun x => star (a (r x))) ∈ A := by
  induction ha using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨v,rfl⟩ := h
    exact regular v
  | algebraMap c =>
    change algebraMap ℂ (X → ℂ) (star c) ∈ A
    exact Subalgebra.algebraMap_mem (polynomialFunctionAlgebra coordinates) _
  | add a b _ _ ha hb => simpa only [Pi.add_apply,star_add] using! add_mem ha hb
  | mul a b _ _ ha hb => simpa only [Pi.mul_apply,star_mul',mul_comm] using! mul_mem ha hb

variable {G : Type*} [Group G] [MulAction G X]
variable (σ : G ≃* G) (self : Function.Involutive r)
  (equivariance : ∀ g x, r (g • x) = σ g • r x)
  (regular : ∀ v : V, (fun x : X => star (coordinates (r x) v)) ∈ polynomialFunctionAlgebra coordinates)

local notation "B" => invariantPolynomialFunctions (G := G) coordinates

private def invariantConjugatePullbackFun (a : B) : B := by
  let v : X → ℂ := a.val.val
  have hv : v ∈ A := a.val.property
  have hw := @conjugatePullback_mem_polynomialFunctionAlgebra X V coordinates r regular v hv
  let b : A := ⟨_,hw⟩
  have ha (g : G) (x : X) : v (g • x) = v x := a.property g x
  have hb (g : G) (x : X) : b.val (g • x) = b.val x := by
    change star (v (r (g • x))) = star (v (r x))
    rw [equivariance g x,ha]
  have h : b ∈ B := hb
  exact ⟨b,h⟩

/-- Complex conjugation of pullback along an antiregular involution
preserves invariant regular functions and reverses complex scalars. -/
def invariantConjugatePullback : B ≃+* B := by
  let pull := invariantConjugatePullbackFun coordinates r σ equivariance regular
  have inv : Function.Involutive pull := by
    intro a
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change star (star (a.val.val (r (r x)))) = a.val.val x
    rw [self,star_star]
  refine ⟨⟨pull,pull,inv,inv⟩,?_,?_⟩
  · intro a b
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change star (a.val.val (r x) * b.val.val (r x)) = star (a.val.val (r x)) * star (b.val.val (r x))
    exact star_mul' _ _
  · intro a b
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact star_add _ _

/-- The involution on complex points of the invariant quotient. Both
the invariant function and its resulting value undergo conjugation. -/
def invariantPointConjugation : (B →ₐ[ℂ] ℂ) ≃ (B →ₐ[ℂ] ℂ) := by
  let pull := invariantConjugatePullback coordinates r σ self equivariance regular
  let reflect : (B →ₐ[ℂ] ℂ) → (B →ₐ[ℂ] ℂ) := fun φ =>
    { ((starRingEnd ℂ).comp (φ.toRingHom.comp pull.toRingHom)) with
      commutes' := fun c => by
        have scalar : pull (algebraMap ℂ B c) = algebraMap ℂ B (star c) := rfl
        change star (φ (pull (algebraMap ℂ B c))) = algebraMap ℂ ℂ c
        rw [scalar,φ.commutes]
        exact star_star c }
  have inv : Function.Involutive reflect := by
    intro φ
    apply AlgHom.ext
    intro a
    change star (star (φ (pull (pull a)))) = φ a
    rw [star_star]
    exact congrArg (fun b : B => φ b) (pull.left_inv a)
  exact ⟨reflect,reflect,inv,inv⟩

include regular in
/-- Pullback by an antiregular map preserves affine closed subsets. -/
theorem IsAffineClosed.preimage_antiregular
    {Z : Set X} (closed : IsAffineClosed coordinates Z) :
    IsAffineClosed coordinates (r ⁻¹' Z) := by
  obtain ⟨J,equations⟩ := closed
  let transformed (a : J) : A := ⟨fun x => star (a.val.val (r x)),
    conjugatePullback_mem_polynomialFunctionAlgebra coordinates r regular (a := a.val.val) a.val.property⟩
  refine ⟨Ideal.span (range transformed),?_⟩
  ext x
  change r x ∈ Z ↔ ∀ a ∈ Ideal.span (range transformed), functionAlgebraPoint A x a = 0
  rw [equations]
  constructor
  · intro h
    have vanish : Ideal.span (range transformed) ≤ RingHom.ker (functionAlgebraPoint A x).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨a,rfl⟩
      have zero : a.val.val (r x) = 0 := h a.val a.property
      change star (a.val.val (r x)) = 0
      rw [zero,star_zero]
    exact fun a ha => vanish ha
  · intro h a ha
    have value := h (transformed ⟨a,ha⟩) (Ideal.subset_span (mem_range_self (f := transformed) (⟨a,ha⟩ : J)))
    change star (a.val (r x)) = 0 at value
    exact star_injective (value.trans (star_zero ℂ).symm)

include σ self equivariance regular in
/-- An equivariant antiregular involution preserves the set of
representatives with closed orbits. -/
theorem isAffineClosed_orbit_antiregular {x : X}
    (closed : IsAffineClosed coordinates (MulAction.orbit G x)) :
    IsAffineClosed coordinates (MulAction.orbit G (r x)) := by
  have eq : r ⁻¹' MulAction.orbit G x = MulAction.orbit G (r x) := by
    ext y
    change r y ∈ MulAction.orbit G x ↔ y ∈ MulAction.orbit G (r x)
    constructor
    · intro h
      obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp h
      exact MulAction.mem_orbit_iff.mpr ⟨σ g,by rw [← equivariance g x,hg,self y]⟩
    · intro h
      obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp h
      exact MulAction.mem_orbit_iff.mpr ⟨σ g,by rw [← self x,← equivariance g (r x),hg]⟩
  rw [← eq]
  exact IsAffineClosed.preimage_antiregular coordinates r regular closed

/-- The involution on the invariant spectrum agrees with the
involution on each represented orbit. -/
theorem invariantPointConjugation_evaluation (x : X) :
    invariantPointConjugation coordinates r σ self equivariance regular
        (invariantQuotientPoint (G := G) coordinates x) =
      invariantQuotientPoint (G := G) coordinates (r x) := by
  apply AlgHom.ext
  intro a
  change star (star (a.val.val (r x))) = a.val.val (r x)
  exact star_star _

/-- Cartan conjugation is continuous in the topology of invariant
point evaluations. -/
theorem continuous_invariantPointConjugation :
    @Continuous _ _ (complexAlgebraPointTopology B) (complexAlgebraPointTopology B)
      (invariantPointConjugation coordinates r σ self equivariance regular) := by
  letI := complexAlgebraPointTopology B
  apply (isInducing_complexAlgebraPointCoe B).continuous_iff.mpr
  apply continuous_pi
  intro a
  exact continuous_star.comp (continuous_complexAlgebraPointEval
    (invariantConjugatePullback coordinates r σ self equivariance regular a))

/-- Every finite algebraic presentation gives antiholomorphic
coordinates for the induced involution, including at singular points. -/
theorem invariantPointConjugation_analyticCoordinates {J : Type*} [Fintype J]
    (generators : J → B)
    (generates : Function.Surjective (MvPolynomial.aeval (R := ℂ) generators)) :
    ∃ F : (J → ℂ) → J → ℂ, AnalyticOnNhd ℂ F univ ∧
      ∀ (φ : B →ₐ[ℂ] ℂ) j,
        star (invariantPointConjugation coordinates r σ self equivariance regular φ (generators j)) =
          F (fun i => φ (generators i)) j := by
  let pull := invariantConjugatePullback coordinates r σ self equivariance regular
  choose poly hp using fun j => generates (pull (generators j))
  refine ⟨fun v j => MvPolynomial.aeval v (poly j),?_,?_⟩
  · intro v _
    apply analyticAt_pi_iff.mpr
    intro j
    exact AnalyticAt.aeval_mvPolynomial
      (fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : J => ℂ) i).analyticAt v) (poly j)
  · intro φ j
    change star (star (φ (pull (generators j)))) = MvPolynomial.aeval (fun i => φ (generators i)) (poly j)
    rw [star_star,← hp j]
    exact MvPolynomial.comp_aeval_apply generators φ (poly j)

variable [TopologicalSpace X]

/-- On the actual orbit quotient the antiregular point involution
intertwines the quotient topology map and the spectrum evaluation. -/
theorem invariantPointConjugation_orbit (continuousR : Continuous r)
    (q : MulAction.orbitRel.Quotient G X) :
    invariantPointConjugation coordinates r σ self equivariance regular
        (affineOrbitQuotientPoint coordinates q) =
      affineOrbitQuotientPoint coordinates (HitchinSlice.orbitInvolution r σ self equivariance continuousR q) := by
  induction q using Quotient.inductionOn with
  | _ x => exact invariantPointConjugation_evaluation coordinates r σ self equivariance regular x

include regular in
/-- The orbit involution restricts to the closed-orbit locus used in
the invariant-theoretic quotient. -/
theorem orbitInvolution_mem_closedAffineOrbitClasses (continuousR : Continuous r)
    {q : MulAction.orbitRel.Quotient G X}
    (hq : q ∈ closedAffineOrbitClasses (G := G) coordinates) :
    HitchinSlice.orbitInvolution r σ self equivariance continuousR q ∈
      closedAffineOrbitClasses (G := G) coordinates := by
  obtain ⟨x,hx,rfl⟩ := hq
  exact ⟨r x,isAffineClosed_orbit_antiregular coordinates r σ self equivariance regular hx,rfl⟩

namespace RelativeHolonomy

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ℕ}
  {H : Subgroup (Matrix ι ι ℂ)ˣ}

local notation "Mat" => Matrix ι ι ℂ
local instance instContinuousStarMatrixComplex_paperGeometry : @ContinuousStar Mat (inferInstance : PseudoMetricSpace Mat).toUniformSpace.toTopologicalSpace
    (inferInstance : StarMul Mat).toStar :=
  ⟨(continuous_id : Continuous (id : Mat → Mat)).matrix_conjTranspose⟩
local notation "Gen" => Fin g × Bool
local notation "Rep" => RepresentedSurface g H
local notation "Orbit" => MulAction.orbitRel.Quotient H Rep
local notation "Index" => Bool × Gen × ι × ι

variable (H g) in
/-- The affine coordinates of a matrix representation include the
matrix and inverse matrix entries of each generator. -/
def representedSurface_matrixAffineCoordinates (x : Rep) : Index → ℂ
  | (false,j,a,b) => ((x.val j).val : Mat) a b
  | (true,j,a,b) => (↑(x.val j).val⁻¹ : Mat) a b

local notation "coord" => representedSurface_matrixAffineCoordinates g H

theorem representedSurface_cartan_antiregular
    (closedStar : ∀ u : Matˣ, u ∈ H → star u ∈ H) (i : Index) :
    (fun x : Rep => star (coord (representedSurfacePostcomp (adjointCartan closedStar) x) i)) ∈
      polynomialFunctionAlgebra coord := by
  obtain ⟨flag,j,a,b⟩ := i
  have eq :
      (fun x : Rep => star (coord (representedSurfacePostcomp (adjointCartan closedStar) x) (flag,j,a,b))) =
        fun x : Rep => coord x (!flag,j,b,a) := by
    funext x
    cases flag
    · change star ((↑(star (x.val j).val)⁻¹ : Mat) a b) = (↑(x.val j).val⁻¹ : Mat) b a
      rw [Units.coe_star_inv,Matrix.star_apply,star_star]
    · change star ((↑((star (x.val j).val)⁻¹)⁻¹ : Mat) a b) = ((x.val j).val : Mat) b a
      rw [inv_inv,Units.coe_star,Matrix.star_apply,star_star]
  rw [eq]
  exact (polynomialCoordinate coord (!flag,j,b,a)).property

local notation "B_G" => invariantPolynomialFunctions (G := H) coord

/-- Cartan acts on the invariant algebra points of any adjoint-stable
matrix structure group. The coordinate calculation uses both a generator
and its inverse. -/
def representedSurfaceInvariantCartan
    (closedStar : ∀ u : Matˣ, u ∈ H → star u ∈ H) :
    (B_G →ₐ[ℂ] ℂ) ≃ (B_G →ₐ[ℂ] ℂ) :=
  invariantPointConjugation coord _ _
    (representedSurfacePostcomp_involutive _ (adjointCartan_involutive closedStar))
    (representedSurfacePostcomp_smul _) (representedSurface_cartan_antiregular closedStar)

theorem representedSurfaceInvariantCartan_orbit
    (closedStar : ∀ u : Matˣ, u ∈ H → star u ∈ H) (q : Orbit) :
    representedSurfaceInvariantCartan closedStar (affineOrbitQuotientPoint coord q) =
      affineOrbitQuotientPoint coord (representedSurfaceAdjointCartan closedStar q) :=
  invariantPointConjugation_orbit coord _ _ _ _ _
    (continuous_representedSurfacePostcomp _ (continuous_adjointCartan closedStar)) q

/-- In any finite invariant presentation of the matrix surface
quotient, the Cartan involution has an antiholomorphic expression. -/
theorem representedSurfaceInvariantCartan_analyticCoordinates
    (closedStar : ∀ u : Matˣ, u ∈ H → star u ∈ H)
    {J : Type*} [Fintype J] (generators : J → B_G)
    (generates : Function.Surjective (MvPolynomial.aeval (R := ℂ) generators)) :
    ∃ F : (J → ℂ) → J → ℂ, AnalyticOnNhd ℂ F univ ∧
      ∀ (φ : B_G →ₐ[ℂ] ℂ) j,
        star (representedSurfaceInvariantCartan closedStar φ (generators j)) =
          F (fun i => φ (generators i)) j :=
  invariantPointConjugation_analyticCoordinates coord _ _
    (representedSurfacePostcomp_involutive _ (adjointCartan_involutive closedStar))
    (representedSurfacePostcomp_smul _) (representedSurface_cartan_antiregular closedStar)
    generators generates

end RelativeHolonomy

end NonlinearHodge.PaperGeometry
