import ComplexFiberBundle.Algebra.InvariantTheory.HitchinSurfaceInvariantAlgebra
import Mathlib.RingTheory.Nullstellensatz

/-! # Complex points of a reduced affine quotient -/

noncomputable section

open Set

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

namespace NonlinearHodge.PaperGeometry

/-- The reduced coordinate algebra on an affine set, realized as functions. -/
def polynomialFunctionAlgebra {X V : Type*} (coordinates : X → V → ℂ) :
    Subalgebra ℂ (X → ℂ) :=
  Algebra.adjoin ℂ (range fun v x => coordinates x v)

/-- An ambient coordinate as an element of the reduced coordinate ring. -/
def polynomialCoordinate {X V : Type*} (coordinates : X → V → ℂ) (v : V) :
    polynomialFunctionAlgebra coordinates :=
  ⟨fun x => coordinates x v,Algebra.subset_adjoin (mem_range_self v)⟩

theorem aeval_polynomialCoordinate_surjective {X V : Type*} (coordinates : X → V → ℂ) :
    Function.Surjective (MvPolynomial.aeval (R := ℂ) (polynomialCoordinate coordinates)) :=
  RelativeHolonomy.aeval_functionAlgebraCoordinates_surjective _ _ rfl

/-- Evaluation at an actual point of a set. -/
def functionAlgebraPoint {X : Type*} (A : Subalgebra ℂ (X → ℂ)) (x : X) : A →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ => ℂ) x).comp A.val

/-- A proper ideal in the coordinate ring of a reduced affine set over
the complex numbers has a common zero on that set. -/
theorem exists_functionAlgebraPoint_zero_of_proper_ideal
    {X V : Type*} [Finite V] (coordinates : X → V → ℂ)
    (closed : ∃ equations : Ideal (MvPolynomial V ℂ), range coordinates = MvPolynomial.zeroLocus ℂ equations)
    (J : Ideal (polynomialFunctionAlgebra coordinates)) (proper : J ≠ ⊤) :
    ∃ x, ∀ a ∈ J, functionAlgebraPoint (polynomialFunctionAlgebra coordinates) x a = 0 := by
  let A := polynomialFunctionAlgebra coordinates
  let generators := polynomialCoordinate coordinates
  let e : MvPolynomial V ℂ →ₐ[ℂ] A := MvPolynomial.aeval generators
  have onto : Function.Surjective e := aeval_polynomialCoordinate_surjective coordinates
  have eval (p : MvPolynomial V ℂ) (x : X) : (e p).val x = MvPolynomial.eval (coordinates x) p := by
    exact MvPolynomial.comp_aeval_apply generators (functionAlgebraPoint A x) p
  let K := J.comap e.toRingHom
  have properK : K ≠ ⊤ := by
    intro h
    apply proper
    apply (Ideal.eq_top_iff_one J).mpr
    have one := (Ideal.eq_top_iff_one K).mp h
    change e 1 ∈ J at one
    simpa only [map_one] using one
  obtain ⟨equations,closedEq⟩ := closed
  have leK : equations ≤ K := by
    intro p hp
    change e p ∈ J
    suffices eq : e p = 0 by rw [eq]; exact J.zero_mem
    apply Subtype.ext
    funext x
    rw [eval]
    have inZ : coordinates x ∈ MvPolynomial.zeroLocus ℂ equations := closedEq ▸ mem_range_self x
    exact inZ p hp
  obtain ⟨M,maximal,leM⟩ := Ideal.exists_le_maximal K properK
  obtain ⟨v,maximalEq⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp maximal
  have vanishes (p : MvPolynomial V ℂ) (hp : p ∈ K) : MvPolynomial.eval v p = 0 :=
    (MvPolynomial.mem_vanishingIdeal_singleton_iff v p).mp (maximalEq ▸ leM hp)
  have vIn : v ∈ range coordinates := by
    rw [closedEq]
    exact fun p hp => vanishes p (leK hp)
  obtain ⟨x,rfl⟩ := vIn
  refine ⟨x,fun a ha => ?_⟩
  obtain ⟨p,rfl⟩ := onto a
  exact (eval p x).trans (vanishes p ha)

/-- The algebraic part of a Reynolds operator needed for extending points.
For an invariant ring of a linearly reductive group the classical Reynolds
operator supplies this normalized module projection. -/
structure ReynoldsProjection {A : Type*} [CommRing A] [Algebra ℂ A]
    (B : Subalgebra ℂ A) where
  project : A →ₗ[B] B
  project_one : project 1 = 1

namespace ReynoldsProjection

variable {A : Type*} [CommRing A] [Algebra ℂ A] {B : Subalgebra ℂ A}

theorem project_mul_left (R : ReynoldsProjection B) (b : B) (a : A) :
    R.project (b.val * a) = b * R.project a :=
  R.project.map_smul b a

theorem project_mem_of_mem_idealMap (R : ReynoldsProjection B) (J : Ideal B)
    {a : A} (ha : a ∈ J.map B.val.toRingHom) : R.project a ∈ J := by
  change a ∈ Ideal.span (B.val.toRingHom '' (J : Set B)) at ha
  have h : ∀ c : A, R.project (a*c) ∈ J := by
    refine Submodule.span_induction (p := fun a _ => ∀ c : A, R.project (a*c) ∈ J) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨b,hb,rfl⟩ c
      change R.project (b.val*c) ∈ J
      rw [R.project_mul_left]
      exact Ideal.mul_mem_right _ _ hb
    · intro c
      simpa only [zero_mul,map_zero] using J.zero_mem
    · intro u v _ _ hu hv c
      rw [add_mul,map_add]
      exact J.add_mem (hu c) (hv c)
    · intro c u _ hu v
      change R.project ((c*u)*v) ∈ J
      rw [mul_comm c u, mul_assoc]
      exact hu _
  simpa only [mul_one] using h 1

theorem idealMap_ne_top (R : ReynoldsProjection B) (J : Ideal B) (proper : J ≠ ⊤) :
    J.map B.val.toRingHom ≠ ⊤ := by
  intro h
  apply proper
  apply (Ideal.eq_top_iff_one J).mpr
  simpa only [R.project_one] using
    R.project_mem_of_mem_idealMap J ((Ideal.eq_top_iff_one _).mp h)

end ReynoldsProjection

/-- The affine quotient map on complex points is surjective given a
Reynolds projection. This applies without any trace-generation theorem. -/
theorem surjective_affineQuotientPoint
    {X V : Type*} [Finite V] (coordinates : X → V → ℂ)
    (closed : ∃ equations : Ideal (MvPolynomial V ℂ), range coordinates = MvPolynomial.zeroLocus ℂ equations)
    (B : Subalgebra ℂ (polynomialFunctionAlgebra coordinates)) (R : ReynoldsProjection B) :
    Function.Surjective (fun x => (functionAlgebraPoint (polynomialFunctionAlgebra coordinates) x).comp B.val) := by
  intro φ
  let J := RingHom.ker φ.toRingHom
  have proper : J ≠ ⊤ := by
    intro h
    have one := (Ideal.eq_top_iff_one J).mp h
    change φ 1 = 0 at one
    exact one_ne_zero ((map_one φ).symm.trans one)
  obtain ⟨x,zero⟩ := exists_functionAlgebraPoint_zero_of_proper_ideal coordinates closed
    (J.map B.val.toRingHom) (R.idealMap_ne_top J proper)
  refine ⟨x,AlgHom.ext fun b => ?_⟩
  let c := algebraMap ℂ B (φ b)
  have member : b - c ∈ J := by
    change φ (b - algebraMap ℂ B (φ b)) = 0
    rw [map_sub,AlgHom.commutes]
    exact sub_self _
  have h := zero _ (Ideal.mem_map_of_mem B.val.toRingHom member)
  change ((functionAlgebraPoint (polynomialFunctionAlgebra coordinates) x).comp B.val) (b-c) = 0 at h
  rw [map_sub,show ((functionAlgebraPoint (polynomialFunctionAlgebra coordinates) x).comp B.val) c =
    φ b from AlgHom.commutes _ _,sub_eq_zero] at h
  exact h

section ClosedOrbits

variable {X V G : Type*} [Group G] [MulAction G X]
variable (coordinates : X → V → ℂ)

local notation "A" => polynomialFunctionAlgebra coordinates

/-- The invariant subalgebra of the reduced coordinate ring. -/
def invariantPolynomialFunctions : Subalgebra ℂ A :=
  (RelativeHolonomy.invariantFunctionAlgebra (fun (g : G) (x : X) => g • x)).comap (A).val

local notation "B" => invariantPolynomialFunctions (G := G) coordinates

/-- The complex point of the invariant spectrum determined by a point of the affine set. -/
def invariantQuotientPoint (x : X) : B →ₐ[ℂ] ℂ :=
  (functionAlgebraPoint A x).comp (B).val

theorem invariantQuotientPoint_smul (g : G) (x : X) :
    invariantQuotientPoint (G := G) coordinates (g • x) = invariantQuotientPoint (G := G) coordinates x :=
  AlgHom.ext fun b => b.property g x

/-- A subset of the affine set is Zariski closed when cut out by regular functions. -/
def IsAffineClosed (Y : Set X) : Prop :=
  ∃ J : Ideal A, Y = {x | ∀ a ∈ J, functionAlgebraPoint A x a = 0}

/-- Vanishing ideal in the reduced coordinate ring. -/
def affineSubsetIdeal (Y : Set X) : Ideal A :=
  ⨅ (x : Y), RingHom.ker (functionAlgebraPoint A x.val).toRingHom

theorem mem_affineSubsetIdeal_iff (Y : Set X) (a : A) :
    a ∈ affineSubsetIdeal coordinates Y ↔ ∀ x ∈ Y, functionAlgebraPoint A x a = 0 := by
  rw [affineSubsetIdeal, Submodule.mem_iInf]
  exact ⟨fun h x hx => h ⟨x,hx⟩,fun h x => h x.val x.property⟩

theorem mem_affineClosed_of_eval_zero {Y : Set X} (closed : IsAffineClosed coordinates Y)
    {x : X} (vanishes : ∀ a ∈ affineSubsetIdeal coordinates Y, functionAlgebraPoint A x a = 0) :
    x ∈ Y := by
  obtain ⟨J,eq⟩ := closed
  rw [eq]
  intro a ha
  apply vanishes a
  exact (mem_affineSubsetIdeal_iff coordinates Y a).mpr fun y hy => (eq ▸ hy) a ha

/-- Reynolds projection for an algebraic action of a linearly reductive group.
Here its equivariance is used through preservation of vanishing ideals of
invariant closed subsets. These are the external invariant-theory inputs. -/
structure AffineReynoldsProjection extends ReynoldsProjection B where
  map_vanishingIdeal : ∀ Y : Set X, IsAffineClosed coordinates Y →
    (∀ (g : G) x, x ∈ Y → g • x ∈ Y) →
    ∀ a ∈ affineSubsetIdeal coordinates Y,
      (project a).val ∈ affineSubsetIdeal coordinates Y

variable [Finite V]
variable (closed : ∃ equations : Ideal (MvPolynomial V ℂ), range coordinates = MvPolynomial.zeroLocus ℂ equations)

include closed in
/-- The invariant quotient separates disjoint invariant closed sets. -/
theorem exists_invariant_separating_disjoint_affineClosed
    (R : AffineReynoldsProjection (G := G) coordinates) {Y Z : Set X} (disjoint : Disjoint Y Z)
    (closedY : IsAffineClosed coordinates Y) (closedZ : IsAffineClosed coordinates Z)
    (stableY : ∀ (g : G) x, x ∈ Y → g • x ∈ Y) (stableZ : ∀ (g : G) x, x ∈ Z → g • x ∈ Z) :
    ∃ b : B, (∀ x ∈ Y, invariantQuotientPoint (G := G) coordinates x b = 0) ∧
      (∀ x ∈ Z, invariantQuotientPoint (G := G) coordinates x b = 1) := by
  classical
  let I := affineSubsetIdeal coordinates Y
  let J := affineSubsetIdeal coordinates Z
  have ideals : I ⊔ J = ⊤ := by
    by_contra proper
    obtain ⟨x,hx⟩ := exists_functionAlgebraPoint_zero_of_proper_ideal coordinates closed (I ⊔ J) proper
    exact Set.disjoint_left.mp disjoint
      (mem_affineClosed_of_eval_zero coordinates closedY (fun a ha => hx a ((show I ≤ I ⊔ J from le_sup_left) ha)))
      (mem_affineClosed_of_eval_zero coordinates closedZ (fun a ha => hx a ((show J ≤ I ⊔ J from le_sup_right) ha)))
  obtain ⟨a,ha,c,hc,sum⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp ideals)
  have zeroY := (mem_affineSubsetIdeal_iff coordinates Y _).mp (R.map_vanishingIdeal Y closedY stableY a ha)
  have zeroZ := (mem_affineSubsetIdeal_iff coordinates Z _).mp (R.map_vanishingIdeal Z closedZ stableZ c hc)
  have sumR : R.project a + R.project c = 1 := by
    rw [← map_add,sum,R.project_one]
  refine ⟨R.project a,zeroY,fun x hx => ?_⟩
  have eq := congrArg (fun b => invariantQuotientPoint (G := G) coordinates x b) sumR
  simpa only [map_add,show invariantQuotientPoint (G := G) coordinates x (R.project c) = 0
    from zeroZ x hx,add_zero,map_one] using eq

include closed in
/-- Conjugacy orbits that are Zariski closed are distinguished by
evaluation of the invariant algebra. -/
theorem invariantQuotientPoint_eq_iff_mem_orbit_of_closed
    (R : AffineReynoldsProjection (G := G) coordinates) {x y : X}
    (closedX : IsAffineClosed coordinates (MulAction.orbit G x))
    (closedY : IsAffineClosed coordinates (MulAction.orbit G y)) :
    invariantQuotientPoint (G := G) coordinates x = invariantQuotientPoint (G := G) coordinates y ↔
      x ∈ MulAction.orbit G y := by
  constructor
  · intro eq
    by_contra different
    have disjoint : Disjoint (MulAction.orbit G x) (MulAction.orbit G y) := by
      apply Set.disjoint_left.mpr
      rintro z ⟨g,hg⟩ ⟨h,hh⟩
      change g • x = z at hg
      change h • y = z at hh
      exact different ⟨g⁻¹ * h,by change (g⁻¹ * h) • y = x; rw [mul_smul,hh,← hg,inv_smul_smul]⟩
    have stable (z : X) (g : G) (w : X) (hw : w ∈ MulAction.orbit G z) :
        g • w ∈ MulAction.orbit G z := by
      obtain ⟨h,rfl⟩ := hw
      exact ⟨g*h,mul_smul _ _ _⟩
    obtain ⟨b,hx,hy⟩ := exists_invariant_separating_disjoint_affineClosed coordinates closed R
      disjoint closedX closedY (stable x) (stable y)
    have xZero := hx x (MulAction.mem_orbit_self x)
    have yOne := hy y (MulAction.mem_orbit_self y)
    exact zero_ne_one (xZero.symm.trans ((DFunLike.congr_fun eq b).trans yOne))
  · rintro ⟨g,rfl⟩
    exact invariantQuotientPoint_smul coordinates g y

end ClosedOrbits

end NonlinearHodge.PaperGeometry