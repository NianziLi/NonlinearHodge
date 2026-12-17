import ComplexFiberBundle.Algebra.InvariantTheory.AffineGITPoints
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Noetherian.Basic

/-! # Orbit closures and complex points of an affine quotient -/

noncomputable section

open Set

namespace NonlinearHodge.PaperGeometry

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X V : Type*} (coordinates : X → V → ℂ)

local notation "A" => polynomialFunctionAlgebra coordinates

/-- Zariski closure inside the reduced affine set. -/
def affineClosure (Y : Set X) : Set X :=
  {x | ∀ a ∈ affineSubsetIdeal coordinates Y, functionAlgebraPoint A x a = 0}

theorem subset_affineClosure (Y : Set X) : Y ⊆ affineClosure coordinates Y :=
  fun x hx a ha => (mem_affineSubsetIdeal_iff coordinates Y a).mp ha x hx

theorem isAffineClosed_affineClosure (Y : Set X) : IsAffineClosed coordinates (affineClosure coordinates Y) :=
  ⟨affineSubsetIdeal coordinates Y,rfl⟩

theorem affineClosure_subset_of_isAffineClosed {Y Z : Set X}
    (subset : Y ⊆ Z) (closed : IsAffineClosed coordinates Z) :
    affineClosure coordinates Y ⊆ Z := by
  intro x hx
  apply mem_affineClosed_of_eval_zero coordinates closed
  intro a ha
  exact hx a ((mem_affineSubsetIdeal_iff coordinates Y a).mpr fun y hy =>
    (mem_affineSubsetIdeal_iff coordinates Z a).mp ha y (subset hy))

theorem affineClosure_mono {Y Z : Set X} (subset : Y ⊆ Z) :
    affineClosure coordinates Y ⊆ affineClosure coordinates Z :=
  affineClosure_subset_of_isAffineClosed coordinates
    (subset.trans (subset_affineClosure coordinates Z)) (isAffineClosed_affineClosure coordinates Z)

theorem affineClosure_eq_of_isAffineClosed {Y : Set X} (closed : IsAffineClosed coordinates Y) :
    affineClosure coordinates Y = Y :=
  (affineClosure_subset_of_isAffineClosed coordinates (subset_refl Y) closed).antisymm
    (subset_affineClosure coordinates Y)

theorem affineSubsetIdeal_anti {Y Z : Set X} (subset : Y ⊆ Z) :
    affineSubsetIdeal coordinates Z ≤ affineSubsetIdeal coordinates Y := by
  intro a ha
  exact (mem_affineSubsetIdeal_iff coordinates Y a).mpr fun x hx =>
    (mem_affineSubsetIdeal_iff coordinates Z a).mp ha x (subset hx)

theorem eq_of_affineSubsetIdeal_eq_of_closed {Y Z : Set X}
    (closedY : IsAffineClosed coordinates Y) (closedZ : IsAffineClosed coordinates Z)
    (eq : affineSubsetIdeal coordinates Y = affineSubsetIdeal coordinates Z) : Y = Z := by
  rw [← affineClosure_eq_of_isAffineClosed coordinates closedY,← affineClosure_eq_of_isAffineClosed coordinates closedZ]
  unfold affineClosure
  rw [eq]

section Action

variable {G : Type*} [Group G] [MulAction G X]

/-- Each group element acts by a regular self-map of the affine set. -/
def RegularAffineAction : Prop :=
  ∀ (g : G) (a : A), ∃ b : A, ∀ x, b.val x = a.val (g • x)

/-- Polynomial pullbacks of the coordinate generators make the action regular. -/
theorem regularAffineAction_of_coordinates
    (regular : ∀ (g : G) v, (fun x => coordinates (g • x) v) ∈ A) :
    RegularAffineAction (G := G) coordinates := by
  intro g a
  let pull := RelativeHolonomy.functionPullback (fun x : X => g • x)
  have mapLe : (A).map pull ≤ A := by
    change (Algebra.adjoin ℂ (range fun v x => coordinates x v)).map pull ≤ A
    rw [AlgHom.map_adjoin,← range_comp]
    apply Algebra.adjoin_le
    rintro _ ⟨v,rfl⟩
    exact regular g v
  exact ⟨⟨pull a.val,mapLe ⟨a.val,a.property,rfl⟩⟩,fun _ => rfl⟩

/-- An algebraic-group orbit is relatively open in its Zariski closure.
This is the local closedness input, e.g. Milne, Algebraic Geometry,
Proposition 10.6(a). -/
def AffineOrbitsLocallyClosed : Prop :=
  ∀ x : X, IsAffineClosed coordinates (affineClosure coordinates (MulAction.orbit G x) \ MulAction.orbit G x)

theorem smul_mem_affineClosure_of_invariant
    (regular : RegularAffineAction (G := G) coordinates) {Y : Set X}
    (invariant : ∀ (g : G) x, x ∈ Y → g • x ∈ Y)
    (g : G) {x : X} (hx : x ∈ affineClosure coordinates Y) :
    g • x ∈ affineClosure coordinates Y := by
  intro a ha
  obtain ⟨b,hb⟩ := regular g a
  have bVanishing : b ∈ affineSubsetIdeal coordinates Y := by
    apply (mem_affineSubsetIdeal_iff coordinates Y b).mpr
    intro y hy
    change b.val y = 0
    rw [hb y]
    exact (mem_affineSubsetIdeal_iff coordinates Y a).mp ha _ (invariant g y hy)
  change a.val (g • x) = 0
  rw [← hb]
  exact hx b bVanishing

variable [Finite V]

set_option maxHeartbeats 2500000 in
/-- Every nonempty invariant closed subset contains a closed orbit. The
only orbit-theoretic input is local closedness, and the descending-chain
argument uses the Hilbert basis theorem for the coordinate ring. -/
theorem exists_closedOrbit_in_affineClosed
    (regular : RegularAffineAction (G := G) coordinates)
    (locallyClosed : AffineOrbitsLocallyClosed (G := G) coordinates)
    {Y : Set X} (nonempty : Y.Nonempty) (closed : IsAffineClosed coordinates Y)
    (invariant : ∀ (g : G) x, x ∈ Y → g • x ∈ Y) :
    ∃ x ∈ Y, IsAffineClosed coordinates (MulAction.orbit G x) := by
  classical
  letI : Algebra.FiniteType ℂ (A) :=
    Algebra.FiniteType.of_surjective _ (aeval_polynomialCoordinate_surjective coordinates)
  letI : IsNoetherianRing (A) := Algebra.FiniteType.isNoetherianRing ℂ (A)
  let candidates : Set (Set X) := {Z | Z ⊆ Y ∧ Z.Nonempty ∧ IsAffineClosed coordinates Z ∧
    ∀ (g : G) x, x ∈ Z → g • x ∈ Z}
  have seed : Y ∈ candidates := ⟨subset_rfl,nonempty,closed,invariant⟩
  obtain ⟨_,⟨W,hW,rfl⟩,maximal⟩ :=
    (wellFounded_gt (α := Ideal (A))).has_min (affineSubsetIdeal coordinates '' candidates)
      ⟨affineSubsetIdeal coordinates Y,mem_image_of_mem _ seed⟩
  have minimal {Z : Set X} (hZ : Z ∈ candidates) (sub : Z ⊆ W) : Z = W := by
    have le := affineSubsetIdeal_anti coordinates sub
    have notLt := maximal _ (mem_image_of_mem _ hZ)
    have eq : affineSubsetIdeal coordinates W = affineSubsetIdeal coordinates Z :=
      eq_of_le_of_not_lt le notLt
    exact eq_of_affineSubsetIdeal_eq_of_closed coordinates hZ.2.2.1 hW.2.2.1 eq.symm
  obtain ⟨x,hx⟩ := hW.2.1
  let O := MulAction.orbit G x
  have inO : x ∈ O := MulAction.mem_orbit_self x
  have Osub : O ⊆ W := by
    rintro _ ⟨g,rfl⟩
    exact hW.2.2.2 g x hx
  let C := affineClosure coordinates O
  have closedC : IsAffineClosed coordinates C := isAffineClosed_affineClosure coordinates O
  have stableC (g : G) (y : X) (hy : y ∈ C) : g • y ∈ C :=
    smul_mem_affineClosure_of_invariant coordinates regular (fun g _ hy =>
      MulAction.mem_orbit_of_mem_orbit g hy) g hy
  have Csub : C ⊆ W := affineClosure_subset_of_isAffineClosed coordinates Osub hW.2.2.1
  have boundaryClosed : IsAffineClosed coordinates (C \ O) := locallyClosed x
  have boundaryStable (g : G) (y : X) (hy : y ∈ C \ O) : g • y ∈ C \ O := by
    refine ⟨stableC g y hy.1,fun h => ?_⟩
    have h' := MulAction.mem_orbit_of_mem_orbit g⁻¹ h
    rw [inv_smul_smul] at h'
    exact hy.2 h'
  have noBoundary : ¬ (C \ O).Nonempty := by
    intro ne
    have sub : C \ O ⊆ W := fun _ h => Csub h.1
    have eq := minimal ⟨sub.trans hW.1,ne,boundaryClosed,boundaryStable⟩ sub
    exact (show x ∈ C \ O from eq ▸ hx).2 inO
  have eq : C = O := by
    apply Subset.antisymm _ (subset_affineClosure coordinates O)
    intro y hy
    by_contra outside
    exact noBoundary ⟨y,hy,outside⟩
  refine ⟨x,hW.1 hx,?_⟩
  change IsAffineClosed coordinates O
  rw [← eq]
  exact closedC

local notation "B" => invariantPolynomialFunctions (G := G) coordinates

omit [Finite V] in
/-- An invariant quotient point is constant on the entire Zariski orbit closure. -/
theorem invariantQuotientPoint_eq_of_mem_affineOrbitClosure {x y : X}
    (hy : y ∈ affineClosure coordinates (MulAction.orbit G x)) :
    invariantQuotientPoint (G := G) coordinates y = invariantQuotientPoint (G := G) coordinates x := by
  apply AlgHom.ext
  intro b
  let c := invariantQuotientPoint (G := G) coordinates x b
  let a := b.val - algebraMap ℂ (A) c
  have eq (t : X) : functionAlgebraPoint A t a =
      invariantQuotientPoint (G := G) coordinates t b - c := by
    change functionAlgebraPoint A t (b.val - algebraMap ℂ (A) c) = _
    rw [map_sub,AlgHom.commutes]
    rfl
  have av : a ∈ affineSubsetIdeal coordinates (MulAction.orbit G x) := by
    apply (mem_affineSubsetIdeal_iff coordinates _ a).mpr
    rintro _ ⟨g,rfl⟩
    rw [eq,invariantQuotientPoint_smul]
    exact sub_self c
  have vanishes := hy a av
  rw [eq] at vanishes
  exact sub_eq_zero.mp vanishes

variable (closed : ∃ equations : Ideal (MvPolynomial V ℂ), range coordinates = MvPolynomial.zeroLocus ℂ equations)

include closed in
/-- Two complex points of the affine set evaluate to the same point of
the invariant spectrum precisely when their orbit closures intersect. -/
theorem invariantQuotientPoint_eq_iff_affineOrbitClosures_intersect
    (regular : RegularAffineAction (G := G) coordinates)
    (R : AffineReynoldsProjection (G := G) coordinates) (x y : X) :
    invariantQuotientPoint (G := G) coordinates x = invariantQuotientPoint (G := G) coordinates y ↔
      (affineClosure coordinates (MulAction.orbit G x) ∩
        affineClosure coordinates (MulAction.orbit G y)).Nonempty := by
  constructor
  · intro eq
    by_contra disjoint
    have stable (t : X) (g : G) (s : X)
        (h : s ∈ affineClosure coordinates (MulAction.orbit G t)) :
        g • s ∈ affineClosure coordinates (MulAction.orbit G t) :=
      smul_mem_affineClosure_of_invariant coordinates regular (fun g _ h =>
        MulAction.mem_orbit_of_mem_orbit g h) g h
    obtain ⟨b,bx,byy⟩ := exists_invariant_separating_disjoint_affineClosed coordinates closed R
      (Set.disjoint_left.mpr fun z zx zy => disjoint ⟨z,zx,zy⟩)
      (isAffineClosed_affineClosure coordinates _) (isAffineClosed_affineClosure coordinates _)
      (stable x) (stable y)
    have hx := bx x (subset_affineClosure coordinates _ (MulAction.mem_orbit_self x))
    have hy := byy y (subset_affineClosure coordinates _ (MulAction.mem_orbit_self y))
    exact zero_ne_one (hx.symm.trans ((DFunLike.congr_fun eq b).trans hy))
  · rintro ⟨z,zx,zy⟩
    exact (invariantQuotientPoint_eq_of_mem_affineOrbitClosure coordinates zx).symm.trans
      (invariantQuotientPoint_eq_of_mem_affineOrbitClosure coordinates zy)

include closed in
/-- A complex point of the affine invariant spectrum has exactly one
closed orbit in its fiber, given the two classical invariant-theory inputs. -/
theorem exists_closedOrbit_in_invariantQuotientPoint_fiber
    (regular : RegularAffineAction (G := G) coordinates)
    (locallyClosed : AffineOrbitsLocallyClosed (G := G) coordinates)
    (R : AffineReynoldsProjection (G := G) coordinates) (φ : B →ₐ[ℂ] ℂ) :
    ∃ x : X, IsAffineClosed coordinates (MulAction.orbit G x) ∧
      invariantQuotientPoint (G := G) coordinates x = φ ∧
      ∀ y : X, IsAffineClosed coordinates (MulAction.orbit G y) →
        invariantQuotientPoint (G := G) coordinates y = φ → y ∈ MulAction.orbit G x := by
  obtain ⟨u,hu⟩ := surjective_affineQuotientPoint coordinates closed (B) R.toReynoldsProjection φ
  let O := MulAction.orbit G u
  let C := affineClosure coordinates O
  have nonempty : C.Nonempty := ⟨u,subset_affineClosure coordinates O (MulAction.mem_orbit_self u)⟩
  have stable (g : G) (s : X) (h : s ∈ C) : g • s ∈ C :=
    smul_mem_affineClosure_of_invariant coordinates regular (fun g _ h =>
      MulAction.mem_orbit_of_mem_orbit g h) g h
  obtain ⟨x,hx,xClosed⟩ := exists_closedOrbit_in_affineClosed coordinates regular locallyClosed nonempty
    (isAffineClosed_affineClosure coordinates O) stable
  have xPoint : invariantQuotientPoint (G := G) coordinates x = φ :=
    (invariantQuotientPoint_eq_of_mem_affineOrbitClosure coordinates hx).trans hu
  exact ⟨x,xClosed,xPoint,fun y yClosed yPoint =>
    (invariantQuotientPoint_eq_iff_mem_orbit_of_closed coordinates closed R yClosed xClosed).mp
      (yPoint.trans xPoint.symm)⟩

/-- Conjugacy classes that have Zariski-closed orbits. -/
def closedAffineOrbitClasses : Set (MulAction.orbitRel.Quotient G X) :=
  (HitchinSlice.orbitMk (G := G)) '' {x | IsAffineClosed coordinates (MulAction.orbit G x)}

/-- Invariant evaluation descends to the orbit quotient. -/
def affineOrbitQuotientPoint : MulAction.orbitRel.Quotient G X → (B →ₐ[ℂ] ℂ) :=
  Quotient.lift (invariantQuotientPoint (G := G) coordinates) (by
    intro x y rel
    obtain ⟨g,rfl⟩ := MulAction.mem_orbit_iff.mp rel
    exact invariantQuotientPoint_smul coordinates g y)

omit [Finite V] in
@[simp] theorem affineOrbitQuotientPoint_orbitMk (x : X) :
    affineOrbitQuotientPoint coordinates (HitchinSlice.orbitMk (G := G) x) =
      invariantQuotientPoint (G := G) coordinates x := rfl

include closed in
/-- The closed-orbit part of the conjugacy quotient is canonically in
bijection with the complex points of the invariant spectrum. -/
def closedAffineOrbitEquivInvariantPoints
    (regular : RegularAffineAction (G := G) coordinates)
    (locallyClosed : AffineOrbitsLocallyClosed (G := G) coordinates)
    (R : AffineReynoldsProjection (G := G) coordinates) :
    closedAffineOrbitClasses (G := G) coordinates ≃ (B →ₐ[ℂ] ℂ) := by
  refine Equiv.ofBijective (fun q => affineOrbitQuotientPoint coordinates q.val) ⟨?_,?_⟩
  · intro q r eq
    obtain ⟨x,hx,xq⟩ := q.property
    obtain ⟨y,hy,yr⟩ := r.property
    apply Subtype.ext
    rw [← xq,← yr]
    have pointEq : invariantQuotientPoint (G := G) coordinates x =
        invariantQuotientPoint (G := G) coordinates y := by
      simpa only [← xq,← yr,affineOrbitQuotientPoint_orbitMk] using eq
    exact Quotient.sound ((invariantQuotientPoint_eq_iff_mem_orbit_of_closed coordinates closed R hx hy).mp pointEq)
  · intro φ
    obtain ⟨x,hx,point,_⟩ := exists_closedOrbit_in_invariantQuotientPoint_fiber
      coordinates closed regular locallyClosed R φ
    exact ⟨⟨HitchinSlice.orbitMk (G := G) x,mem_image_of_mem _ hx⟩,point⟩

end Action

end NonlinearHodge.PaperGeometry