import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilCechIndependence
import Mathlib.Algebra.Category.Grp.Injective

/-! # Independence of the surface cycle in the torsion test

A nonzero multiple of the fundamental cycle can change the characteristic
element itself. It gives the same torsion test, even for coefficient groups
that are not finitely generated.
-/

noncomputable section

open TopologicalSpace Topology

namespace NonlinearHodge.PaperGeometry.Weil

namespace SurfaceTrace

variable {M : Type*} [AddCommGroup M]

/-- Abstract additive homomorphisms to the complex numbers detect the
quotient by torsion. For an element of infinite order, extend the map
sending the generator of its cyclic subgroup to one by divisibility. -/
theorem torsion_iff_complexHom_zero (x : M) :
    IsOfFinAddOrder x ↔ ∀ f : M →+ ℂ, f x = 0 := by
  constructor
  · intro hx f
    obtain ⟨n, hn, h⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp hx
    have eq := congrArg f h
    rw [map_zsmul, map_zero, zsmul_eq_mul] at eq
    exact (mul_eq_zero.mp eq).resolve_left (Int.cast_ne_zero.mpr hn)
  · intro h
    by_contra hx
    let i := (LinearMap.toSpanSingleton ℤ M x).toAddMonoidHom
    have inj : Function.Injective i := injective_zsmul_iff_not_isOfFinAddOrder.mpr hx
    obtain ⟨f, hf⟩ := (Module.Baer.of_divisible ℂ).extension_property_addMonoidHom i inj
      (Int.castRingHom ℂ).toAddMonoidHom
    have h1 := DFunLike.congr_fun hf 1
    change f ((1 : ℤ) • x) = ((1 : ℤ) : ℂ) at h1
    rw [one_smul, h f, Int.cast_one] at h1
    exact zero_ne_one h1

variable {ι S : Type*} [TopologicalSpace S] [Fintype ι] {O : ι → Opens S}
  (D D' : SurfaceTrace O)

/-- The torsion test on a closed cochain with arbitrary abelian
coefficients is the same for any two homologically nonzero cycles
when the second Betti number is at most one. -/
theorem torsion_iff (z : Triple O → M)
    (closed : ∀ i j k l s hi hj hk hl,
      z (triple O i j l s hi hj hl) + z (triple O j k l s hj hk hl) =
        z (triple O i k l s hi hk hl) + z (triple O i j k s hi hj hk)) :
    IsOfFinAddOrder (∑ t, D.weight t • z t) ↔ IsOfFinAddOrder (∑ t, D'.weight t • z t) := by
  rw [torsion_iff_complexHom_zero, torsion_iff_complexHom_zero]
  apply forall_congr'
  intro f
  have hc : (fun t => f (z t)) ∈ cocycles O := by
    intro i j k l s hi hj hk hl
    dsimp only
    have h := congrArg f (closed i j k l s hi hj hk hl)
    rw [map_add, map_add] at h
    linear_combination h
  simp only [map_sum, map_zsmul, zsmul_eq_mul]
  exact (D.trace_eq_zero_iff _ hc).trans (D'.trace_eq_zero_iff _ hc).symm

end SurfaceTrace

namespace LiftedTransitions

variable {S ι G L : Type} [TopologicalSpace S] [Fintype ι] [Group G] [TopologicalSpace G]
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [SimplyConnectedSpace L]
  {p : L →* G} {O : ι → Opens S} {g : ι → ι → S → G}
  (A : LiftedTransitions p O g) (cover : IsCoveringMap p) (onto : Function.Surjective p)
  (D D' : SurfaceTrace O)

/-- No choice of a primitive orientation class is needed to decide
torsion of the principal characteristic element on this nerve. -/
theorem cechCharacteristic_torsion_iff
    (conn : ∀ i j k, IsPreconnected ((O i : Set S) ∩ O j ∩ O k)) :
    IsOfFinOrder (A.cechCharacteristic cover onto D) ↔
      IsOfFinOrder (A.cechCharacteristic cover onto D') := by
  letI := commFundamental p cover onto
  let z : Triple O → Additive (FundamentalGroup G (1 : G)) :=
    fun t => Additive.ofMul (A.obstruction cover onto t.i t.j t.k t.point)
  have eq (i j k : ι) (s : S) (hi : s ∈ O i) (hj : s ∈ O j) (hk : s ∈ O k) :
      z (triple O i j k s hi hj hk) = Additive.ofMul (A.obstruction cover onto i j k s) := by
    let t := triple O i j k s hi hj hk
    exact congrArg Additive.ofMul (A.obstruction_eq_of_preconnected cover onto i j k (conn i j k)
      ⟨⟨t.mem.1, t.mem.2.1⟩, t.mem.2.2⟩ ⟨⟨hi, hj⟩, hk⟩)
  rw [← isOfFinAddOrder_ofMul_iff, ← isOfFinAddOrder_ofMul_iff]
  refine D.torsion_iff D' z ?_
  intro i j k l s hi hj hk hl
  simp only [eq]
  exact congrArg Additive.ofMul (A.obstruction_closed cover onto i j k l s hi hj hk hl)

/-- Simultaneous independence of lift and surface cycle. -/
theorem cechCharacteristic_torsion_iff_change (B : LiftedTransitions p O g)
    (conn : ∀ i j k, IsPreconnected ((O i : Set S) ∩ O j ∩ O k)) :
    IsOfFinOrder (A.cechCharacteristic cover onto D) ↔
      IsOfFinOrder (B.cechCharacteristic cover onto D') := by
  have pair (i j : ι) : IsPreconnected ((O i : Set S) ∩ O j) := by
    simpa only [Set.inter_assoc, Set.inter_self] using conn i j j
  rw [A.cechCharacteristic_change cover onto D B pair]
  exact B.cechCharacteristic_torsion_iff cover onto D D' conn

end LiftedTransitions

end NonlinearHodge.PaperGeometry.Weil
