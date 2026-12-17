import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilCechCharacteristic

/-! # Independence of the principal Čech characteristic element -/

noncomputable section

open TopologicalSpace Topology

namespace NonlinearHodge.PaperGeometry.Weil.SurfaceTrace

variable {ι S : Type*} [TopologicalSpace S] {O : ι → Opens S} [Fintype ι] (D : SurfaceTrace O)

/-- The cycle condition over the complex numbers detects each integral
edge coefficient. Thus its evaluation kills coboundaries with values even
in an abelian group with torsion. -/
theorem sum_boundary_eq_zero {M : Type*} [AddCommGroup M] (a : ι → ι → M) :
    ∑ t : Triple O, D.weight t • (a t.i t.j + a t.j t.k - a t.i t.k) = 0 := by
  classical
  let u : ι × ι → ι → ι → ℤ := fun e i j => if e = (i,j) then 1 else 0
  have delta (i j : ι) : a i j = ∑ e : ι × ι, u e i j • a e.1 e.2 := by
    simp [u, ite_smul]
  have coeff (e : ι × ι) :
      ∑ t : Triple O, D.weight t * (u e t.i t.j + u e t.j t.k - u e t.i t.k) = 0 := by
    have h := D.cycle (fun i j => (u e i j : ℂ))
    change (∑ t : Triple O, (D.weight t : ℂ) *
      ((u e t.i t.j : ℂ) + (u e t.j t.k : ℂ) - (u e t.i t.k : ℂ))) = 0 at h
    exact_mod_cast h
  calc
    _ = ∑ t : Triple O, ∑ e : ι × ι, (D.weight t *
          (u e t.i t.j + u e t.j t.k - u e t.i t.k)) • a e.1 e.2 := by
      apply Finset.sum_congr rfl
      intro t _
      rw [delta t.i t.j, delta t.j t.k, delta t.i t.k, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, Finset.smul_sum]
      simp only [mul_smul, add_smul, sub_smul]
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro e _
      rw [← Finset.sum_smul, coeff e, zero_smul]

/-- Coboundary invariance for arbitrary abelian coefficients. -/
theorem sum_congr_of_boundary {M : Type*} [AddCommGroup M]
    (z w : Triple O → M) (a : ι → ι → M)
    (ha : ∀ t : Triple O, z t - w t = a t.i t.j + a t.j t.k - a t.i t.k) :
    (∑ t, D.weight t • z t) = ∑ t, D.weight t • w t := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub, ha]
  exact D.sum_boundary_eq_zero a

end NonlinearHodge.PaperGeometry.Weil.SurfaceTrace

namespace NonlinearHodge.PaperGeometry.Weil.LiftedTransitions

variable {S ι G L : Type} [TopologicalSpace S] [Fintype ι] [Group G] [TopologicalSpace G]
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [SimplyConnectedSpace L]
  {p : L →* G} {O : ι → Opens S} {g : ι → ι → S → G}
  (A : LiftedTransitions p O g) (cover : IsCoveringMap p) (onto : Function.Surjective p)
  (D : SurfaceTrace O) (B : LiftedTransitions p O g)

/-- Independence in the full fundamental group, including torsion. On
a connected double overlap, the discrepancy of two lifts is a single
deck translation. Its coboundary pairs trivially with the cycle. -/
theorem cechCharacteristic_change
    (pair : ∀ i j, IsPreconnected ((O i : Set S) ∩ O j)) :
    A.cechCharacteristic cover onto D = B.cechCharacteristic cover onto D := by
  classical
  letI := commFundamental p cover onto
  let M := Additive (FundamentalGroup G (1 : G))
  let a : ι → ι → M := fun i j =>
    if h : ((O i : Set S) ∩ O j).Nonempty then
      Additive.ofMul (A.change cover onto B i j h.choose)
    else 0
  have edge (i j : ι) (s : S) (hi : s ∈ O i) (hj : s ∈ O j) :
      a i j = Additive.ofMul (A.change cover onto B i j s) := by
    have h : ((O i : Set S) ∩ O j).Nonempty := ⟨s, hi, hj⟩
    simp only [a, dif_pos h]
    exact congrArg Additive.ofMul
      (A.change_eq_of_preconnected cover onto B i j (pair i j) h.choose_spec ⟨hi, hj⟩)
  let z (C : LiftedTransitions p O g) (t : Triple O) : M :=
    Additive.ofMul (C.obstruction cover onto t.i t.j t.k t.point)
  symm
  refine congrArg Additive.toMul
    (show (∑ t : Triple O, D.weight t • z B t) = ∑ t : Triple O, D.weight t • z A t from ?_)
  apply D.sum_congr_of_boundary (z B) (z A) a
  intro t
  obtain ⟨hi, hj, hk⟩ := t.mem
  have h : a t.i t.k + z B t = z A t + (a t.i t.j + a t.j t.k) := by
    rw [edge _ _ _ hi hk, edge _ _ _ hi hj, edge _ _ _ hj hk]
    exact congrArg Additive.ofMul
      (A.obstruction_change cover onto B t.i t.j t.k t.point hi hj hk)
  rw [sub_eq_sub_iff_add_eq_add, add_comm]
  exact h.trans (add_comm _ _)

end NonlinearHodge.PaperGeometry.Weil.LiftedTransitions
