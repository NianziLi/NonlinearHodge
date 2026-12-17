import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilCechIndependence
import ComplexFiberBundle.Geometry.WeilCriterion.WeilSurface

/-! # Lemma 3.23 directly from flat transition functions

With flat frames, lifts can be chosen constant on each connected double
overlap. Every abelian projection of the lifting defect is then a
coboundary. This argument does not use complex coordinates on the base.
-/

noncomputable section

open TopologicalSpace

namespace NonlinearHodge.PaperGeometry.Weil.LiftedTransitions

variable {S ι G L R : Type} [TopologicalSpace S] [Fintype ι] [Group G] [TopologicalSpace G]
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [SimplyConnectedSpace L]
  [CommGroup R] {O : ι → Opens S} {g : ι → ι → S → G}

/-- A flat atlas has locally constant transition functions on its overlaps. -/
def FlatTransitions (O : ι → Opens S) (g : ι → ι → S → G) : Prop :=
  ∀ i j, IsLocallyConstant (fun s : ↥((O i : Set S) ∩ O j) => g i j s.val)

variable {p : L →* G} (A : LiftedTransitions p O g)
  (cover : IsCoveringMap p) (onto : Function.Surjective p)
  (D : SurfaceTrace O) (pair : ∀ i j, IsPreconnected ((O i : Set S) ∩ O j))

include pair in
/-- The inverse endpoint in the fundamental group convention accounts for
the minus sign in the primitive of the projected cocycle. -/
theorem projection_flat_eq_one (π : L →* R) (flat : FlatTransitions O g) :
    π ((fundamentalGroupEquivCoverKernel p cover onto)
      (A.cechCharacteristic cover onto D)).val = 1 := by
  have constant (i j : ι) : ∃ u : L, ∀ s, s ∈ O i → s ∈ O j → p u = g i j s := by
    letI : PreconnectedSpace ↥((O i : Set S) ∩ O j) :=
      isPreconnected_iff_preconnectedSpace.mp (pair i j)
    obtain ⟨y,hy⟩ := (flat i j).exists_eq_const
    obtain ⟨u,hu⟩ := onto y
    exact ⟨u, fun s hi hj => hu.trans (congrFun hy ⟨s,hi,hj⟩).symm⟩
  choose u hu using constant
  let B : LiftedTransitions p O g :=
    ⟨fun i j _ => u i j, fun _ _ => continuousOn_const, hu, A.cocycle⟩
  rw [A.cechCharacteristic_change cover onto D B pair]
  letI := commFundamental p cover onto
  let e := fundamentalGroupEquivCoverKernel p cover onto
  let φ : Additive (FundamentalGroup G (1 : G)) →+ Additive R :=
    { toFun := fun x => Additive.ofMul (π (e x.toMul).val)
      map_zero' := by
        change Additive.ofMul (π (e 1).val) = 0
        rw [map_one,Subgroup.coe_one,map_one]
        rfl
      map_add' := by
        intro x y
        change Additive.ofMul (π (e (x.toMul * y.toMul)).val) = _
        rw [map_mul,Subgroup.coe_mul,map_mul]
        rfl }
  let c := fun i j => -Additive.ofMul (π (u i j))
  change φ (∑ t : Triple O, D.weight t • Additive.ofMul
    (B.obstruction cover onto t.i t.j t.k t.point)) = 0
  rw [map_sum]
  refine Eq.trans ?_ (D.sum_boundary_eq_zero c)
  apply Finset.sum_congr rfl
  intro t _
  rw [map_zsmul]
  apply congrArg (D.weight t • ·)
  change Additive.ofMul (π (e (e.symm ((B.defect t.i t.j t.k t.point)⁻¹))).val) = _
  rw [e.apply_symm_apply, Subgroup.coe_inv, B.defect_val _ _ _ _ t.mem.1 t.mem.2.1 t.mem.2.2,
    map_inv π, map_mul π, map_mul π, map_inv π]
  change -(Additive.ofMul (π (u t.j t.k)) + Additive.ofMul (π (u t.i t.j)) +
    -Additive.ofMul (π (u t.i t.k))) = _
  dsimp only [c]
  abel

include pair in
theorem torsion_of_flat (π : L →* R) [Finite (π.comp p.ker.subtype).ker]
    (flat : FlatTransitions O g) : IsOfFinOrder (A.cechCharacteristic cover onto D) := by
  let e := fundamentalGroupEquivCoverKernel p cover onto
  let x : (π.comp p.ker.subtype).ker :=
    ⟨e (A.cechCharacteristic cover onto D), A.projection_flat_eq_one cover onto D pair π flat⟩
  obtain ⟨n,hn,h⟩ := (isOfFinOrder_of_finite x).exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,e.injective ?_⟩
  rw [map_pow,map_one]
  exact congrArg Subtype.val h

include pair in
omit [SimplyConnectedSpace L] in
/-- The reductive product cover only needs finite kernel on its
second factor. No character-degree comparison is used. -/
theorem lemma_3_23_flat [TopologicalSpace R] [IsTopologicalGroup R]
    [SimplyConnectedSpace (R × L)] (q : R × L →* G)
    (cov : IsCoveringMap q) (surj : Function.Surjective q)
    [Finite (q.comp (MonoidHom.inr R L)).ker]
    (B : LiftedTransitions q O g) (flat : FlatTransitions O g) :
    IsOfFinOrder (B.cechCharacteristic cov surj D) := by
  letI := finite_central_projection_kernel q
  exact B.torsion_of_flat cov surj D pair (MonoidHom.fst R L) flat

end NonlinearHodge.PaperGeometry.Weil.LiftedTransitions
