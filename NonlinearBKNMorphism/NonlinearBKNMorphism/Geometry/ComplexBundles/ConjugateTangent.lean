import NonlinearBKNMorphism.Geometry.DolbeaultOperators.DolbeaultOperator

/-! # Complementary conjugate tangent distributions (Proposition 2.5) -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.ComplexConnections

variable {E B : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup B] [Module ℂ B]

/-- Conjugation on the complexification interchanges the two summands. -/
def conjugateVector (e : SplitComplexification E) : SplitComplexification E :=
  (ofConj e.2, toConj e.1)

omit [AddCommGroup E] [Module ℂ E] in
@[simp] theorem conjugateVector_involution (e : SplitComplexification E) :
    conjugateVector (conjugateVector e) = e := rfl

def conjugateSpace (W : Submodule ℂ (SplitComplexification E)) :
    Submodule ℂ (SplitComplexification E) where
  carrier := {v | conjugateVector v ∈ W}
  zero_mem' := W.zero_mem
  add_mem' ha hb := W.add_mem ha hb
  smul_mem' c v hv := by
    have h : conjugateVector (c • v) = starRingEnd ℂ c • conjugateVector v :=
      Prod.ext (ofConj_smul c v.2) (toConj_smul c v.1)
    change conjugateVector (c • v) ∈ W
    rw [h]
    exact W.smul_mem _ hv

variable (df : E →ₗ[ℂ] B)

/-- Definition 2.4 in terms of the conjugate (0,1) space: vertical
compatibility, correct projection type, and a direct sum with its conjugate. -/
structure CompatibleSpace where
  anti : Submodule ℂ (SplitComplexification E)
  vertical : LinearMap.ker (quotientProjection df) ≤ anti
  overBase : ∀ e ∈ anti, df e.1 = 0
  complementary : IsCompl anti (conjugateSpace anti)

@[ext] theorem CompatibleSpace.ext {W Z : CompatibleSpace df} (h : W.anti = Z.anti) :
    W = Z := by cases W; cases Z; cases h; rfl

variable (onto : Function.Surjective df)

def CompatibleSpace.toAnti (W : CompatibleSpace df) : AntiholomorphicSpace df where
  space := W.anti
  containsVertical := W.vertical
  correctType := W.overBase
  ontoBase v := by
    obtain ⟨w, hw⟩ := onto (ofConj v)
    have mem : ((0, toConj w) : SplitComplexification E) ∈ W.anti ⊔ conjugateSpace W.anti := by
      rw [W.complementary.sup_eq_top]
      trivial
    obtain ⟨a, ha, b, hb, sum⟩ := Submodule.mem_sup.mp mem
    have bz := W.overBase (conjugateVector b) hb
    have asnd := congrArg Prod.snd sum
    change a.2 + b.2 = toConj w at asnd
    have ab := congrArg (conjMap df) asnd
    rw [map_add, show conjMap df b.2 = 0 from bz, add_zero] at ab
    exact ⟨a, ha, ab.trans hw⟩
  vertical := by
    intro e he h0
    have h1 : ((0,e.2) : SplitComplexification E) ∈ W.anti :=
      W.vertical (show quotientProjection df (0,e.2) = 0 from Prod.ext rfl h0)
    have h2 : ((e.1,0) : SplitComplexification E) ∈ W.anti := by
      have hsub : e - (0,e.2) = (e.1,0) := Prod.ext (sub_zero _) (sub_self _)
      exact hsub ▸ W.anti.sub_mem he h1
    have h3 : ((e.1,0) : SplitComplexification E) ∈ conjugateSpace W.anti :=
      W.vertical (show quotientProjection df (conjugateVector (e.1,0)) = 0 from
        Prod.ext rfl (W.overBase e he))
    have h4 := Submodule.disjoint_def.mp W.complementary.disjoint _ h2 h3
    exact congrArg Prod.fst h4

variable {df}

/-- The vertical displacement of the reference (0,1)-summand. -/
def DolbeaultOperator.shift (d : DolbeaultOperator df) (w : Conj E) : E :=
  (d.val (conjMap df w)).1

theorem mem_inducedSpace_iff (d : DolbeaultOperator df) (e : SplitComplexification E) :
    e ∈ (d.inducedSpace df onto).space ↔ e.1 = d.shift e.2 := by
  constructor
  · rintro ⟨v, hv⟩
    have h : v = conjMap df e.2 :=
      (d.property.2 v).symm.trans (congrArg Prod.snd hv)
    exact (congrArg Prod.fst hv).symm.trans (congrArg (fun b => (d.val b).1) h)
  · intro h
    exact ⟨conjMap df e.2, Prod.ext h.symm (d.property.2 _)⟩

variable (df)

/-- The anti projection is a smooth-chart polynomial in the displacement.
Its image is exactly the (0,1) space and its complementary summand is conjugate. -/
def DolbeaultOperator.antiPart (d : DolbeaultOperator df) (v : SplitComplexification E) :
    SplitComplexification E := (d.shift v.2, v.2 - toConj (d.shift (toConj v.1)))

private theorem shift_sub_shift (d : DolbeaultOperator df) (v w : Conj E) :
    d.shift (v - toConj (d.shift w)) = d.shift v := by
  unfold DolbeaultOperator.shift
  rw [map_sub, show conjMap df (toConj (d.val (conjMap df w)).1) = 0 from d.property.1 _, sub_zero]

theorem antiPart_mem (d : DolbeaultOperator df) (v : SplitComplexification E) :
    d.antiPart df v ∈ (d.inducedSpace df onto).space :=
  (mem_inducedSpace_iff onto d _).2 (shift_sub_shift df d _ _).symm

theorem remainder_mem (d : DolbeaultOperator df) (v : SplitComplexification E) :
    v - d.antiPart df v ∈ conjugateSpace (d.inducedSpace df onto).space := by
  apply (mem_inducedSpace_iff onto d _).2
  change v.2 - (v.2 - toConj (d.shift (toConj v.1))) =
    toConj (d.shift (toConj (v.1 - d.shift v.2)))
  rw [sub_sub_cancel]
  exact congrArg toConj (shift_sub_shift df d (toConj v.1) v.2).symm

def DolbeaultOperator.compatibleSpace (d : DolbeaultOperator df) : CompatibleSpace df where
  anti := (d.inducedSpace df onto).space
  vertical := (d.inducedSpace df onto).containsVertical
  overBase := (d.inducedSpace df onto).correctType
  complementary := by
    let W := d.inducedSpace df onto
    constructor
    · apply Submodule.disjoint_def.mpr
      intro v h hc
      have hv := W.correctType v h
      have hw := W.correctType (conjugateVector v) hc
      exact Prod.ext (W.vertical v h hw) (W.vertical (conjugateVector v) hc hv)
    · apply codisjoint_iff.mpr
      apply top_unique
      intro v _
      exact Submodule.mem_sup.mpr
        ⟨d.antiPart df v, antiPart_mem df onto d v, v - d.antiPart df v,
         remainder_mem df onto d v, add_sub_cancel _ _⟩

/-- Proposition 2.5 with the direct-sum condition of the paper. -/
def compatibleSpaceEquiv : DolbeaultOperator df ≃ CompatibleSpace df where
  toFun d := d.compatibleSpace df onto
  invFun W := (W.toAnti df onto).toDolbeault df
  left_inv d := toDolbeault_inducedSpace df onto d
  right_inv W := CompatibleSpace.ext df
    (inducedSpace_toDolbeault_space df onto (W.toAnti df onto))

end NonlinearHodge.PaperGeometry.ComplexConnections
