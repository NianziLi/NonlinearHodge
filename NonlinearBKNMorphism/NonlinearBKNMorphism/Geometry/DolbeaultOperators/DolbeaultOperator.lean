import NonlinearBKNMorphism.Geometry.HolomorphicConnections.ComplexConnections
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The quotient description of Dolbeault operators

The quotient by the conjugate vertical tangent is modeled by
TX x conjugate(f*TS). The correspondence of Proposition 2.5 is expressed
using subspaces of the complexified tangent space. Smoothness and
involutivity of distributions are additional geometric conditions.
-/

noncomputable section

namespace NonlinearHodge.PaperGeometry.ComplexConnections

variable {E B : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup B] [Module ℂ B]
  (df : E →ₗ[ℂ] B)

abbrev QuotientModel (E B : Type*) := E × Conj B

/-- Its kernel is exactly the conjugate vertical tangent. -/
def quotientProjection : SplitComplexification E →ₗ[ℂ] QuotientModel E B :=
  LinearMap.id.prodMap (conjMap df)

def DolbeaultOperator :=
  {d : Conj B →ₗ[ℂ] QuotientModel E B //
    (∀ v, df (d v).1 = 0) ∧ (∀ v, (d v).2 = v)}

/-- The canonical operator for an already holomorphic fibration. -/
def canonicalDolbeault : DolbeaultOperator df :=
  ⟨LinearMap.inr ℂ E (Conj B), ⟨fun _ => map_zero _, fun _ => rfl⟩⟩

@[simp] theorem canonicalDolbeault_apply (v : Conj B) :
    (canonicalDolbeault df).val v = (0, v) := rfl

/-- A compatible antiholomorphic subspace contains the conjugate vertical
space, projects onto the conjugate base, and has no holomorphic vertical
component in its intersection with the vertical complexified tangent. -/
structure AntiholomorphicSpace where
  space : Submodule ℂ (SplitComplexification E)
  containsVertical : LinearMap.ker (quotientProjection df) ≤ space
  correctType : ∀ e ∈ space, df e.1 = 0
  ontoBase : ∀ v : Conj B, ∃ e ∈ space, conjMap df e.2 = v
  vertical : ∀ e ∈ space, conjMap df e.2 = 0 → e.1 = 0

variable (onto : Function.Surjective df)

/-- Identify the actual quotient by the kernel with the explicit model. -/
def quotientEquiv :
    (SplitComplexification E ⧸ LinearMap.ker (quotientProjection df)) ≃ₗ[ℂ] QuotientModel E B :=
  (quotientProjection df).quotKerEquivOfSurjective (by
    intro v
    obtain ⟨w, hw⟩ := onto (ofConj v.2)
    exact ⟨(v.1, toConj w), Prod.ext rfl hw⟩)

/-- In a holomorphic fibration the quotient image of every lift of a
conjugate base direction gives the canonical operator. -/
theorem canonicalDolbeault_eq_of_lift (v : Conj B) (w : Conj E)
    (hw : conjMap df w = v) :
    quotientProjection df (0, w) = (canonicalDolbeault df).val v :=
  Prod.ext rfl hw

def DolbeaultOperator.inducedSpace (d : DolbeaultOperator df) :
    AntiholomorphicSpace df where
  space := (LinearMap.range d.val).comap (quotientProjection df)
  containsVertical := by
    intro e he
    change quotientProjection df e = 0 at he
    change quotientProjection df e ∈ LinearMap.range d.val
    rw [he]
    exact Submodule.zero_mem _
  correctType := by
    intro e he
    obtain ⟨v, hv⟩ := he
    exact (congrArg (fun w : QuotientModel E B => df w.1) hv).symm.trans (d.property.1 v)
  ontoBase := by
    intro v
    obtain ⟨w, hw⟩ := onto v
    exact ⟨((d.val v).1, w), ⟨v, Prod.ext rfl ((d.property.2 v).trans hw.symm)⟩, hw⟩
  vertical := by
    intro e he h0
    obtain ⟨v, hv⟩ := he
    have hv0 : v = 0 := (d.property.2 v).symm.trans ((congrArg Prod.snd hv).trans h0)
    simpa only [hv0, map_zero] using! (congrArg Prod.fst hv).symm

variable (W : AntiholomorphicSpace df)

/-- Projection from the image of the antiholomorphic subspace in the
quotient is a linear equivalence onto the conjugate base. -/
def AntiholomorphicSpace.baseProjection :
    W.space.map (quotientProjection df) →ₗ[ℂ] Conj B :=
  (LinearMap.snd ℂ E (Conj B)).comp (W.space.map (quotientProjection df)).subtype

theorem AntiholomorphicSpace.baseProjection_bijective : Function.Bijective (W.baseProjection df) := by
  refine ⟨?_, ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨e, he, heq⟩ := q.property
    have hz : conjMap df e.2 = 0 :=
      (congrArg Prod.snd heq).trans hq
    apply Subtype.ext
    exact heq.symm.trans (Prod.ext (W.vertical e he hz) hz)
  · intro v
    obtain ⟨e, he, hv⟩ := W.ontoBase v
    exact ⟨⟨quotientProjection df e, ⟨e, he, rfl⟩⟩, hv⟩

def AntiholomorphicSpace.inverseBase :
    Conj B ≃ₗ[ℂ] W.space.map (quotientProjection df) :=
  (LinearEquiv.ofBijective (W.baseProjection df) (W.baseProjection_bijective df)).symm

def AntiholomorphicSpace.toDolbeault : DolbeaultOperator df :=
  ⟨(W.space.map (quotientProjection df)).subtype.comp (W.inverseBase df).toLinearMap,
    by
      constructor
      · intro v
        obtain ⟨e, he, heq⟩ := (W.inverseBase df v).property
        exact (congrArg (fun q : QuotientModel E B => df q.1) heq).symm.trans
          (W.correctType e he)
      · intro v
        exact (W.inverseBase df).symm_apply_apply v⟩

theorem inducedSpace_toDolbeault_space :
    ((W.toDolbeault df).inducedSpace df onto).space = W.space := by
  ext e
  constructor
  · intro he
    obtain ⟨v, hv⟩ := he
    obtain ⟨e', he', heq⟩ := (W.inverseBase df v).property
    have hk : e - e' ∈ LinearMap.ker (quotientProjection df) := by
      change quotientProjection df (e - e') = 0
      change ((W.toDolbeault df).val v) = quotientProjection df e at hv
      rw [map_sub, heq, ← hv]
      exact sub_self _
    simpa using W.space.add_mem (W.containsVertical hk) he'
  · intro he
    let q : W.space.map (quotientProjection df) :=
      ⟨quotientProjection df e, ⟨e, he, rfl⟩⟩
    let v := (W.inverseBase df).symm q
    exact ⟨v, congrArg Subtype.val ((W.inverseBase df).apply_symm_apply q)⟩

theorem toDolbeault_inducedSpace (d : DolbeaultOperator df) :
    ((d.inducedSpace df onto).toDolbeault df) = d := by
  let W := d.inducedSpace df onto
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  obtain ⟨e, he, heq⟩ := (W.inverseBase df v).property
  obtain ⟨w, hw⟩ := he
  have hwv : w = v := (d.property.2 w).symm.trans
    ((congrArg Prod.snd (hw.trans heq)).trans ((W.toDolbeault df).property.2 v))
  exact (heq.symm.trans hw.symm).trans (congrArg d.val hwv)

@[ext] theorem AntiholomorphicSpace.ext {L R : AntiholomorphicSpace df}
    (h : L.space = R.space) : L = R := by
  cases L
  cases R
  cases h
  rfl

/-- The fiberwise bijection of Proposition 2.5. -/
def dolbeaultOperatorEquiv : DolbeaultOperator df ≃ AntiholomorphicSpace df where
  toFun d := d.inducedSpace df onto
  invFun W := W.toDolbeault df
  left_inv d := toDolbeault_inducedSpace df onto d
  right_inv W := AntiholomorphicSpace.ext df (inducedSpace_toDolbeault_space df onto W)

end NonlinearHodge.PaperGeometry.ComplexConnections
