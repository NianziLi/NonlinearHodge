import ComplexFiberBundle.Geometry.PeriodMaps.PolarizedDualPairing

/-! The Rees quotient in a flat integral marking.
Coordinates are ordered as (Hodge form, logarithmic line class). -/
noncomputable section
open Set Filter Topology
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
namespace ComplexFiberBundle.Geometry.PeriodMaps.Rees
variable {k : ℕ}


abbrev Pair (k : ℕ) := D k × D k

/-- Polynomial map from a flat vector to its coordinates in the Rees frame. -/
def encode (a : HodgeFiber k) (t : ℂ) : H k →ₗ[ℂ] Pair k :=
  (t • a.r.toLinearMap).prod a.p.toLinearMap

/-- The inverse coordinate is defined on the punctured parameter line. -/
def decode (a : HodgeFiber k) (t : ℂ) : Pair k →ₗ[ℂ] H k :=
  (t⁻¹ • a.j.toLinearMap.comp (LinearMap.fst ℂ (D k) (D k))) +
    a.t.toLinearMap.comp (LinearMap.snd ℂ (D k) (D k))

variable (a : HodgeFiber k) {t : ℂ}

theorem encode_apply (t : ℂ) (v : H k) : encode a t v = (t • a.r v, a.p v) := rfl

theorem decode_apply (t : ℂ) (z : Pair k) :
    decode a t z = t⁻¹ • a.j z.1 + a.t z.2 := rfl

theorem rt (b : D k) : a.r (a.t b) = 0 := by
  have h := a.decompose (a.t b)
  rw [a.pt] at h
  have e : a.j (a.r (a.t b)) = 0 := add_right_cancel (h.symm.trans (zero_add _).symm)
  rw [← a.rj (a.r (a.t b)), e, map_zero]

theorem encode_decode (ht : t ≠ 0) (z : Pair k) : encode a t (decode a t z) = z := by
  rw [encode_apply, decode_apply]
  simp only [map_add, map_smul, a.rj, a.pj, rt, a.pt, add_zero, smul_zero,
    zero_add, smul_smul, mul_inv_cancel₀ ht, one_smul, Prod.mk.eta]

theorem decode_encode (ht : t ≠ 0) (v : H k) : decode a t (encode a t v) = v := by
  rw [decode_apply, encode_apply]
  simp only [map_smul, smul_smul, inv_mul_cancel₀ ht, one_smul]
  exact (a.decompose v).symm

def punctured (ht : t ≠ 0) : H k ≃ₗ[ℂ] Pair k :=
  { encode a t with
    invFun := decode a t
    left_inv := decode_encode a ht
    right_inv := encode_decode a ht }

/-- The ambiguity of an integral logarithm in all fibers, including zero. -/
def translation (t : ℂ) (n : ZVec k) : Pair k := encode a t (integerIn k n)

theorem translation_apply (t : ℂ) (n : ZVec k) :
    translation a t n = (t • a.r (integerIn k n), a.p (integerIn k n)) := rfl

def relation (t : ℂ) : Setoid (Pair k) where
  r z w := ∃ n : ZVec k, w = z + translation a t n
  iseqv := by
    constructor
    · exact fun z => ⟨0, by simp [translation]⟩
    · rintro z _ ⟨n,rfl⟩
      exact ⟨-n, by simp [translation]⟩
    · rintro z _ _ ⟨n,rfl⟩ ⟨m,rfl⟩
      exact ⟨n+m, by simp [translation, add_assoc]⟩

abbrev Space (t : ℂ) := Quotient (relation a t)

def orbit (t : ℂ) (z : Pair k) : Space a t := Quotient.mk _ z

theorem orbit_eq (t : ℂ) (z w : Pair k) :
    orbit a t z = orbit a t w ↔ ∃ n : ZVec k, w = z + translation a t n :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem zero_eq (z w : Pair k) :
    orbit a 0 z = orbit a 0 w ↔ z.1 = w.1 ∧
      ∃ n : ZVec k, w.2 = z.2 + a.p (integerIn k n) := by
  rw [orbit_eq]
  simp only [translation_apply, zero_smul, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, add_zero]
  exact ⟨fun ⟨n,h,e⟩ => ⟨h.symm,n,e⟩,fun ⟨h,n,e⟩ => ⟨n,h.symm,e⟩⟩

theorem punctured_eq (ht : t ≠ 0) (z w : Pair k) :
    orbit a t z = orbit a t w ↔
      ∃ n : ZVec k, decode a t w = decode a t z + integerIn k n := by
  rw [orbit_eq]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n, by rw [h,map_add,translation,decode_encode a ht]⟩
  · rintro ⟨n,h⟩
    refine ⟨n,?_⟩
    have e := congrArg (encode a t) h
    rw [map_add,encode_decode a ht,encode_decode a ht] at e
    exact e

/-- The additive ambiguity is free even on the central fiber. -/
theorem free (t : ℂ) (z : Pair k) {m n : ZVec k}
    (h : z + translation a t m = z + translation a t n) : m = n := by
  have e := congrArg Prod.snd (add_left_cancel h)
  exact (periodHom_injective a) e

end ComplexFiberBundle.Geometry.PeriodMaps.Rees
end
