import NonlinearBKNMorphism.Geometry.ComplexBundles.ConjugateTangent
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
Li–Sheng, arXiv:2602.13838v3, §2, Lemma 2.14, lem:new10_conn.

The projection is a smooth fiber bundle with a fixed smooth typical
fiber Y. Its smooth trivializations cover whole inverse images of open
subsets of the base. Separately, adapted coordinates express the
integrable relative complex structure, which may vary with the base.
All coordinate differentials below are manifold differentials.
-/

noncomputable section
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry.ComplexConnections

namespace NzLean.DifferentialGeometry.Bundle214

/-- The complexification of a real vector space. The pair (u,v)
represents (u + i v)/2, so the two base lifts have coordinates
(b,-ib) and (b,ib). -/
def CVec (E : Type*) := E × E

section Complexification

variable {E : Type*}

def vec (u v : E) : CVec E := (u,v)
def vr (z : CVec E) : E := (show E × E from z).1
def vi (z : CVec E) : E := (show E × E from z).2

lemma vec_ext {z w : CVec E} (h : vr z = vr w) (k : vi z = vi w) : z = w := by
  change (show E × E from z) = (show E × E from w)
  exact Prod.ext h k

@[simp] lemma vr_vec (u v : E) : vr (vec u v) = u := rfl
@[simp] lemma vi_vec (u v : E) : vi (vec u v) = v := rfl

variable [AddCommGroup E]

instance : AddCommGroup (CVec E) := inferInstanceAs (AddCommGroup (E × E))

@[simp] lemma vr_zero : vr (0 : CVec E) = 0 := rfl
@[simp] lemma vi_zero : vi (0 : CVec E) = 0 := rfl
@[simp] lemma vr_add (z w : CVec E) : vr (z + w) = vr z + vr w := rfl
@[simp] lemma vi_add (z w : CVec E) : vi (z + w) = vi z + vi w := rfl
@[simp] lemma vr_sub (z w : CVec E) : vr (z - w) = vr z - vr w := rfl
@[simp] lemma vi_sub (z w : CVec E) : vi (z - w) = vi z - vi w := rfl
@[simp] lemma vr_neg (z : CVec E) : vr (-z) = -vr z := rfl
@[simp] lemma vi_neg (z : CVec E) : vi (-z) = -vi z := rfl

def barV (z : CVec E) : CVec E := vec (vr z) (-vi z)

@[simp] lemma vr_barV (z : CVec E) : vr (barV z) = vr z := rfl
@[simp] lemma vi_barV (z : CVec E) : vi (barV z) = -vi z := rfl

@[simp] lemma barV_barV (z : CVec E) : barV (barV z) = z := by
  apply vec_ext <;> simp

lemma barV_add (z w : CVec E) : barV (z + w) = barV z + barV w := by
  apply vec_ext <;> simp
  abel

lemma barV_sub (z w : CVec E) : barV (z - w) = barV z - barV w := by
  apply vec_ext <;> simp
  abel

variable [Module ℝ E]

def complexScale (c : ℂ) (z : CVec E) : CVec E :=
  vec (c.re • vr z - c.im • vi z) (c.re • vi z + c.im • vr z)

instance : Module ℂ (CVec E) where
  smul := complexScale
  one_smul z := by
    change complexScale 1 z = z
    apply vec_ext <;> simp [complexScale]
  mul_smul a b z := by
    change complexScale (a * b) z = complexScale a (complexScale b z)
    apply vec_ext <;>
      simp only [complexScale, vr_vec, vi_vec, Complex.mul_re, Complex.mul_im,
        add_smul, sub_smul, mul_smul, smul_add, smul_sub] <;> abel
  smul_zero a := by
    change complexScale a (0 : CVec E) = 0
    apply vec_ext <;> simp [complexScale]
  smul_add a z w := by
    change complexScale a (z + w) = complexScale a z + complexScale a w
    apply vec_ext <;>
      simp only [complexScale, vr_vec, vi_vec, vr_add, vi_add, smul_add] <;> abel
  add_smul a b z := by
    change complexScale (a + b) z = complexScale a z + complexScale b z
    apply vec_ext <;>
      simp only [complexScale, vr_vec, vi_vec, vr_add, vi_add, Complex.add_re,
        Complex.add_im, add_smul] <;> abel
  zero_smul z := by
    change complexScale 0 z = 0
    apply vec_ext <;> simp [complexScale]

@[simp] lemma vr_smul (c : ℂ) (z : CVec E) :
    vr (c • z) = c.re • vr z - c.im • vi z := rfl

@[simp] lemma vi_smul (c : ℂ) (z : CVec E) :
    vi (c • z) = c.re • vi z + c.im • vr z := rfl

lemma barV_smul (c : ℂ) (z : CVec E) :
    barV (c • z) = (starRingEnd ℂ c) • barV z := by
  apply vec_ext <;>
    simp only [vr_barV, vi_barV, vr_smul, vi_smul, Complex.conj_re,
      Complex.conj_im, neg_smul, smul_neg, neg_neg]
  abel

/-- Complex-linear extension of a real differential. -/
def cMap {U : Type*} [AddCommGroup U] [Module ℝ U] (L : E →ₗ[ℝ] U) :
    CVec E →ₗ[ℂ] CVec U where
  toFun z := vec (L (vr z)) (L (vi z))
  map_add' := by
    intro z w
    apply vec_ext <;> simp
  map_smul' := by
    intro c z
    change vec (L (vr (c • z))) (L (vi (c • z))) =
      c • vec (L (vr z)) (L (vi z))
    apply vec_ext <;> simp [map_smul]

lemma cMap_barV {U : Type*} [AddCommGroup U] [Module ℝ U]
    (L : E →ₗ[ℝ] U) (z : CVec E) : cMap L (barV z) = barV (cMap L z) := by
  change vec (L (vr z)) (L (-vi z)) = vec (L (vr z)) (-(L (vi z)))
  rw [map_neg]

lemma half_real (t : E) : (2 : ℝ)⁻¹ • (t + t) = t := by
  rw [← two_smul ℝ t, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    one_smul]

end Complexification

section CoordinateValues

variable {E B : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup B] [Module ℝ B] [Module ℂ B]

def incl10 (b : B) : CVec B := vec b (-(Complex.I • b))
def incl01 (b : B) : CVec B := vec b (Complex.I • b)

/-- Evaluation of the complexified differential of a complex-valued
coordinate. Evaluation of its conjugate uses barV and toConj. -/
def readCoord (L : E →ₗ[ℝ] B) (z : CVec E) : B :=
  (2 : ℂ)⁻¹ • (L (vr z) + Complex.I • L (vi z))

omit [Module ℝ B] in
lemma half_complex (b : B) : (2 : ℂ)⁻¹ • (b + b) = b := by
  rw [← two_smul ℂ b, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),
    one_smul]

lemma read10 (D : E →ₗ[ℝ] B) {z : CVec E} {b : B}
    (h : cMap D z = incl10 b) :
    readCoord D z = b ∧ readCoord D (barV z) = 0 := by
  have hr : D (vr z) = b := congrArg vr h
  have hi : D (vi z) = -(Complex.I • b) := congrArg vi h
  constructor
  · unfold readCoord
    rw [hr, hi, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul,
      neg_neg, half_complex]
  · change (2 : ℂ)⁻¹ • (D (vr z) + Complex.I • D (-vi z)) = 0
    rw [map_neg, hr, hi, neg_neg, smul_smul, Complex.I_mul_I, neg_one_smul,
      add_neg_cancel, smul_zero]

lemma read01 (D : E →ₗ[ℝ] B) {z : CVec E} {b : B}
    (h : cMap D z = incl01 b) :
    readCoord D z = 0 ∧ readCoord D (barV z) = b := by
  have e : cMap D (barV z) = incl10 b := by
    exact (cMap_barV D z).trans (congrArg barV h)
  have k := read10 D e
  exact ⟨by simpa only [barV_barV] using k.2, k.1⟩

lemma recover_imaginary (L : E →ₗ[ℝ] B) (z : CVec E) :
    L (vi z) = Complex.I • (L (vr z) - (readCoord L z + readCoord L z)) := by
  have h : readCoord L z + readCoord L z = L (vr z) + Complex.I • L (vi z) := by
    unfold readCoord
    rw [← smul_add, half_complex]
  rw [h, show L (vr z) - (L (vr z) + Complex.I • L (vi z)) =
    -(Complex.I • L (vi z)) by abel, smul_neg, smul_smul, Complex.I_mul_I,
    neg_one_smul, neg_neg]

end CoordinateValues

section Vertical

variable {E B : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup B] [Module ℝ B]

/-- The conjugate vertical tangent consists of pairs (v,Jv) with
v in the kernel of the projection differential. -/
def antiVertical (D : E →ₗ[ℝ] B) (J : D.ker →ₗ[ℝ] D.ker)
    (sq : ∀ v, J (J v) = -v) : Submodule ℂ (CVec E) where
  carrier := {z | ∃ v : D.ker, z = vec v.val (J v).val}
  zero_mem' := by
    refine ⟨0, ?_⟩
    rw [map_zero]
    rfl
  add_mem' := by
    rintro z w ⟨v,rfl⟩ ⟨u,rfl⟩
    refine ⟨v + u, ?_⟩
    rw [map_add]
    rfl
  smul_mem' := by
    rintro c z ⟨v,rfl⟩
    refine ⟨c.re • v - c.im • J v, ?_⟩
    rw [map_sub, map_smul, map_smul, sq, smul_neg, sub_neg_eq_add]
    rfl

variable (D : E →ₗ[ℝ] B) (J : D.ker →ₗ[ℝ] D.ker)
    (sq : ∀ v, J (J v) = -v)

lemma mem_antiVertical (z : CVec E) :
    z ∈ antiVertical D J sq ↔ ∃ v : D.ker, z = vec v.val (J v).val := Iff.rfl

lemma vertical_killed (z : CVec E) (h : z ∈ antiVertical D J sq) :
    cMap D z = 0 := by
  obtain ⟨v,rfl⟩ := (mem_antiVertical D J sq z).mp h
  exact vec_ext v.property (J v).property

lemma vertical_disjoint (z : CVec E) (h : z ∈ antiVertical D J sq)
    (k : barV z ∈ antiVertical D J sq) : z = 0 := by
  obtain ⟨v,rfl⟩ := (mem_antiVertical D J sq z).mp h
  obtain ⟨u,hu⟩ := (mem_antiVertical D J sq _).mp k
  have e : v = u := Subtype.ext (congrArg vr hu)
  subst u
  have hn : -J v = J v := Subtype.ext (congrArg vi hu)
  have hd : J v + J v = 0 := by
    calc
      J v + J v = -J v + J v := congrArg (fun t : D.ker => t + J v) hn.symm
      _ = 0 := neg_add_cancel _
  have hj : J v = 0 := by
    have ht := half_real (J v)
    rw [hd, smul_zero] at ht
    exact ht.symm
  have ht := sq v
  rw [hj, map_zero] at ht
  have hv : v = 0 := by simpa using ht.symm
  subst v
  rw [map_zero]
  rfl

/-- Projection of a vertical complexified tangent onto its (0,1)
summand. The other summand is conjugate to a vector in that space. -/
lemma vertical_split (z : CVec E) (hz : cMap D z = 0) :
    ∃ w : CVec E, w ∈ antiVertical D J sq ∧
      barV (w - z) ∈ antiVertical D J sq := by
  have hr : D (vr z) = 0 := congrArg vr hz
  have hi : D (vi z) = 0 := congrArg vi hz
  let u : D.ker := ⟨vr z,hr⟩
  let v : D.ker := ⟨vi z,hi⟩
  let k : D.ker := (2 : ℝ)⁻¹ • (u - J v)
  have hk : k + k = u - J v := by
    dsimp only [k]
    rw [← smul_add, half_real]
  have hrel := congrArg J hk
  rw [map_add, map_sub, sq, sub_neg_eq_add] at hrel
  refine ⟨vec k.val (J k).val, (mem_antiVertical D J sq _).mpr ⟨k,rfl⟩,
    (mem_antiVertical D J sq _).mpr ⟨k - u, ?_⟩⟩
  apply vec_ext
  · rfl
  · have h : -(J k - v) = J (k - u) := by
      rw [map_sub]
      calc
        -(J k - v) = J k + v - (J k + J k) := by abel
        _ = J k - J u := by
          rw [hrel]
          abel
    exact congrArg (fun t : D.ker => t.val) h

/-- The two prescribed unbarred coefficient blocks are expressed
intrinsically by these two quotient equalities. -/
def Fits (A : Submodule ℂ (CVec E)) (p q w : CVec E) : Prop :=
  w - p ∈ A ∧ barV w - q ∈ A

lemma fits_unique {p q w z : CVec E}
    (h : Fits (antiVertical D J sq) p q w)
    (k : Fits (antiVertical D J sq) p q z) : w = z := by
  apply sub_eq_zero.mp
  apply vertical_disjoint D J sq
  · rw [show w - z = (w - p) - (z - p) by abel]
    exact (antiVertical D J sq).sub_mem h.1 k.1
  · rw [barV_sub, show barV w - barV z =
      (barV w - q) - (barV z - q) by abel]
    exact (antiVertical D J sq).sub_mem h.2 k.2

lemma fits_exists (p q : CVec E) (h : cMap D (barV q) = cMap D p) :
    ∃ w, Fits (antiVertical D J sq) p q w := by
  obtain ⟨v,hv,hk⟩ := vertical_split D J sq (barV q - p)
    (by rw [map_sub, h, sub_self])
  refine ⟨v + p, ?_, ?_⟩
  · rw [show v + p - p = v by abel]
    exact hv
  · rw [show v - (barV q - p) = v + p - barV q by abel,
      barV_sub, barV_barV] at hk
    exact hk

/-- An adapted fiber coordinate annihilates the conjugate vertical
space. The differential L will be the real manifold differential
of a fiber coordinate, including a coordinate in a second chart. -/
lemma read_same {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V]
    (L : E →ₗ[ℝ] V)
    (hL : ∀ v : D.ker, L (J v).val = Complex.I • L v.val)
    (z w : CVec E) (h : z - w ∈ antiVertical D J sq) :
    readCoord L z = readCoord L w := by
  obtain ⟨v,hv⟩ := (mem_antiVertical D J sq _).mp h
  have e : z = vec v.val (J v).val + w := sub_eq_iff_eq_add.mp hv
  unfold readCoord
  apply congrArg (fun y : V => (2 : ℂ)⁻¹ • y)
  rw [e]
  change L (v.val + vr w) + Complex.I • L ((J v).val + vi w) = _
  rw [map_add, map_add, hL, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
  abel

lemma quotient_eq_iff (A : Submodule ℂ (CVec E)) (z w : CVec E) :
    A.mkQ z = A.mkQ w ↔ z - w ∈ A := by
  rw [← sub_eq_zero, ← map_sub]
  change z - w ∈ LinearMap.ker A.mkQ ↔ z - w ∈ A
  rw [Submodule.ker_mkQ]

variable [Module ℂ B]

/-- Uniqueness of the two coefficient blocks gives complex linearity
of their assembly and makes the construction intrinsic. -/
lemma assemble_linear (p : B →ₗ[ℂ] CVec E) (q : Conj B →ₗ[ℂ] CVec E)
    (hp : ∀ b, cMap D (p b) = incl10 b)
    (hq : ∀ b, cMap D (q (toConj b)) = incl01 b) :
    ∃ r : B →ₗ[ℂ] CVec E, ∀ b,
      Fits (antiVertical D J sq) (p b) (q (toConj b)) (r b) := by
  have ex (b : B) : ∃ z, Fits (antiVertical D J sq) (p b) (q (toConj b)) z := by
    apply fits_exists D J sq
    calc
      cMap D (barV (q (toConj b))) = barV (cMap D (q (toConj b))) := cMap_barV D _
      _ = barV (incl01 b) := congrArg barV (hq b)
      _ = incl10 b := rfl
      _ = cMap D (p b) := (hp b).symm
  let R := fun b : B => Classical.choose (ex b)
  let A := antiVertical D J sq
  have hR (b : B) : Fits A (p b) (q (toConj b)) (R b) :=
    Classical.choose_spec (ex b)
  refine ⟨{ toFun := R
            map_add' := ?_
            map_smul' := ?_ }, hR⟩
  · intro b c
    apply fits_unique D J sq (hR (b + c))
    constructor
    · rw [map_add, show R b + R c - (p b + p c) =
        (R b - p b) + (R c - p c) by abel]
      exact A.add_mem (hR b).1 (hR c).1
    · change barV (R b + R c) - q (toConj b + toConj c) ∈ A
      rw [barV_add, map_add, show barV (R b) + barV (R c) -
        (q (toConj b) + q (toConj c)) =
        (barV (R b) - q (toConj b)) + (barV (R c) - q (toConj c)) by abel]
      exact A.add_mem (hR b).2 (hR c).2
  · intro c b
    change R (c • b) = c • R b
    apply fits_unique D J sq (hR (c • b))
    constructor
    · rw [map_smul, ← smul_sub]
      exact A.smul_mem c (hR b).1
    · have hc : toConj (c • b) = (starRingEnd ℂ c) • toConj b := by
        change toConj (c • b) = toConj ((starRingEnd ℂ (starRingEnd ℂ c)) • b)
        simp only [starRingEnd_apply, star_star]
      rw [barV_smul, hc, map_smul, ← smul_sub]
      exact A.smul_mem (starRingEnd ℂ c) (hR b).2

/-- The Dolbeault operator is the quotient of the given (0,1)-lift. -/
def quotientLift (A : Submodule ℂ (CVec E)) (q : Conj B →ₗ[ℂ] CVec E) :=
  A.mkQ.comp q

/-- Inverse image of the range of the quotient splitting. -/
def preimage01 (A : Submodule ℂ (CVec E)) (q : Conj B →ₗ[ℂ] CVec E) :
    Submodule ℂ (CVec E) :=
  (LinearMap.range (quotientLift A q)).comap A.mkQ

omit [Module ℝ B] in
lemma mem_preimage01 (A : Submodule ℂ (CVec E))
    (q : Conj B →ₗ[ℂ] CVec E) (z : CVec E) :
    z ∈ preimage01 A q ↔ ∃ b : B, z - q (toConj b) ∈ A := by
  change (∃ a : Conj B, A.mkQ (q a) = A.mkQ z) ↔ _
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨ofConj a, (quotient_eq_iff A z (q a)).mp ha.symm⟩
  · rintro ⟨b,hb⟩
    exact ⟨toConj b, ((quotient_eq_iff A z (q (toConj b))).mpr hb).symm⟩

lemma over01 (q : Conj B →ₗ[ℂ] CVec E)
    (hq : ∀ b, cMap D (q (toConj b)) = incl01 b)
    (b : B) (z : CVec E) (h : z - q (toConj b) ∈ antiVertical D J sq) :
    cMap D z = incl01 b := by
  have ht := vertical_killed D J sq _ h
  rw [map_sub, sub_eq_zero, hq b] at ht
  exact ht

lemma canonical_representative (q : Conj B →ₗ[ℂ] CVec E)
    (hq : ∀ b, cMap D (q (toConj b)) = incl01 b)
    (z : CVec E) (hz : z ∈ preimage01 (antiVertical D J sq) q) :
    z - q (toConj (D (vr z))) ∈ antiVertical D J sq := by
  obtain ⟨b,hb⟩ := (mem_preimage01 _ q z).mp hz
  have he : D (vr z) = b := congrArg vr (over01 D J sq q hq b z hb)
  rw [he]
  exact hb

/-- K is the real almost complex structure associated to the
quotient splitting. Its negative-i eigenspace is the inverse image
of the range of that splitting. -/
def InducedBy (q : Conj B →ₗ[ℂ] CVec E) (K : E →ₗ[ℝ] E) : Prop :=
  (∀ t, K (K t) = -t) ∧
  (∀ t, D (K t) = Complex.I • D t) ∧
  (∀ v : D.ker, K v.val = (J v).val) ∧
  ∀ z, z ∈ preimage01 (antiVertical D J sq) q ↔ vi z = K (vr z)

lemma induced_exists (q : Conj B →ₗ[ℂ] CVec E)
    (hq : ∀ b, cMap D (q (toConj b)) = incl01 b) :
    ∃ K : E →ₗ[ℝ] E, InducedBy D J sq q K := by
  let A := antiVertical D J sq
  let W := preimage01 A q
  have hz0 (z : CVec E) (hz : z ∈ W) (hr : vr z = 0) : vi z = 0 := by
    have h := canonical_representative D J sq q hq z hz
    rw [hr, map_zero] at h
    change z - q 0 ∈ A at h
    rw [map_zero, sub_zero] at h
    obtain ⟨v,rfl⟩ := (mem_antiVertical D J sq _).mp h
    have hv : v = 0 := Subtype.ext hr
    subst v
    exact congrArg (fun t : D.ker => t.val) (map_zero J)
  have total (u : E) : ∃ v : E, vec u v ∈ W := by
    let z := q (toConj (D u))
    have hd : D (vr z) = D u := congrArg vr (hq (D u))
    let k : D.ker := ⟨u - vr z, by
      change D (u - vr z) = 0
      rw [map_sub, hd, sub_self]⟩
    refine ⟨vi z + (J k).val, (mem_preimage01 A q _).mpr
      ⟨D u, (mem_antiVertical D J sq _).mpr ⟨k, ?_⟩⟩⟩
    apply vec_ext
    · rfl
    · change vi z + (J k).val - vi z = (J k).val
      abel
  let L := fun u : E => Classical.choose (total u)
  have hL (u : E) : vec u (L u) ∈ W := Classical.choose_spec (total u)
  have graph (z : CVec E) : z ∈ W ↔ vi z = L (vr z) := by
    constructor
    · intro hz
      apply sub_eq_zero.mp
      exact hz0 (z - vec (vr z) (L (vr z)))
        (W.sub_mem hz (hL (vr z))) (sub_self (vr z))
    · intro hz
      have e : z = vec (vr z) (L (vr z)) := vec_ext rfl hz
      rw [e]
      exact hL _
  let K : E →ₗ[ℝ] E :=
    { toFun := L
      map_add' := fun u v => ((graph _).mp (W.add_mem (hL u) (hL v))).symm
      map_smul' := by
        intro r u
        change L (r • u) = r • L u
        have h := ((graph _).mp (W.smul_mem (r : ℂ) (hL u))).symm
        rw [vr_smul, vi_smul] at h
        simpa using h }
  refine ⟨K, ?_, ?_, ?_, graph⟩
  · intro u
    change L (L u) = -u
    have h := ((graph _).mp (W.smul_mem (-Complex.I) (hL u))).symm
    rw [vr_smul, vi_smul] at h
    simpa using h
  · intro u
    have h := canonical_representative D J sq q hq (vec u (L u)) (hL u)
    exact congrArg vi (over01 D J sq q hq (D u) (vec u (L u)) h)
  · intro v
    have h : vec v.val (J v).val ∈ W := by
      apply (mem_preimage01 A q _).mpr
      refine ⟨0, ?_⟩
      change vec v.val (J v).val - q 0 ∈ A
      rw [map_zero, sub_zero]
      exact (mem_antiVertical D J sq _).mpr ⟨v,rfl⟩
    exact ((graph _).mp h).symm

lemma vertical_characterization (q : Conj B →ₗ[ℂ] CVec E)
    (hq : ∀ b, cMap D (q (toConj b)) = incl01 b)
    (K : E →ₗ[ℝ] E) (hK : InducedBy D J sq q K) (z : CVec E) :
    z ∈ antiVertical D J sq ↔ cMap D z = 0 ∧ vi z = K (vr z) := by
  constructor
  · intro hz
    refine ⟨vertical_killed D J sq z hz, ?_⟩
    obtain ⟨v,rfl⟩ := (mem_antiVertical D J sq z).mp hz
    exact (hK.2.2.1 v).symm
  · rintro ⟨hd,he⟩
    have h := canonical_representative D J sq q hq z ((hK.2.2.2 z).mpr he)
    have hr : D (vr z) = 0 := congrArg vr hd
    rw [hr] at h
    change z - q 0 ∈ antiVertical D J sq at h
    rw [map_zero, sub_zero] at h
    exact h

end Vertical

universe v

/-- The real tangent space of the total manifold. -/
abbrev RealT (B V : Type v) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type*} [TopologicalSpace X] [ChartedSpace (B × V) X] (x : X) :=
  TangentSpace 𝓘(ℝ, B × V) x

end NzLean.DifferentialGeometry.Bundle214
end
