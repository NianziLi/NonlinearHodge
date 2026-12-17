import ComplexFiberBundle.Geometry.DolbeaultOperators.QuotientDolbeaultCorrespondence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

open Set Filter
open scoped Topology ContDiff Manifold BigOperators
open NonlinearHodge.PaperGeometry.ComplexConnections

namespace NzLean.ComplexGeometry

universe u v w

namespace AdaptedLifts

/- Li–Sheng, arXiv:2602.13838v3, §2, Connections, the existence
step of Lemma 2.9 near line 535 and the conjugate tangent sequence
in the subsequent definition of purity.

The tangent coordinates used below come from adapted charts on the
manifolds themselves. The pointwise choice of coordinates may vary
with the center. Smoothness is checked in each fixed chart using the
derivatives of the actual coordinate changes. -/

abbrev BVec (n : ℕ) := Fin n → ℂ
abbrev TVec (n m : ℕ) := BVec n × BVec m

section Decomposition

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E]
  [IsScalarTower ℝ ℂ E] [AddCommGroup F] [Module ℝ F] [Module ℂ F]
  [IsScalarTower ℝ ℂ F]

lemma cast_smul (r : ℝ) (b : E) : (r : ℂ) • b = r • b := by
  change (algebraMap ℝ ℂ r) • b = r • b
  rw [IsScalarTower.algebraMap_smul]

lemma i_twice (b : E) : Complex.I • Complex.I • b = -b := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

lemma i_real (r : ℝ) (b : E) :
    Complex.I • (r • b) = r • Complex.I • b := by
  rw [← cast_smul r b, ← cast_smul r (Complex.I • b), smul_smul,
    smul_smul, mul_comm]

lemma expand_scalar (c : ℂ) (b : E) :
    c • b = c.re • b + c.im • Complex.I • b := by
  calc
    c • b = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • b := by
      rw [Complex.re_add_im]
    _ = _ := by rw [add_smul, mul_smul, cast_smul, cast_smul]

lemma half_twice (b : E) : (2 : ℝ)⁻¹ • (b + b) = b := by
  rw [← two_smul ℝ b, smul_smul,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]

/-- The complex-linear part of a real-linear map. -/
def holReal (R : E →ₗ[ℝ] F) : E →ₗ[ℝ] F where
  toFun b := (2 : ℝ)⁻¹ • (R b - Complex.I • R (Complex.I • b))
  map_add' b c := by
    simp only [map_add, smul_add, add_sub_add_comm]
  map_smul' r b := by
    change (2 : ℝ)⁻¹ • (R (r • b) - Complex.I • R (Complex.I • (r • b))) =
      r • ((2 : ℝ)⁻¹ • (R b - Complex.I • R (Complex.I • b)))
    rw [i_real r b, map_smul R r b, map_smul R r (Complex.I • b),
      i_real, ← smul_sub, smul_comm]

lemma holReal_i (R : E →ₗ[ℝ] F) (b : E) :
    holReal R (Complex.I • b) = Complex.I • holReal R b := by
  change (2 : ℝ)⁻¹ • (R (Complex.I • b) -
    Complex.I • R (Complex.I • Complex.I • b)) =
      Complex.I • ((2 : ℝ)⁻¹ • (R b - Complex.I • R (Complex.I • b)))
  rw [i_twice, map_neg, smul_neg, sub_neg_eq_add, i_real, smul_sub,
    i_twice, sub_neg_eq_add, add_comm]

def holPart (R : E →ₗ[ℝ] F) : E →ₗ[ℂ] F where
  toFun := holReal R
  map_add' := map_add (holReal R)
  map_smul' c b := by
    change holReal R (c • b) = c • holReal R b
    rw [expand_scalar c b, expand_scalar c (holReal R b), map_add,
      map_smul, map_smul, holReal_i]

lemma holPart_apply (R : E →ₗ[ℝ] F) (b : E) :
    holPart R b = (2 : ℝ)⁻¹ • (R b - Complex.I • R (Complex.I • b)) := rfl

lemma holPart_of_i (R : E →ₗ[ℝ] F)
    (h : ∀ b, R (Complex.I • b) = Complex.I • R b) (b : E) :
    holPart R b = R b := by
  rw [holPart_apply, h, i_twice, sub_neg_eq_add, half_twice]

/-- The conjugate-linear part in the underlying real coordinates. -/
def antiPart (R : E →ₗ[ℝ] F) (b : E) : F :=
  (2 : ℝ)⁻¹ • (R b + Complex.I • R (Complex.I • b))

lemma parts (R : E →ₗ[ℝ] F) (b : E) :
    antiPart R b + holPart R b = R b := by
  unfold antiPart
  rw [holPart_apply, ← smul_add]
  rw [show R b + Complex.I • R (Complex.I • b) +
      (R b - Complex.I • R (Complex.I • b)) = R b + R b by abel]
  exact half_twice _

lemma antiPart_eq_sub (R : E →ₗ[ℝ] F) (b : E) :
    antiPart R b = R b - holPart R b :=
  eq_sub_iff_add_eq.mpr (parts R b)

lemma antiPart_eq_of_sub (R S : E →ₗ[ℝ] F) (b : E)
    (h : R (Complex.I • b) - S (Complex.I • b) = Complex.I • (R b - S b)) :
    antiPart R b = antiPart S b := by
  apply sub_eq_zero.mp
  unfold antiPart
  rw [← smul_sub, add_sub_add_comm, ← smul_sub, h, i_twice,
    add_neg_cancel, smul_zero]

lemma conj_real (r : ℝ) (b : E) :
    toConj (r • b) = (r : ℂ) • toConj b := by
  change toConj (r • b) = toConj (ofConj ((r : ℂ) • toConj b))
  rw [ofConj_smul, show starRingEnd ℂ (r : ℂ) = (r : ℂ) from
    Complex.conj_ofReal r, cast_smul] <;> rfl

lemma conj_i (b : E) :
    toConj (Complex.I • b) = (-Complex.I) • toConj b := by
  change toConj (Complex.I • b) =
    toConj (ofConj ((-Complex.I) • toConj b))
  rw [ofConj_smul, map_neg,
    show starRingEnd ℂ Complex.I = -Complex.I from Complex.conj_I,
    neg_neg] <;> rfl

end Decomposition

/-- Twice the real coordinate of a vector in the split complexification.
The imaginary coordinate is recovered by first multiplying by minus i. -/
def readReal {E : Type*} [AddCommGroup E] [Module ℂ E] :
    SplitComplexification E →+ E where
  toFun z := z.1 + ofConj z.2
  map_zero' := by
    change (0 : E) + 0 = 0
    exact add_zero _
  map_add' z w := by
    change z.1 + w.1 + (ofConj z.2 + ofConj w.2) =
      (z.1 + ofConj z.2) + (w.1 + ofConj w.2)
    abel

lemma readReal_weight {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Module ℂ E] [IsScalarTower ℝ ℂ E] (r : ℝ)
    (z : SplitComplexification E) :
    readReal ((r : ℂ) • z) = r • readReal z := by
  have hc : starRingEnd ℂ (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  change (r : ℂ) • z.1 + ofConj ((r : ℂ) • z.2) =
    r • (z.1 + ofConj z.2)
  rw [ofConj_smul,hc,cast_smul r z.1,cast_smul r (ofConj z.2),smul_add]

section Fibers

variable {n m : ℕ}

/-- In adapted coordinates the differential has the identity base minor.
Its equality with the derivative of the given map is proved below. -/
def pr (n m : ℕ) : TVec n m →ₗ[ℂ] BVec n :=
  LinearMap.fst ℂ (BVec n) (BVec m)

lemma pr_surjective (n m : ℕ) : Function.Surjective (pr n m) :=
  fun b => ⟨(b,0),rfl⟩

abbrev QOp (n m : ℕ) := QuotientOperator (pr n m) (pr_surjective n m)

abbrev Lift (n m : ℕ) :=
  Conj (BVec n) →ₗ[ℂ] SplitComplexification (TVec n m)

abbrev Vbar (n m : ℕ) := LinearMap.ker (quotientProjection (pr n m))

/-- The associated (0,1)-space from the project's quotient correspondence. -/
def Ebar (d : QOp n m) : Submodule ℂ (SplitComplexification (TVec n m)) :=
  ((quotientOperatorEquiv (pr n m) (pr_surjective n m) d).inducedSpace
    (pr n m) (pr_surjective n m)).space

def down (n m : ℕ) : SplitComplexification (TVec n m) →ₗ[ℂ] Conj (BVec n) :=
  (LinearMap.snd ℂ (BVec n) (Conj (BVec n))).comp (projection (pr n m))

def restricted (d : QOp n m) : ↥(Ebar d) →ₗ[ℂ] Conj (BVec n) :=
  (down n m).comp (Ebar d).subtype

def Projects (h : Lift n m) : Prop :=
  ∀ b, projection (pr n m) (h b) = (0,b)

def Represents (d : QOp n m) (h : Lift n m) : Prop :=
  ∀ b, (Vbar n m).mkQ (h b) = d.val b

def Right (d : QOp n m) (h : Lift n m) : Prop :=
  ∀ b, h b ∈ Ebar d ∧ down n m (h b) = b

lemma vertical_iff (z : SplitComplexification (TVec n m)) :
    z ∈ Vbar n m ↔ z.1 = 0 ∧ (ofConj z.2).1 = 0 := by
  change (z.1,toConj ((ofConj z.2).1)) =
    ((0 : TVec n m),toConj (0 : BVec n)) ↔ _
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    have h₃ := congrArg (fun b : Conj (BVec n) => ofConj b) h₂
    exact ⟨h₁,h₃⟩
  · rintro ⟨h,k⟩
    rw [h,k]

lemma class_spec (d : QOp n m) (z : SplitComplexification (TVec n m))
    (b : Conj (BVec n)) (h : (Vbar n m).mkQ z = d.val b) :
    z ∈ Ebar d ∧ projection (pr n m) z = (0,b) := by
  constructor
  · unfold Ebar
    rw [← inverseImage_quotientOperator (pr n m) (pr_surjective n m) d]
    exact ⟨b,h.symm⟩
  · rw [← quotientToBase_mk (pr n m) (pr_surjective n m) z,h]
    exact d.property b

lemma class_of_mem (d : QOp n m) (z : SplitComplexification (TVec n m))
    (hz : z ∈ Ebar d) :
    (Vbar n m).mkQ z = d.val (down n m z) := by
  unfold Ebar at hz
  rw [← inverseImage_quotientOperator (pr n m) (pr_surjective n m) d] at hz
  obtain ⟨b,hb⟩ := hz
  have he := congrArg Prod.snd (class_spec d z b hb.symm).2
  change down n m z = b at he
  rw [he]
  exact hb.symm

lemma right_iff (d : QOp n m) (h : Lift n m) :
    Right d h ↔ Represents d h := by
  constructor
  · intro hh b
    rw [class_of_mem d _ (hh b).1,(hh b).2]
  · intro hh b
    have he := class_spec d _ b (hh b)
    have hb := congrArg Prod.snd he.2
    exact ⟨he.1,hb⟩

/-- The ambient-space formulation of a right inverse is equivalent to
an actual complex-linear splitting with codomain the associated space. -/
lemma right_iff_splitting (d : QOp n m) (h : Lift n m) :
    Right d h ↔ ∃ L : Conj (BVec n) →ₗ[ℂ] ↥(Ebar d),
      Function.RightInverse L (restricted d) ∧ ∀ b, (L b).val = h b := by
  constructor
  · intro hh
    exact ⟨h.codRestrict (Ebar d) (fun b => (hh b).1),
      fun b => (hh b).2,fun b => rfl⟩
  · rintro ⟨L,hl,he⟩ b
    rw [← he b]
    exact ⟨(L b).property,hl b⟩

lemma represents_projects {d : QOp n m} {h : Lift n m}
    (hh : Represents d h) : Projects h :=
  fun b => (class_spec d _ b (hh b)).2

lemma restricted_kernel (d : QOp n m) :
    (LinearMap.ker (restricted d)).map (Ebar d).subtype = Vbar n m := by
  apply Submodule.ext
  intro z
  constructor
  · rintro ⟨u,hu,rfl⟩
    change down n m u.val = 0 at hu
    have h := congrArg (quotientEquiv (pr n m) (pr_surjective n m))
      (class_of_mem d u.val u.property)
    simp only [hu,map_zero] at h
    exact h
  · intro hz
    have he : (Vbar n m).mkQ z = d.val 0 := by
      apply (quotientEquiv (pr n m) (pr_surjective n m)).injective
      simp only [map_zero]
      exact hz
    have h := class_spec d z 0 he
    have hp := congrArg Prod.snd h.2
    exact ⟨⟨z,h.1⟩,hp,rfl⟩

/-- Choose the free conjugate column of a representative. The first
projection here is from E × conjugate B, the actual quotient coordinates. -/
def column (d : QOp n m) (k : BVec n →ₗ[ℂ] TVec n m) : Lift n m :=
  ((LinearMap.fst ℂ (TVec n m) (Conj (BVec n))).comp
    (quotientOperatorEquiv (pr n m) (pr_surjective n m) d).val).prod
      ((LinearMap.snd ℂ (TVec n m) (Conj (TVec n m))).comp
        ((projection k).comp (LinearMap.inr ℂ (BVec n) (Conj (BVec n)))))

lemma column_represents (d : QOp n m) (k : BVec n →ₗ[ℂ] TVec n m)
    (hk : ∀ b, pr n m (k b) = b) : Represents d (column d k) := by
  intro b
  apply (quotientEquiv (pr n m) (pr_surjective n m)).injective
  apply Prod.ext
  · rfl
  · change toConj (pr n m (k (ofConj b))) =
      ((quotientOperatorEquiv (pr n m) (pr_surjective n m) d).val b).2
    rw [hk]
    exact ((quotientOperatorEquiv (pr n m) (pr_surjective n m) d).property.2 b).symm

/-- A pointwise representative used to read the quotient coefficients. -/
def standardLift (d : QOp n m) : Lift n m :=
  column d (LinearMap.inl ℂ (BVec n) (BVec m))

lemma standard_represents (d : QOp n m) : Represents d (standardLift d) :=
  column_represents d _ (fun _ => rfl)

lemma restricted_surjective (d : QOp n m) : Function.Surjective (restricted d) := by
  intro b
  have h := (right_iff d (standardLift d)).mpr (standard_represents d) b
  exact ⟨⟨standardLift d b,h.1⟩,h.2⟩

lemma common_components {d : QOp n m} {h k : Lift n m}
    (hh : Represents d h) (hk : Represents d k) (b : Conj (BVec n)) :
    (h b).1 = (k b).1 ∧ (ofConj (h b).2).1 = (ofConj (k b).2).1 := by
  have he := congrArg (quotientEquiv (pr n m) (pr_surjective n m))
    ((hh b).trans (hk b).symm)
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  have h₃ := congrArg (fun u : Conj (BVec n) => ofConj u) h₂
  exact ⟨h₁,h₃⟩

/-- Evaluate the corresponding real lift on the real base tangent. -/
def realLift (h : Lift n m) : BVec n →ₗ[ℝ] TVec n m where
  toFun b := readReal (h (toConj b))
  map_add' b c := by
    change readReal (h (toConj b + toConj c)) =
      readReal (h (toConj b)) + readReal (h (toConj c))
    rw [map_add,map_add]
  map_smul' r b := by
    change readReal (h (toConj (r • b))) = r • readReal (h (toConj b))
    rw [conj_real,map_smul,readReal_weight]

lemma realLift_column (d : QOp n m) (k : BVec n →ₗ[ℂ] TVec n m) (b : BVec n) :
    realLift (column d k) b =
      ((quotientOperatorEquiv (pr n m) (pr_surjective n m) d).val (toConj b)).1 + k b :=
  rfl

lemma realLift_base (h : Lift n m) (hp : Projects h) (b : BVec n) :
    (realLift h b).1 = b := by
  have h₁ := congrArg Prod.fst (hp (toConj b))
  have hs := congrArg Prod.snd (hp (toConj b))
  have h₂ := congrArg (fun u : Conj (BVec n) => ofConj u) hs
  change ((h (toConj b)).1).1 = 0 at h₁
  change (ofConj (h (toConj b)).2).1 = b at h₂
  change ((h (toConj b)).1).1 + (ofConj (h (toConj b)).2).1 = b
  rw [h₁,h₂,zero_add]

lemma second_i (h : Lift n m) (b : BVec n) :
    ofConj (h (toConj (Complex.I • b))).2 =
      Complex.I • ofConj (h (toConj b)).2 := by
  rw [conj_i,map_smul]
  change ofConj ((-Complex.I) • (h (toConj b)).2) = _
  rw [ofConj_smul,map_neg,
    show starRingEnd ℂ Complex.I = -Complex.I from Complex.conj_I,neg_neg]

/-- Recover both complexified components of a lift from its real evaluation. -/
lemma read_components (h : Lift n m) (b : BVec n) :
    antiPart (realLift h) b = (h (toConj b)).1 ∧
    holPart (realLift h) b = ofConj (h (toConj b)).2 := by
  let z := h (toConj b)
  have he : Complex.I • realLift h (Complex.I • b) = z.1 - ofConj z.2 := by
    change Complex.I • ((h (toConj (Complex.I • b))).1 +
      ofConj (h (toConj (Complex.I • b))).2) = _
    rw [second_i,conj_i,map_smul]
    change Complex.I • ((-Complex.I) • z.1 + Complex.I • ofConj z.2) = _
    rw [smul_add,neg_smul,smul_neg,i_twice,i_twice,neg_neg,sub_eq_add_neg]
  have h₁ : antiPart (realLift h) b = z.1 := by
    unfold antiPart
    rw [he]
    change (2 : ℝ)⁻¹ • (z.1 + ofConj z.2 + (z.1 - ofConj z.2)) = z.1
    rw [show z.1 + ofConj z.2 + (z.1 - ofConj z.2) = z.1 + z.1 by abel]
    exact half_twice _
  have h₂ := parts (realLift h) b
  rw [h₁] at h₂
  change z.1 + holPart (realLift h) b = z.1 + ofConj z.2 at h₂
  exact ⟨h₁,add_left_cancel h₂⟩

lemma represents_iff_center (d : QOp n m) (h : Lift n m) (hp : Projects h) :
    Represents d h ↔ ∀ b : BVec n,
      (antiPart (realLift h) b).2 = (antiPart (realLift (standardLift d)) b).2 := by
  constructor
  · intro hh b
    rw [(read_components h b).1,(read_components (standardLift d) b).1]
    exact congrArg Prod.snd (common_components hh (standard_represents d) (toConj b)).1
  · intro ha b
    have he := (hp b).trans (represents_projects (standard_represents d) b).symm
    have hfst := congrArg Prod.fst he
    have hsnd := congrArg Prod.snd he
    rw [← standard_represents d b]
    apply (quotientEquiv (pr n m) (pr_surjective n m)).injective
    apply Prod.ext
    · change (h b).1 = (standardLift d b).1
      apply Prod.ext
      · exact hfst
      · have e := ha (ofConj b)
        rw [(read_components h (ofConj b)).1,
          (read_components (standardLift d) (ofConj b)).1] at e
        exact e
    · exact hsnd

lemma difference_vertical {d : QOp n m} {h k : Lift n m}
    (hh : Represents d h) (hk : Represents d k) (b : BVec n) :
    (realLift h b - realLift k b).1 = 0 ∧
    realLift h (Complex.I • b) - realLift k (Complex.I • b) =
      Complex.I • (realLift h b - realLift k b) := by
  have hd (v : BVec n) : realLift h v - realLift k v =
      ofConj (h (toConj v)).2 - ofConj (k (toConj v)).2 := by
    change (h (toConj v)).1 + ofConj (h (toConj v)).2 -
      ((k (toConj v)).1 + ofConj (k (toConj v)).2) = _
    rw [(common_components hh hk (toConj v)).1]
    abel
  constructor
  · rw [hd]
    change (ofConj (h (toConj b)).2).1 - (ofConj (k (toConj b)).2).1 = 0
    exact sub_eq_zero.mpr (common_components hh hk (toConj b)).2
  · rw [hd (Complex.I • b),hd b,second_i,second_i,smul_sub]

end Fibers

section FrameAlgebra

variable {n m : ℕ}

abbrev Jacobian (n m : ℕ) := TVec n m →L[ℝ] TVec n m

def basePart (A : Jacobian n m) : BVec n →ₗ[ℝ] BVec n :=
  (LinearMap.fst ℝ (BVec n) (BVec m)).comp
    (A.toLinearMap.comp (LinearMap.inl ℝ (BVec n) (BVec m)))

/-- These properties are proved below for derivatives of adapted changes. -/
structure Blocks (A : Jacobian n m) : Prop where
  first : ∀ v, (A v).1 = basePart A v.1
  base_i : ∀ b, basePart A (Complex.I • b) = Complex.I • basePart A b
  fiber_i : ∀ v, A (0,Complex.I • v) = Complex.I • A (0,v)

lemma vertical_first {A : Jacobian n m} (hA : Blocks A) (v : BVec m) :
    (A (0,v)).1 = 0 :=
  (hA.first (0,v)).trans (map_zero (basePart A))

lemma vertical_complex {A : Jacobian n m} (hA : Blocks A)
    (c : ℂ) (v : BVec m) : A (0,c • v) = c • A (0,v) := by
  let L := A.toLinearMap.comp (LinearMap.inr ℝ (BVec n) (BVec m))
  have he (u : BVec m) : holPart L u = A (0,u) :=
    holPart_of_i L (fun w => hA.fiber_i w) u
  have h := map_smul (holPart L) c v
  rw [he,he] at h
  exact h

/-- Transport into a fixed adapted coordinate system. The map A acts on
the real total tangent and C changes the input back to the centered
base coordinates. -/
def reframe (A C : Jacobian n m) (h : Lift n m) : BVec n →ₗ[ℝ] TVec n m :=
  (A.toLinearMap.comp (realLift h)).comp (basePart C)

/-- The components of the complexified real derivative can be read by
applying A to the real and imaginary coordinates of the vector. -/
lemma reframe_components (A C : Jacobian n m) (hc : Blocks C)
    (h : Lift n m) (b : BVec n) :
    (antiPart (reframe A C h) b,toConj (holPart (reframe A C h) b)) =
      let z := h (toConj (basePart C b))
      let r := A (readReal z)
      let s := A (readReal ((-Complex.I) • z))
      ((2 : ℝ)⁻¹ • (r + Complex.I • s),
        toConj ((2 : ℝ)⁻¹ • (r - Complex.I • s))) := by
  have he : reframe A C h (Complex.I • b) =
      A (readReal ((-Complex.I) • h (toConj (basePart C b)))) := by
    change A (readReal (h (toConj (basePart C (Complex.I • b))))) = _
    rw [hc.base_i,conj_i,map_smul]
  unfold antiPart
  rw [holPart_apply,he] <;> rfl

/-- The discarded difference between representatives is complex-linear
and vertical. Thus the quotient coefficient is independent of the
representative in every adapted chart. -/
lemma reframe_independent (A C : Jacobian n m) (ha : Blocks A) (hc : Blocks C)
    {d : QOp n m} {h k : Lift n m} (hh : Represents d h) (hk : Represents d k)
    (b : BVec n) : antiPart (reframe A C h) b = antiPart (reframe A C k) b := by
  let u := realLift h (basePart C b) - realLift k (basePart C b)
  have hv : u = (0,u.2) := Prod.ext (difference_vertical hh hk (basePart C b)).1 rfl
  have he : A (Complex.I • u) = Complex.I • A u := by
    rw [hv]
    change A (Complex.I • (0 : BVec n),Complex.I • u.2) = Complex.I • A (0,u.2)
    rw [smul_zero]
    exact ha.fiber_i _
  have hs (v : BVec n) : reframe A C h v - reframe A C k v =
      A (realLift h (basePart C v) - realLift k (basePart C v)) :=
    (map_sub A _ _).symm
  apply antiPart_eq_of_sub
  rw [hs (Complex.I • b),hs b,hc.base_i,
    (difference_vertical hh hk (basePart C b)).2]
  exact he

/-- In an adapted frame the maximal base minor is the identity. Removing
the complex-linear vertical part sets the free conjugate-vertical
column equal to zero in this frame. -/
def correction (A : Jacobian n m) (d : QOp n m) : BVec n →ₗ[ℂ] BVec m :=
  (LinearMap.snd ℂ (BVec n) (BVec m)).comp
    (holPart (A.toLinearMap.comp (realLift (standardLift d))))

def correctedColumn (A C : Jacobian n m) (d : QOp n m) :
    BVec n →ₗ[ℂ] TVec n m :=
  LinearMap.inl ℂ (BVec n) (BVec m) -
    (holPart (C.toLinearMap.comp (LinearMap.inr ℝ (BVec n) (BVec m)))).comp
      (correction A d)

def candidate (A C : Jacobian n m) (d : QOp n m) : Lift n m :=
  column d (correctedColumn A C d)

lemma correctedColumn_apply (A C : Jacobian n m) (hc : Blocks C)
    (d : QOp n m) (b : BVec n) :
    correctedColumn A C d b = (b,0) - C (0,correction A d b) := by
  let L := C.toLinearMap.comp (LinearMap.inr ℝ (BVec n) (BVec m))
  change (b,0) - holPart L (correction A d b) = _
  rw [holPart_of_i L (fun v => hc.fiber_i v)] <;> rfl

lemma candidate_represents (A C : Jacobian n m) (hc : Blocks C)
    (d : QOp n m) : Represents d (candidate A C d) := by
  apply column_represents d (correctedColumn A C d)
  intro b
  rw [correctedColumn_apply A C hc]
  change b - (C (0,correction A d b)).1 = b
  rw [vertical_first hc,sub_zero]

lemma candidate_real (A C : Jacobian n m) (hc : Blocks C)
    (d : QOp n m) (b : BVec n) :
    realLift (candidate A C d) b =
      realLift (standardLift d) b - C (0,correction A d b) := by
  unfold candidate standardLift
  rw [realLift_column,realLift_column,correctedColumn_apply A C hc,add_sub_assoc]
  <;> rfl

lemma candidate_frame (A C : Jacobian n m) (ha : Blocks A) (hc : Blocks C)
    (inv : ∀ v, A (C v) = v) (d : QOp n m) (b : BVec n) :
    reframe A C (candidate A C d) b =
      (b,(antiPart (reframe A C (standardLift d)) b).2) := by
  let R := A.toLinearMap.comp (realLift (standardLift d))
  have hb : basePart A (basePart C b) = b :=
    (ha.first (C (b,0))).symm.trans (congrArg Prod.fst (inv (b,0)))
  have h₁ : (R (basePart C b)).1 = b := by
    change (A (realLift (standardLift d) (basePart C b))).1 = b
    rw [ha.first,realLift_base _ (represents_projects (standard_represents d)),hb]
  have h₂ : correction A d (basePart C b) = (holPart (R.comp (basePart C)) b).2 := by
    change (holPart R (basePart C b)).2 = _
    rw [holPart_apply,holPart_apply]
    simp only [LinearMap.comp_apply,hc.base_i]
  change A (realLift (candidate A C d) (basePart C b)) = _
  rw [candidate_real A C hc,map_sub,inv]
  change R (basePart C b) - (0,correction A d (basePart C b)) =
    (b,(antiPart (R.comp (basePart C)) b).2)
  rw [h₂,antiPart_eq_sub]
  apply Prod.ext
  · change (R (basePart C b)).1 - 0 = b
    rw [sub_zero,h₁]
  · rfl

end FrameAlgebra

end AdaptedLifts
end NzLean.ComplexGeometry
end
