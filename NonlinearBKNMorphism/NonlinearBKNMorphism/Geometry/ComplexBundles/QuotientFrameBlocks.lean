import NonlinearBKNMorphism.Geometry.ComplexBundles.ComplexFrameAlgebra
import NonlinearBKNMorphism.Geometry.ComplexBundles.SmoothLinearSystems
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

noncomputable section
open Set
open scoped BigOperators

namespace ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

open NzLean.DifferentialGeometry.Bundle214
open FrameAlgebra

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/- Li–Sheng, arXiv:2602.13838v3, §2, the quotient exact sequence
preceding Lemma 2.4. The conjugate subspace is the denominator of the
quotient. Its coordinate block is eliminated by the quotient map. -/

variable {m n : ℕ}

section Linear

variable {M : Type*} {N : Type*} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N]

/-- Extend the inverse by zero away from the locus of bijectivity. -/
def decode (L : M →ₗ[ℂ] N) : N →ₗ[ℂ] M := by
  classical
  exact if h : Function.Bijective L then
    (LinearEquiv.ofBijective L h).symm.toLinearMap else 0

theorem decode_apply {L : M →ₗ[ℂ] N} (h : Function.Bijective L) (v : M) :
    decode L (L v) = v := by
  classical
  unfold decode
  rw [dite_eq_left h]
  exact (LinearEquiv.ofBijective L h).symm_apply_apply v

theorem apply_decode {L : M →ₗ[ℂ] N} (h : Function.Bijective L) (v : N) :
    L (decode L v) = v := by
  classical
  unfold decode
  rw [dite_eq_left h]
  exact (LinearEquiv.ofBijective L h).apply_symm_apply v

end Linear

section Complexification

variable {E : Type*} {G : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup G] [Module ℝ G]

theorem columns_unit (a : Fin m → CVec E) (i : Fin m) :
    frameMap a (unitColumn i) = a i := by
  change (∑ j, (if j = i then (1 : ℂ) else 0) • a j) = a i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [ite_eq_right hj, zero_smul]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem map_columns (L : CVec E →ₗ[ℂ] CVec G) (a : Fin m → CVec E) (c : Column m) :
    L (frameMap a c) = frameMap (fun i => L (a i)) c := by
  change L (∑ i, c i • a i) = ∑ i, c i • L (a i)
  simp only [map_sum, map_smul]

theorem realPart_scale (c : ℂ) (z : CVec E) :
    vr (c • z) = c.re • vr z - c.im • vi z := by
  rw [vr_smul]

theorem imagPart_scale (c : ℂ) (z : CVec E) :
    vi (c • z) = c.re • vi z + c.im • vr z := by
  rw [vi_smul]

theorem conjugate_zero : conjugateVec (0 : CVec E) = 0 := by
  apply vec_ext
  · rfl
  · exact (neg_zero : -(0 : E) = 0)

theorem conjugate_twice (z : CVec E) : conjugateVec (conjugateVec z) = z := by
  apply vec_ext
  · rfl
  · exact neg_neg (vi z)

theorem conjugate_add (a b : CVec E) :
    conjugateVec (a + b) = conjugateVec a + conjugateVec b := by
  apply vec_ext
  · rfl
  · change -(vi a + vi b) = -vi a + -vi b
    abel

theorem conjugate_scale (c : ℂ) (z : CVec E) :
    conjugateVec (c • z) = star c • conjugateVec z := by
  apply vec_ext
  · change vr (c • z) = vr (star c • conjugateVec z)
    rw [realPart_scale, realPart_scale]
    change c.re • vr z - c.im • vi z = c.re • vr z - (-c.im) • (-vi z)
    rw [neg_smul, smul_neg, neg_neg]
  · change -(vi (c • z)) = vi (star c • conjugateVec z)
    rw [imagPart_scale, imagPart_scale]
    change -(c.re • vi z + c.im • vr z) = c.re • (-vi z) + (-c.im) • vr z
    rw [smul_neg, neg_smul]
    abel

private def conjugation : CVec E →+ CVec E where
  toFun := conjugateVec
  map_zero' := conjugate_zero
  map_add' := conjugate_add

def starColumn (c : Column m) : Column m := fun i => star (c i)

theorem starColumn_twice (c : Column m) : starColumn (starColumn c) = c := by
  funext i
  exact star_star (c i)

theorem conjugate_columns (a : Fin m → CVec E) (c : Column m) :
    conjugateVec (frameMap a c) =
      frameMap (fun i => conjugateVec (a i)) (starColumn c) := by
  change conjugation (∑ i, c i • a i) = ∑ i, star (c i) • conjugateVec (a i)
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => conjugate_scale (c i) (a i))

/-- Complexification of a real differential in the project's CVec convention. -/
def complexExtension (L : E →ₗ[ℝ] G) : CVec E →ₗ[ℂ] CVec G where
  toFun := fun z => vec (L (vr z)) (L (vi z))
  map_add' := by
    intro a b
    apply vec_ext
    · exact map_add L (vr a) (vr b)
    · exact map_add L (vi a) (vi b)
  map_smul' := by
    intro c z
    change vec (L (vr (c • z))) (L (vi (c • z))) =
      c • vec (L (vr z)) (L (vi z))
    apply vec_ext
    · change L (vr (c • z)) = vr (c • vec (L (vr z)) (L (vi z)))
      simp only [realPart_scale, map_sub, map_smul] <;> rfl
    · change L (vi (c • z)) = vi (c • vec (L (vr z)) (L (vi z)))
      simp only [imagPart_scale, map_add, map_smul] <;> rfl

theorem extension_conjugate (L : E →ₗ[ℝ] G) (z : CVec E) :
    complexExtension L (conjugateVec z) = conjugateVec (complexExtension L z) := by
  apply vec_ext
  · rfl
  · exact map_neg L (vi z)

/-- The complex conjugate of the specified complex subspace. -/
def barred (K : Submodule ℂ (CVec E)) : Submodule ℂ (CVec E) where
  carrier := {z | conjugateVec z ∈ K}
  zero_mem' := by
    change conjugateVec (0 : CVec E) ∈ K
    rw [conjugate_zero]
    exact K.zero_mem
  add_mem' := by
    intro a b ha hb
    change conjugateVec (a + b) ∈ K
    rw [conjugate_add]
    exact K.add_mem ha hb
  smul_mem' := by
    intro c a ha
    change conjugateVec (c • a) ∈ K
    rw [conjugate_scale]
    exact K.smul_mem _ ha

theorem frame_mem_iff {K : Submodule ℂ (CVec E)} {a : Fin m → CVec E}
    (ha : IsComplexFrame (K : Set (CVec E)) a) (z : CVec E) :
    z ∈ K ↔ ∃ c, frameMap a c = z := by
  obtain ⟨_, _, hr⟩ := ha
  exact (Set.ext_iff.mp hr z).symm

/-- Restrict synthesis to the indicated subspace where the family is a frame. -/
def frameIn (K : Submodule ℂ (CVec E)) (a : Fin m → CVec E) : Column m →ₗ[ℂ] K := by
  classical
  exact if ha : IsComplexFrame (K : Set (CVec E)) a then
    (frameMap a).codRestrict K (fun c => (frame_mem_iff ha _).mpr ⟨c, rfl⟩)
    else 0

theorem frameIn_val {K : Submodule ℂ (CVec E)} {a : Fin m → CVec E}
    (ha : IsComplexFrame (K : Set (CVec E)) a) (c : Column m) :
    (frameIn K a c).val = frameMap a c := by
  classical
  simp only [frameIn, dite_eq_left ha] <;> rfl

theorem frameIn_bijective {K : Submodule ℂ (CVec E)} {a : Fin m → CVec E}
    (ha : IsComplexFrame (K : Set (CVec E)) a) : Function.Bijective (frameIn K a) := by
  have hi : Function.Injective (frameMap a) := ha.2.1
  constructor
  · intro c d h
    apply hi
    rw [← frameIn_val ha c, ← frameIn_val ha d, h]
  · intro z
    obtain ⟨c, hc⟩ := (frame_mem_iff ha z.val).mp z.property
    exact ⟨c, Subtype.ext ((frameIn_val ha c).trans hc)⟩

theorem barred_mem_iff {K : Submodule ℂ (CVec E)} {k : Fin m → CVec E}
    (hk : IsComplexFrame (K : Set (CVec E)) k) (z : CVec E) :
    z ∈ barred K ↔ ∃ c, frameMap (fun i => conjugateVec (k i)) c = z := by
  change conjugateVec z ∈ K ↔ _
  rw [frame_mem_iff hk]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨starColumn c, ?_⟩
    rw [← conjugate_columns, hc, conjugate_twice]
  · rintro ⟨c, rfl⟩
    refine ⟨starColumn c, ?_⟩
    rw [conjugate_columns]
    simp only [conjugate_twice]

def liftColumns (h : Fin n ⊕ Fin n → CVec E) :
    (Column n × Column n) →ₗ[ℂ] CVec E :=
  (frameMap (fun j => h (Sum.inl j))).coprod (frameMap (fun j => h (Sum.inr j)))

def remaining (k : Fin m → CVec E) (h : Fin n ⊕ Fin n → CVec E) :
    QuotCoords m n →ₗ[ℂ] CVec E := (frameMap k).coprod (liftColumns h)

def ambient (k : Fin m → CVec E) (h : Fin n ⊕ Fin n → CVec E) :
    TotalCoords m n →ₗ[ℂ] CVec E :=
  ((frameMap (fun i => conjugateVec (k i))).coprod (frameMap k)).coprod (liftColumns h)

theorem ambient_bijective {k : Fin m → CVec E} {h : Fin n ⊕ Fin n → CVec E}
    (hf : Function.Bijective (fullMap k h)) : Function.Bijective (ambient k h) := by
  exact hf

def quotientColumns (K : Submodule ℂ (CVec E)) (k : Fin m → CVec E)
    (h : Fin n ⊕ Fin n → CVec E) : QuotCoords m n →ₗ[ℂ] (CVec E ⧸ barred K) :=
  (barred K).mkQ.comp (remaining k h)

theorem ambient_split (k : Fin m → CVec E) (h : Fin n ⊕ Fin n → CVec E)
    (c : TotalCoords m n) :
    ambient k h c = frameMap (fun i => conjugateVec (k i)) c.1.1 +
      remaining k h (c.1.2, c.2) :=
  add_assoc _ _ _

/-- Quotienting discards precisely the conjugate vertical coordinate. -/
theorem class_ambient {K : Submodule ℂ (CVec E)} {k : Fin m → CVec E}
    (hk : IsComplexFrame (K : Set (CVec E)) k) (h : Fin n ⊕ Fin n → CVec E)
    (c : TotalCoords m n) :
    (barred K).mkQ (ambient k h c) = quotientColumns K k h (c.1.2, c.2) := by
  have hz : frameMap (fun i => conjugateVec (k i)) c.1.1 ∈ LinearMap.ker (barred K).mkQ := by
    rw [Submodule.ker_mkQ]
    exact (barred_mem_iff hk _).mpr ⟨c.1.1, rfl⟩
  change (barred K).mkQ (frameMap (fun i => conjugateVec (k i)) c.1.1) = 0 at hz
  rw [ambient_split, map_add, hz, zero_add] <;> rfl

theorem quotientColumns_bijective {K : Submodule ℂ (CVec E)} {k : Fin m → CVec E}
    {h : Fin n ⊕ Fin n → CVec E} (hk : IsComplexFrame (K : Set (CVec E)) k)
    (hf : Function.Bijective (ambient k h)) :
    Function.Bijective (quotientColumns K k h) := by
  constructor
  · intro a b hab
    have hm : remaining k h a - remaining k h b ∈ LinearMap.ker (barred K).mkQ := by
      change (barred K).mkQ (remaining k h a - remaining k h b) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr hab
    rw [Submodule.ker_mkQ] at hm
    obtain ⟨c, hc⟩ := (barred_mem_iff hk _).mp hm
    have he : ambient k h ((0, a.1), a.2) = ambient k h ((c, b.1), b.2) := by
      rw [ambient_split, ambient_split]
      change frameMap (fun i => conjugateVec (k i)) 0 + remaining k h a =
        frameMap (fun i => conjugateVec (k i)) c + remaining k h b
      rw [map_zero, zero_add, hc, sub_add_cancel]
    exact congrArg (fun p : TotalCoords m n => (p.1.2, p.2)) (hf.1 he)
  · intro z
    obtain ⟨v, hv⟩ := (barred K).mkQ_surjective z
    obtain ⟨c, hc⟩ := hf.2 v
    refine ⟨(c.1.2, c.2), ?_⟩
    rw [← class_ambient hk h c, hc, hv]

end Complexification

section Base

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]

theorem castRealSmul {A : Type*} [AddCommGroup A] [Module ℝ A] [Module ℂ A]
    [IsScalarTower ℝ ℂ A] (r : ℝ) (a : A) : (r : ℂ) • a = r • a := by
  change (algebraMap ℝ ℂ r) • a = r • a
  rw [IsScalarTower.algebraMap_smul]

private theorem i_comm_real (r : ℝ) (b : B) :
    Complex.I • (r • b) = r • (Complex.I • b) := by
  rw [← castRealSmul r b, ← castRealSmul r (Complex.I • b)]
  exact smul_comm _ _ _

/-- The conjugate tangent graph in the base model. -/
def antiSpace (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D] : Submodule ℂ (CVec D) where
  carrier := Set.range (fun b : D => vec b (Complex.I • b))
  zero_mem' := by
    refine ⟨0, ?_⟩
    apply vec_ext
    · rfl
    · exact smul_zero Complex.I
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨a + b, ?_⟩
    apply vec_ext
    · rfl
    · exact smul_add Complex.I a b
  smul_mem' := by
    rintro c _ ⟨b, rfl⟩
    refine ⟨c.re • b - c.im • (Complex.I • b), ?_⟩
    apply vec_ext
    · rfl
    · rw [imagPart_scale]
      change Complex.I • (c.re • b - c.im • (Complex.I • b)) =
        c.re • (Complex.I • b) + c.im • b
      have h : Complex.I • (Complex.I • b) = -b := by
        rw [smul_smul, Complex.I_mul_I, neg_one_smul]
      rw [smul_sub, i_comm_real, i_comm_real, h, smul_neg, sub_neg_eq_add]

def pairedBase (u : Fin n → CVec B) : (Column n × Column n) →ₗ[ℂ] CVec B :=
  (frameMap (fun i => conjugateVec (u i))).coprod (frameMap u)

private def graphPair (p : B × B) : CVec B :=
  conjugateVec (vec p.1 (Complex.I • p.1)) + vec p.2 (Complex.I • p.2)

private def halves (z : CVec B) : B × B :=
  ((2 : ℂ)⁻¹ • (vr z + Complex.I • vi z),
    (2 : ℂ)⁻¹ • (vr z - Complex.I • vi z))

private theorem halfDouble (a : B) : (2 : ℂ)⁻¹ • (a + a) = a := by
  rw [← two_smul ℂ a, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

private theorem graphPair_bijective : Function.Bijective (graphPair (B := B)) := by
  have hl : Function.LeftInverse (halves (B := B)) graphPair := by
    intro p
    have hr : vr (graphPair p) = p.1 + p.2 := rfl
    have hi : Complex.I • vi (graphPair p) = p.1 - p.2 := by
      change Complex.I • (-(Complex.I • p.1) + Complex.I • p.2) = p.1 - p.2
      simp only [smul_add, smul_neg, smul_smul, Complex.I_mul_I,
        neg_one_smul, neg_neg, sub_eq_add_neg]
    apply Prod.ext
    · change (2 : ℂ)⁻¹ • (vr (graphPair p) + Complex.I • vi (graphPair p)) = p.1
      rw [hr, hi, show p.1 + p.2 + (p.1 - p.2) = p.1 + p.1 by abel, halfDouble]
    · change (2 : ℂ)⁻¹ • (vr (graphPair p) - Complex.I • vi (graphPair p)) = p.2
      rw [hr, hi, show p.1 + p.2 - (p.1 - p.2) = p.2 + p.2 by abel, halfDouble]
  have hr : Function.RightInverse (halves (B := B)) graphPair := by
    intro z
    have e₁ : (halves z).1 + (halves z).2 = vr z := by
      change (2 : ℂ)⁻¹ • (vr z + Complex.I • vi z) +
        (2 : ℂ)⁻¹ • (vr z - Complex.I • vi z) = vr z
      rw [← smul_add, show vr z + Complex.I • vi z + (vr z - Complex.I • vi z) =
        vr z + vr z by abel, halfDouble]
    have e₂ : (halves z).2 - (halves z).1 = -(Complex.I • vi z) := by
      change (2 : ℂ)⁻¹ • (vr z - Complex.I • vi z) -
        (2 : ℂ)⁻¹ • (vr z + Complex.I • vi z) = -(Complex.I • vi z)
      rw [← smul_sub, show vr z - Complex.I • vi z - (vr z + Complex.I • vi z) =
        -(Complex.I • vi z) + -(Complex.I • vi z) by abel, halfDouble]
    apply vec_ext
    · exact e₁
    · change -(Complex.I • (halves z).1) + Complex.I • (halves z).2 = vi z
      calc
        _ = Complex.I • ((halves z).2 - (halves z).1) := by rw [smul_sub]; abel
        _ = _ := by rw [e₂, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  exact ⟨hl.injective, hr.surjective⟩

/-- A frame of the conjugate graph together with its conjugate forms a frame
of the complexified base tangent. -/
theorem pairedBase_bijective {u : Fin n → CVec B}
    (hu : IsComplexFrame (antiSpace B : Set (CVec B)) u) :
    Function.Bijective (pairedBase u) := by
  obtain ⟨_, hinj, hspan⟩ := hu
  have hi : Function.Injective (frameMap u) := hinj
  have he : Set.range (frameMap u) =
      Set.range (fun b : B => vec b (Complex.I • b)) := hspan
  let f : Column n → B := fun c => vr (frameMap u c)
  have rep (c : Column n) : vec (f c) (Complex.I • f c) = frameMap u c := by
    have h : frameMap u c ∈ Set.range (fun b : B => vec b (Complex.I • b)) := by
      rw [← he]
      exact ⟨c, rfl⟩
    obtain ⟨b, hb⟩ := h
    change vec (vr (frameMap u c)) (Complex.I • vr (frameMap u c)) = frameMap u c
    rw [← hb] <;> rfl
  have hf : Function.Bijective f := by
    constructor
    · intro c d h
      apply hi
      rw [← rep c, ← rep d, h]
    · intro b
      have h : vec b (Complex.I • b) ∈ Set.range (frameMap u) := by
        rw [he]
        exact ⟨b, rfl⟩
      obtain ⟨c, hc⟩ := h
      exact ⟨c, congrArg vr hc⟩
  have hstar : Function.Involutive (fun c : Column n => starColumn c) := starColumn_twice
  have hg : Function.Bijective (fun c : Column n => f (starColumn c)) :=
    hf.comp hstar.bijective
  let g (p : Column n × Column n) := (f (starColumn p.1), f p.2)
  have hgb : Function.Bijective g := by
    constructor
    · intro a b h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      change f (starColumn a.1) = f (starColumn b.1) at h₁
      change f a.2 = f b.2 at h₂
      exact Prod.ext (hg.1 h₁) (hf.1 h₂)
    · intro p
      obtain ⟨a, ha⟩ := hg.2 p.1
      obtain ⟨b, hb⟩ := hf.2 p.2
      exact ⟨(a, b), Prod.ext ha hb⟩
  have eq : (fun p => pairedBase u p) = graphPair ∘ g := by
    funext p
    change frameMap (fun i => conjugateVec (u i)) p.1 + frameMap u p.2 =
      conjugateVec (vec (f (starColumn p.1)) (Complex.I • f (starColumn p.1))) +
        vec (f p.2) (Complex.I • f p.2)
    rw [rep, rep, conjugate_columns, starColumn_twice]
  change Function.Bijective (fun p => pairedBase u p)
  rw [eq]
  exact graphPair_bijective.comp hgb

end Base
end ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
end
