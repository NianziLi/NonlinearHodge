import NonlinearBKNMorphism.Geometry.ComplexBundles.ComplexFiberBundle
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel

noncomputable section

open scoped BigOperators

namespace ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra

open NzLean.DifferentialGeometry.Bundle214

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/-
Li–Sheng, arXiv:2602.13838v3, §2, Lemma 2.4.
The two graphs of a real complex structure give the two summands
of its complexification. We use the project's CVec normalization.
Bijectivity of the coefficient map expresses existence and uniqueness
of the expansion in the displayed ordered family.
-/

variable {m n : ℕ}
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {D : Type*} [AddCommGroup D] [Module ℝ D]

def frameMap {A : Type*} [AddCommGroup A] [Module ℂ A] (a : Fin m → A) :
    (Fin m → ℂ) →ₗ[ℂ] A where
  toFun c := ∑ i, c i • a i
  map_add' c d := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' z c := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

def IsComplexFrame (K : Set (CVec E)) (a : Fin m → CVec E) : Prop :=
  (∀ i, a i ∈ K) ∧ Function.Injective (frameMap a) ∧ Set.range (frameMap a) = K

def conjugateVec (v : CVec E) : CVec E := vec (vr v) (-(vi v))

def pairIn (L : W →ₗ[ℝ] E) (J : W →ₗ[ℝ] W) : W →+ CVec E where
  toFun v := vec (L v) (L (J v))
  map_zero' := by
    simp only [map_zero] <;> apply vec_ext <;> rfl
  map_add' v w := by
    simp only [map_add] <;> apply vec_ext <;> rfl

theorem conjugate_pair (L : W →ₗ[ℝ] E) (J : W →ₗ[ℝ] W) (v : W) :
    conjugateVec (pairIn L J v) = pairIn L (-J) v := by
  change vec (L v) (-(L (J v))) = vec (L v) (L (-(J v)))
  rw [map_neg]

theorem negSquare (J : W →ₗ[ℝ] W) (sq : ∀ v, J (J v) = -v) :
    ∀ v, (-J) ((-J) v) = -v := by
  intro v
  change -(J (-(J v))) = -v
  rw [map_neg, neg_neg, sq]

/-- Real coordinates of a complex linear combination of graph vectors. -/
def coordinates (J : W →ₗ[ℝ] W) (a : Fin m → W) (c : Fin m → ℂ) : W :=
  ∑ i, ((c i).re • a i - (c i).im • J (a i))

private theorem pairSmul (L : W →ₗ[ℝ] E) (J : W →ₗ[ℝ] W)
    (sq : ∀ v, J (J v) = -v) (z : ℂ) (v : W) :
    z • pairIn L J v = pairIn L J (z.re • v - z.im • J v) := by
  change z • vec (L v) (L (J v)) =
    vec (L (z.re • v - z.im • J v)) (L (J (z.re • v - z.im • J v)))
  apply vec_ext
  · rw [vr_smul]
    simp only [map_add, map_smul, map_neg, sub_eq_add_neg] <;> rfl
  · rw [vi_smul]
    simp only [map_add, map_smul, sq, map_neg, smul_neg,
      sub_eq_add_neg, neg_neg] <;> rfl

theorem expansion (L : W →ₗ[ℝ] E) (J : W →ₗ[ℝ] W)
    (sq : ∀ v, J (J v) = -v) (a : Fin m → W) (c : Fin m → ℂ) :
    frameMap (fun i => pairIn L J (a i)) c = pairIn L J (coordinates J a c) := by
  change (∑ i, c i • pairIn L J (a i)) = _
  unfold coordinates
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => pairSmul L J sq (c i) (a i))

theorem coordinatesNeg (J : W →ₗ[ℝ] W) (a : Fin m → W)
    (ha : Function.Bijective (coordinates J a)) :
    Function.Bijective (coordinates (-J) a) := by
  let flipIm : (Fin m → ℂ) → Fin m → ℂ := fun c i => ⟨(c i).re, -(c i).im⟩
  have hf : Function.Involutive flipIm := by
    intro c
    funext i
    apply Complex.ext
    · rfl
    · exact neg_neg _
  have he : coordinates (-J) a = coordinates J a ∘ flipIm := by
    funext c
    change (∑ i, ((c i).re • a i - (c i).im • (-(J (a i))))) =
      ∑ i, ((c i).re • a i - (-(c i).im) • J (a i))
    simp only [smul_neg, neg_smul]
  rw [he]
  exact ha.comp hf.bijective

theorem coordinatesMap (J : W →ₗ[ℝ] W) (K : D →ₗ[ℝ] D) (T : W →ₗ[ℝ] D)
    (ht : Function.Bijective T) (hk : ∀ v, K (T v) = T (J v))
    (a : Fin m → W) (ha : Function.Bijective (coordinates J a)) :
    Function.Bijective (coordinates K (fun i => T (a i))) := by
  have he : coordinates K (fun i => T (a i)) = T ∘ coordinates J a := by
    funext c
    simp only [coordinates, Function.comp_apply, map_sum, map_sub, map_smul, hk]
  rw [he]
  exact ht.comp ha

theorem pairedFrame (L : W →ₗ[ℝ] E) (hl : Function.Injective L)
    (J : W →ₗ[ℝ] W) (sq : ∀ v, J (J v) = -v)
    (a : Fin m → W) (ha : Function.Bijective (coordinates J a)) :
    IsComplexFrame (Set.range (pairIn L J)) (fun i => pairIn L J (a i)) := by
  have hi : Function.Injective (pairIn L J) := by
    intro v w h
    exact hl (congrArg vr h)
  refine ⟨fun i => ⟨a i, rfl⟩, ?_, ?_⟩
  · intro c d h
    rw [expansion L J sq a c, expansion L J sq a d] at h
    exact ha.1 (hi h)
  · apply Set.ext
    intro v
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨coordinates J a c, (expansion L J sq a c).symm⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨c, rfl⟩ := ha.2 w
      exact ⟨c, expansion L J sq a c⟩

/-- Choose a finite complex basis of the graph using a real spanning family. -/
theorem existsCoordinates [FiniteDimensional ℝ W] (J : W →ₗ[ℝ] W)
    (sq : ∀ v, J (J v) = -v) :
    ∃ (m : ℕ) (a : Fin m → W), Function.Bijective (coordinates J a) := by
  classical
  let L : W →ₗ[ℝ] W := LinearMap.id
  let g := pairIn L J
  let K : Submodule ℂ (CVec W) := {
    carrier := Set.range g
    zero_mem' := ⟨0, map_zero g⟩
    add_mem' := by
      rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
      exact ⟨v + w, map_add g v w⟩
    smul_mem' := by
      rintro z _ ⟨v, rfl⟩
      exact ⟨z.re • v - z.im • J v, (pairSmul L J sq z v).symm⟩ }
  let e : W → K := fun v => ⟨g v, ⟨v, rfl⟩⟩
  have he : Function.Bijective e := by
    constructor
    · intro v w h
      exact congrArg (fun z : K => vr z.val) h
    · intro z
      obtain ⟨v, hv⟩ := (show ∃ v, g v = z.val from z.property)
      exact ⟨v, Subtype.ext hv⟩
  have eval {r : ℕ} (a : Fin r → W) (c : Fin r → ℂ) :
      frameMap (fun i => e (a i)) c = e (coordinates J a c) := by
    apply Subtype.ext
    change K.subtype (∑ i, c i • e (a i)) = g (coordinates J a c)
    rw [map_sum]
    simp only [map_smul]
    exact expansion L J sq a c
  let b := Module.finBasis ℝ W
  have hs : Function.Surjective (frameMap (fun i => e (b i))) := by
    intro z
    obtain ⟨v, rfl⟩ := he.2 z
    refine ⟨fun i => ((b.repr v i : ℝ) : ℂ), ?_⟩
    rw [eval]
    apply congrArg e
    simpa only [coordinates, Complex.ofReal_re, Complex.ofReal_im, zero_smul,
      sub_zero] using b.sum_repr v
  letI : Module.Finite ℂ K := Module.Finite.of_surjective _ hs
  let d := Module.finBasis ℂ K
  let a : Fin (Module.finrank ℂ K) → W := fun i => Classical.choose (he.2 (d i))
  have ha (i : Fin (Module.finrank ℂ K)) : e (a i) = d i :=
    Classical.choose_spec (he.2 (d i))
  have hd (c : Fin (Module.finrank ℂ K) → ℂ) :
      d.equivFun.symm c = e (coordinates J a c) := by
    rw [Module.Basis.equivFun_symm_apply, ← eval]
    change (∑ i, c i • d i) = ∑ i, c i • e (a i)
    simp only [ha]
  refine ⟨Module.finrank ℂ K, a, ?_, ?_⟩
  · intro c c' h
    apply d.equivFun.symm.injective
    rw [hd c, hd c', h]
  · intro w
    refine ⟨d.equivFun (e w), he.1 ?_⟩
    rw [← hd, LinearEquiv.symm_apply_apply]

theorem cancelDouble {A : Type*} [AddCommGroup A] [Module ℝ A]
    {a b : A} (h : a + a = b + b) : a = b := by
  have h' : (2 : ℝ) • a = (2 : ℝ) • b := by
    simpa only [two_smul] using h
  have hh := congrArg (fun v : A => (2 : ℝ)⁻¹ • v) h'
  simpa only [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0),
    one_smul] using hh

private theorem prodBij {A : Type*} {A' : Type*} {C : Type*} {C' : Type*}
    {f : A → A'} {g : C → C'} (hf : Function.Bijective f) (hg : Function.Bijective g) :
    Function.Bijective (fun p : A × C => (f p.1, g p.2)) := by
  constructor
  · intro p q h
    exact Prod.ext (hf.1 (congrArg Prod.fst h)) (hg.1 (congrArg Prod.snd h))
  · rintro ⟨a, b⟩
    obtain ⟨v, hv⟩ := hf.2 a
    obtain ⟨w, hw⟩ := hg.2 b
    exact ⟨(v, w), Prod.ext hv hw⟩

private def sumDiff (p : W × W) : W × W := (p.1 + p.2, p.1 - p.2)

private theorem sumDiffBijective : Function.Bijective (sumDiff : W × W → W × W) := by
  have h (p : W × W) : sumDiff (sumDiff p) = p + p := by
    apply Prod.ext
    · change p.1 + p.2 + (p.1 - p.2) = p.1 + p.1
      abel
    · change p.1 + p.2 - (p.1 - p.2) = p.2 + p.2
      abel
  constructor
  · intro p q he
    apply cancelDouble
    rw [← h p, ← h q, he]
  · intro p
    refine ⟨sumDiff ((2 : ℝ)⁻¹ • p), ?_⟩
    rw [h]
    have hh : (2 : ℝ) • ((2 : ℝ)⁻¹ • p) = p := by
      rw [smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul]
    simpa only [two_smul] using hh

abbrev CoeffPair (r : ℕ) := (Fin r → ℂ) × (Fin r → ℂ)

def pairSum (a b : Fin m → CVec E) (c : CoeffPair m) : CVec E :=
  frameMap a c.1 + frameMap b c.2

/-- The two graph expansions have real coordinates (v+w,J(v-w)). -/
private theorem doubleGraph (L : W →ₗ[ℝ] E) (J : W →ₗ[ℝ] W)
    (sq : ∀ v, J (J v) = -v) (a : Fin m → W)
    (ha : Function.Bijective (coordinates J a)) :
    ∃ f : CoeffPair m → W × W, Function.Bijective f ∧
      ∀ c, pairSum (fun i => pairIn L J (a i)) (fun i => pairIn L (-J) (a i)) c =
        vec (L (f c).1) (L (f c).2) := by
  have hj : Function.Bijective J := by
    constructor
    · intro v w h
      simpa only [sq, neg_inj] using congrArg J h
    · intro v
      exact ⟨-(J v), by rw [map_neg, sq, neg_neg]⟩
  let f : CoeffPair m → W × W := fun c =>
    (coordinates J a c.1, coordinates (-J) a c.2)
  let g : W × W → W × W := fun p => (p.1, J p.2)
  have hf : Function.Bijective f := prodBij ha (coordinatesNeg J a ha)
  have hi : Function.Bijective (id : W → W) := Function.bijective_id
  have hg : Function.Bijective g := prodBij hi hj
  refine ⟨fun c => g (sumDiff (f c)), hg.comp (sumDiffBijective.comp hf), ?_⟩
  intro c
  unfold pairSum
  rw [expansion L J sq a c.1, expansion L (-J) (negSquare J sq) a c.2]
  let v := coordinates J a c.1
  let w := coordinates (-J) a c.2
  change vec (L v) (L (J v)) + vec (L w) (L (-(J w))) =
    vec (L (v + w)) (L (J (v - w)))
  simp only [map_add, map_neg, sub_eq_add_neg] <;> apply vec_ext <;> rfl

private def assemble (L : W →ₗ[ℝ] E) (R : D →ₗ[ℝ] E)
    (p : (W × W) × (D × D)) : CVec E :=
  vec (L p.1.1 + R p.2.1) (L p.1.2 + R p.2.2)

private theorem assembleBijective (L : W →ₗ[ℝ] E) (R : D →ₗ[ℝ] E)
    (hs : Function.Bijective (fun p : W × D => L p.1 + R p.2)) :
    Function.Bijective (assemble L R) := by
  constructor
  · intro p q h
    have h1 : (p.1.1, p.2.1) = (q.1.1, q.2.1) := hs.1 (congrArg vr h)
    have h2 : (p.1.2, p.2.2) = (q.1.2, q.2.2) := hs.1 (congrArg vi h)
    obtain ⟨h11, h21⟩ := Prod.mk.inj h1
    obtain ⟨h12, h22⟩ := Prod.mk.inj h2
    exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
  · intro z
    obtain ⟨p, hp⟩ := hs.2 (vr z)
    obtain ⟨q, hq⟩ := hs.2 (vi z)
    refine ⟨((p.1, q.1), (p.2, q.2)), ?_⟩
    apply vec_ext
    · exact hp
    · exact hq

/-- Ordered coefficient map for (conjugate k, k, h). -/
def fullMap (k : Fin m → CVec E) (h : Fin n ⊕ Fin n → CVec E)
    (c : CoeffPair m × CoeffPair n) : CVec E :=
  pairSum (fun i => conjugateVec (k i)) k c.1 +
    pairSum (fun j => h (Sum.inl j)) (fun j => h (Sum.inr j)) c.2

theorem fullFrame (L : W →ₗ[ℝ] E) (R : D →ₗ[ℝ] E)
    (J : W →ₗ[ℝ] W) (K : D →ₗ[ℝ] D)
    (sq : ∀ v, J (J v) = -v) (sk : ∀ v, K (K v) = -v)
    (a : Fin m → W) (b : Fin n → D)
    (ha : Function.Bijective (coordinates J a))
    (hb : Function.Bijective (coordinates K b))
    (hs : Function.Bijective (fun p : W × D => L p.1 + R p.2)) :
    Function.Bijective (fullMap (fun i => pairIn L (-J) (a i))
      (Sum.elim (fun j => pairIn R (-K) (b j)) (fun j => pairIn R K (b j)))) := by
  obtain ⟨f, hf, ef⟩ := doubleGraph L J sq a ha
  obtain ⟨g, hg, eg⟩ := doubleGraph R (-K) (negSquare K sk) b (coordinatesNeg K b hb)
  rw [neg_neg] at eg
  let k := fun i => pairIn L (-J) (a i)
  let h : Fin n ⊕ Fin n → CVec E :=
    Sum.elim (fun j => pairIn R (-K) (b j)) (fun j => pairIn R K (b j))
  have ev (c : CoeffPair m × CoeffPair n) :
      fullMap k h c = assemble L R (f c.1, g c.2) := by
    have ek : (fun i => conjugateVec (k i)) = (fun i => pairIn L J (a i)) := by
      funext i
      simp only [k, conjugate_pair, neg_neg]
    unfold fullMap
    rw [ek]
    change pairSum (fun i => pairIn L J (a i)) (fun i => pairIn L (-J) (a i)) c.1 +
      pairSum (fun j => pairIn R (-K) (b j)) (fun j => pairIn R K (b j)) c.2 = _
    rw [ef, eg] <;> apply vec_ext <;> rfl
  change Function.Bijective (fullMap k h)
  rw [show fullMap k h = (fun c => assemble L R (f c.1, g c.2)) from funext ev]
  exact (assembleBijective L R hs).comp (prodBij hf hg)

end ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra

end
