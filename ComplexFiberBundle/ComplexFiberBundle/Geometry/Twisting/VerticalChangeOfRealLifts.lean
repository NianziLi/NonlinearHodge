import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.NormNum
import ComplexFiberBundle.Geometry.DolbeaultOperators.RealFiberDolbeault

/-!
Li and Sheng, arXiv:2602.13838v3, §6.1, line 2330, the fixed Dolbeault
component step in the proof of Lemma 6.8.

We use the real reference frame of PaperGeometry.RealFiberDolbeault.
The total tangent therefore needs only its real manifold structure.
A complexified real tangent vector a + i b is represented by (a,b).
The canonical real identification e of ker(df) with its (1,0) bundle
sends a real vertical vector to its (1,0) component. Its inverse,
followed by inclusion, sends v to the real vector v + conjugate(v).
The argument works independently of vertical integrability and of the
additional metric conditions in Lemma 6.8.
-/

noncomputable section
open scoped Manifold ContDiff

namespace NzLean.VariationNonabelianHodgeStructure.VerticalChangeOfRealLifts

section Fibers

variable {T B W : Type*} [AddCommGroup T] [Module ℝ T]
  [AddCommGroup B] [Module ℝ B] [AddCommGroup W] [Module ℝ W]
  {p : T →ₗ[ℝ] B}

def verticalReal (e : LinearMap.ker p ≃ₗ[ℝ] W) : W →ₗ[ℝ] T :=
  (LinearMap.ker p).subtype.comp e.symm.toLinearMap

theorem verticalReal_injective (e : LinearMap.ker p ≃ₗ[ℝ] W) :
    Function.Injective (verticalReal e) := by
  intro u v h
  apply e.symm.injective
  exact Subtype.ext h

theorem verticalReal_kernel (e : LinearMap.ker p ≃ₗ[ℝ] W) (v : W) :
    p (verticalReal e v) = 0 :=
  (e.symm v).property

def complexified (A : B →ₗ[ℝ] T) (z : B × B) : T × T :=
  (A z.1, A z.2)

def pairConjugate (z : T × T) : T × T := (z.1, -z.2)

/-- The vertical coordinate of k in the real reference frame of h. -/
def realBlock (e : LinearMap.ker p ≃ₗ[ℝ] W) (h k : B →ₗ[ℝ] T)
    (rh : ∀ b, p (h b) = b) : B →ₗ[ℝ] W :=
  (LinearMap.snd ℝ B W).comp
    ((NonlinearHodge.PaperGeometry.ComplexConnections.realReferenceFrame
      p h rh e).toLinearMap.comp k)

theorem realBlock_apply (e : LinearMap.ker p ≃ₗ[ℝ] W)
    (h k : B →ₗ[ℝ] T) (rh : ∀ b, p (h b) = b)
    (rk : ∀ b, p (k b) = b) (b : B) :
    verticalReal e (realBlock e h k rh b) = k b - h b := by
  let v : LinearMap.ker p := ⟨k b - h (p (k b)), by
    change p (k b - h (p (k b))) = 0
    rw [map_sub, rh, sub_self]⟩
  change (e.symm (e v)).val = k b - h b
  rw [LinearEquiv.symm_apply_apply]
  change k b - h (p (k b)) = k b - h b
  rw [rk b]

variable [Module ℂ B] [IsScalarTower ℝ ℂ B]
  [Module ℂ W] [IsScalarTower ℝ ℂ W]

def multiplicationByI (F : Type*) [AddCommGroup F] [Module ℝ F]
    [Module ℂ F] [IsScalarTower ℝ ℂ F] : F →ₗ[ℝ] F where
  toFun v := Complex.I • v
  map_add' u v := smul_add _ _ _
  map_smul' r v := by
    change Complex.I • (r • v) = r • (Complex.I • v)
    rw [← IsScalarTower.algebraMap_smul ℂ r v,
      ← IsScalarTower.algebraMap_smul ℂ r (Complex.I • v),
      smul_smul, smul_smul, mul_comm Complex.I]

/-- The conjugate vertical subspace consists of the pairs (w,Jw).
We take its underlying real submodule to compute equality in the quotient. -/
def conjugateVertical (e : LinearMap.ker p ≃ₗ[ℝ] W) :
    Submodule ℝ (T × T) :=
  LinearMap.range ((verticalReal e).prod
    ((verticalReal e).comp (multiplicationByI W)))

/-- The pairs (b,Ib) parametrize all base vectors of type (0,1). -/
def onAntiholomorphic (e : LinearMap.ker p ≃ₗ[ℝ] W)
    (h k : B →ₗ[ℝ] T) : Prop :=
  ∀ b : B,
    (conjugateVertical e).mkQ (complexified h (b, Complex.I • b)) =
    (conjugateVertical e).mkQ (complexified k (b, Complex.I • b))

theorem quotientTest (e : LinearMap.ker p ≃ₗ[ℝ] W)
    (h k : B →ₗ[ℝ] T) (b : B) :
    (conjugateVertical e).mkQ (complexified h (b, Complex.I • b)) =
      (conjugateVertical e).mkQ (complexified k (b, Complex.I • b)) ↔
    ∃ w : W, verticalReal e w = k b - h b ∧
      verticalReal e (Complex.I • w) =
        k (Complex.I • b) - h (Complex.I • b) := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker,
    Submodule.ker_mkQ]
  unfold conjugateVertical
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, congrArg Prod.fst hw, congrArg Prod.snd hw⟩
  · rintro ⟨w, a, c⟩
    exact ⟨w, Prod.ext a c⟩

/-- The quotient condition forces the real vertical difference to
intertwine the two complex structures. -/
theorem realBlock_I (e : LinearMap.ker p ≃ₗ[ℝ] W)
    (h k : B →ₗ[ℝ] T) (rh : ∀ b, p (h b) = b)
    (rk : ∀ b, p (k b) = b) (q : onAntiholomorphic e h k) (b : B) :
    realBlock e h k rh (Complex.I • b) =
      Complex.I • realBlock e h k rh b := by
  obtain ⟨w, a, c⟩ := (quotientTest e h k b).mp (q b)
  have hw : w = realBlock e h k rh b :=
    verticalReal_injective e (a.trans (realBlock_apply e h k rh rk b).symm)
  apply verticalReal_injective e
  rw [realBlock_apply e h k rh rk (Complex.I • b), ← hw]
  exact c.symm

def asComplexLinear (R : B →ₗ[ℝ] W)
    (hi : ∀ b, R (Complex.I • b) = Complex.I • R b) : B →ₗ[ℂ] W where
  toFun := R
  map_add' := map_add R
  map_smul' c b := by
    change R (c • b) = c • R b
    obtain ⟨r, s, hc⟩ : ∃ r s : ℝ,
        c = algebraMap ℝ ℂ r + algebraMap ℝ ℂ s * Complex.I :=
      ⟨c.re, c.im, (Complex.re_add_im c).symm⟩
    rw [hc]
    simp only [add_smul, mul_smul, IsScalarTower.algebraMap_smul,
      map_add, map_smul, hi]

/-- The actual inclusion of V into the complexified real tangent,
with the normalization (w - i Jw)/2. -/
def vertical10 (e : LinearMap.ker p ≃ₗ[ℝ] W) (v : W) : T × T :=
  ((2 : ℝ)⁻¹ • verticalReal e v,
    -((2 : ℝ)⁻¹ • verticalReal e (Complex.I • v)))

/-- Restrict the complexification to b^(1,0), then recover the real
vector by adding its conjugate. -/
theorem recoverReal (e : LinearMap.ker p ≃ₗ[ℝ] W)
    (D : B →ₗ[ℂ] W) (A : B →ₗ[ℝ] T)
    (ha : ∀ b, verticalReal e (D b) = A b) (b : B) :
    (A b, (0 : T)) = vertical10 e (D b) +
      pairConjugate (vertical10 e (D b)) := by
  have hi := ha (Complex.I • b)
  rw [map_smul D] at hi
  let z : B × B := ((2 : ℝ)⁻¹ • b, -((2 : ℝ)⁻¹ • (Complex.I • b)))
  have restriction : complexified A z = vertical10 e (D b) := by
    change (A ((2 : ℝ)⁻¹ • b), A (-((2 : ℝ)⁻¹ • (Complex.I • b)))) =
      ((2 : ℝ)⁻¹ • verticalReal e (D b),
        -((2 : ℝ)⁻¹ • verticalReal e (Complex.I • D b)))
    rw [ha b, hi, map_neg, map_smul, map_smul]
  rw [← restriction]
  apply Prod.ext
  · change A b = A ((2 : ℝ)⁻¹ • b) + A ((2 : ℝ)⁻¹ • b)
    rw [← map_add, ← add_smul,
      show (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 by norm_num, one_smul]
  · exact (add_neg_cancel (complexified A z).2).symm

end Fibers

section Bundles

variable {X S E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace S] [ChartedSpace B S]

/-- The tangent spaces in the chosen manifold models are definitionally
E and B. This is the real manifold differential of f. -/
def differential (f : X → S) (x : X) : E →ₗ[ℝ] B :=
  (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,B) f x).toLinearMap

def chartForward (a y : X) : E →ₗ[ℝ] E :=
  (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun t : X => (chartAt E a) t) y).toLinearMap

def chartBackward (s t : S) : B →ₗ[ℝ] B :=
  (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) (fun z : B => (chartAt B s).symm z)
    ((chartAt B s) t)).toLinearMap

/-- Evaluation of a pullback tangent bundle map in the tangent
trivializations obtained by differentiating the two charts. -/
def inCoordinates (f : X → S) (A : X → B →ₗ[ℝ] E)
    (a : X) (z : E × B) : E :=
  let y : X := (chartAt E a).symm z.1
  chartForward (E := E) a y
    (A y (chartBackward (B := B) (f a) (f y) z.2))

/-- Joint smoothness in the point and the real tangent vector in
these local bundle coordinates. -/
def SmoothInCharts (f : X → S) (A : X → B →ₗ[ℝ] E) : Prop :=
  ∀ (a : X) (b : B),
    ContDiffAt ℝ ∞ (inCoordinates f A a) ((chartAt E a) a, b)

theorem smoothSum {f : X → S} {A C : X → B →ₗ[ℝ] E}
    (ha : SmoothInCharts f A) (hc : SmoothInCharts f C) :
    SmoothInCharts f (fun x => A x + C x) := by
  intro a b
  have e : inCoordinates f (fun x => A x + C x) a =
      fun z => inCoordinates f A a z + inCoordinates f C a z := by
    funext z
    simp only [inCoordinates, LinearMap.add_apply, map_add]
  rw [e]
  exact (ha a b).add (hc a b)

theorem smoothDifference {f : X → S} {A C : X → B →ₗ[ℝ] E}
    (ha : SmoothInCharts f A) (hc : SmoothInCharts f C) :
    SmoothInCharts f (fun x => A x - C x) := by
  intro a b
  have e : inCoordinates f (fun x => A x - C x) a =
      fun z => inCoordinates f A a z - inCoordinates f C a z := by
    funext z
    simp only [inCoordinates, LinearMap.sub_apply, map_sub]
  rw [e]
  exact (ha a b).sub (hc a b)

abbrev SmoothLift (f : X → S) :=
  { H : (X → B →ₗ[ℝ] E) //
    (∀ (x : X) (b : B), differential (E := E) (B := B) f x (H x b) = b) ∧
      SmoothInCharts f H }

variable {f : X → S} {V : X → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  (j : ∀ x : X, LinearMap.ker (differential (E := E) (B := B) f x) ≃ₗ[ℝ] V x)

/-- Here j x is the canonical projection of a real vertical vector
to its (1,0) component. The smooth real bundle underlying V is thus
ker(df). We test smoothness using its inclusion in TX. -/
def realTensor (D : ∀ x : X, B →ₗ[ℂ] V x) (x : X) : B →ₗ[ℝ] E :=
  (verticalReal (j x)).comp ((D x).restrictScalars ℝ)

/-- The Hom description of the smooth sections of f* T*S tensor V.
The complex base tangent b represents the (1,0) component of the
underlying real tangent vector b. -/
abbrev SmoothTensor :=
  { D : (∀ x : X, B →ₗ[ℂ] V x) // SmoothInCharts f (realTensor j D) }

def SameDolbeault (H K : SmoothLift (E := E) (B := B) f) : Prop :=
  ∀ x : X, onAntiholomorphic (j x) (H.val x) (K.val x)

def Correction (H K : SmoothLift (E := E) (B := B) f)
    (D : SmoothTensor j) : Prop :=
  ∀ (x : X) (b : B), (K.val x b - H.val x b, (0 : E)) =
    vertical10 (j x) (D.val x b) +
      pairConjugate (vertical10 (j x) (D.val x b))

theorem correction_iff (H K : SmoothLift (E := E) (B := B) f)
    (D : SmoothTensor j) :
    Correction j H K D ↔
      ∀ (x : X) (b : B), verticalReal (j x) (D.val x b) =
        K.val x b - H.val x b := by
  constructor
  · intro h x b
    have e := recoverReal (j x) (D.val x) (realTensor j D.val x)
      (fun _ => rfl) b
    exact congrArg Prod.fst (e.trans (h x b).symm)
  · intro h x b
    exact recoverReal (j x) (D.val x) (K.val x - H.val x) (h x) b

theorem sameDolbeault_of_correction
    (H K : SmoothLift (E := E) (B := B) f) (D : SmoothTensor j)
    (h : Correction j H K D) : SameDolbeault j H K := by
  intro x b
  have hd := (correction_iff j H K D).mp h
  refine (quotientTest (j x) (H.val x) (K.val x) b).mpr
    ⟨D.val x b, hd x b, ?_⟩
  have hi := hd x (Complex.I • b)
  rw [map_smul (D.val x)] at hi
  exact hi

/-- Addition of the real vertical correction gives a smooth right
inverse of the same differential. -/
def translate (H : SmoothLift (E := E) (B := B) f) (D : SmoothTensor j) :
    SmoothLift (E := E) (B := B) f :=
  ⟨fun x => realTensor j D.val x + H.val x, by
    constructor
    · intro x b
      change differential (E := E) (B := B) f x
        (verticalReal (j x) (D.val x b) + H.val x b) = b
      rw [map_add, verticalReal_kernel, zero_add, H.property.1 x b]
    · exact smoothSum D.property H.property.2⟩

theorem translate_correction (H : SmoothLift (E := E) (B := B) f)
    (D : SmoothTensor j) : Correction j H (translate j H D) D := by
  apply (correction_iff j H (translate j H D) D).mpr
  intro x b
  change verticalReal (j x) (D.val x b) =
    verticalReal (j x) (D.val x b) + H.val x b - H.val x b
  rw [add_sub_cancel_right]

/-- Equality after quotienting the antiholomorphic lifts is equivalent
to a unique smooth vertical complex-linear difference. Every such
tensor also constructs a unique smooth splitting with that quotient. -/
theorem classification [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℂ,B) ∞ S]
    (_hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,B) ∞ f)
    (H K : SmoothLift (E := E) (B := B) f) :
    (SameDolbeault j H K ↔ ∃! D : SmoothTensor j, Correction j H K D) ∧
    (∀ D : SmoothTensor j, ∃! L : SmoothLift (E := E) (B := B) f,
      Correction j H L D ∧ SameDolbeault j H L) := by
  constructor
  · constructor
    · intro q
      let U (x : X) : B →ₗ[ℂ] V x :=
        asComplexLinear (realBlock (j x) (H.val x) (K.val x) (H.property.1 x))
          (realBlock_I (j x) (H.val x) (K.val x)
            (H.property.1 x) (K.property.1 x) (q x))
      have hu (x : X) (b : B) : verticalReal (j x) (U x b) =
          K.val x b - H.val x b :=
        realBlock_apply (j x) (H.val x) (K.val x)
          (H.property.1 x) (K.property.1 x) b
      have hs : SmoothInCharts f (realTensor j U) := by
        have e : realTensor j U = fun x => K.val x - H.val x := by
          funext x
          apply LinearMap.ext
          intro b
          exact hu x b
        rw [e]
        exact smoothDifference K.property.2 H.property.2
      let D : SmoothTensor j := ⟨U, hs⟩
      refine ⟨D, (correction_iff j H K D).mpr hu, ?_⟩
      intro C hC
      apply Subtype.ext
      funext x
      apply LinearMap.ext
      intro b
      apply verticalReal_injective (j x)
      exact ((correction_iff j H K C).mp hC x b).trans (hu x b).symm
    · rintro ⟨D, hd, _⟩
      exact sameDolbeault_of_correction j H K D hd
  · intro D
    let L := translate j H D
    have hl : Correction j H L D := translate_correction j H D
    refine ⟨L, ⟨hl, sameDolbeault_of_correction j H L D hl⟩, ?_⟩
    rintro M ⟨hm, _⟩
    apply Subtype.ext
    funext x
    apply LinearMap.ext
    intro b
    have e : M.val x b - H.val x b = L.val x b - H.val x b :=
      ((correction_iff j H M D).mp hm x b).symm.trans
        ((correction_iff j H L D).mp hl x b)
    simpa only [sub_add_cancel] using congrArg (fun z : E => z + H.val x b) e

end Bundles

end NzLean.VariationNonabelianHodgeStructure.VerticalChangeOfRealLifts

end