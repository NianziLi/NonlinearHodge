import ComplexFiberBundle.Geometry.Twisting.VerticalChangeOfRealLifts
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
Li–Sheng, Connections, metrics and Higgs fields on complex fiber bundles,
Lemma 6.8 (lem:twisted_affine_space), line 2330.

We prove the symplectic part of the variation argument. The real tangent
and the (1,0) tangent are identified as in VerticalChangeOfRealLifts.
The Lie derivative is evaluated by differentiating the form on a pair
of tangent vectors under the tangent lift of the vector field.
-/

namespace NzLean.VariationNonabelianHodgeStructure.SymplecticLiftVariation

noncomputable section

open scoped Manifold ContDiff
open NzLean.VariationNonabelianHodgeStructure.VerticalChangeOfRealLifts

variable {X S E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {f : X → S}

abbrev Fiber (f : X → S) (s : S) := {x : X // f x = s}

/-- A smooth curve germ in the actual fiber through x. -/
structure FiberCurve {s : S} (x : Fiber f s) where
  pt : ℝ → Fiber f s
  at_zero : pt 0 = x
  smooth : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞
    (fun t : ℝ => (pt t).val) 0

def velocity {s : S} {x : Fiber f s}
    (c : FiberCurve (E := E) x) : E :=
  deriv (fun t : ℝ => (chartAt E x.val) (c.pt t).val) 0

/-- Evaluate the differential of (z,v,w) ↦ ω_z(v,w) on the tangent
lift (Y(x),dY(v),dY(w)). The derivatives of Y are computed along
curves in the fiber. For a projectable field this computes the relative
Lie derivative. For a vertical field it computes the fiber Lie derivative.
The derivative graph records both directional derivatives explicitly. -/
def LieValue {s : S} (A : X → E × E × E → ℝ)
    (Y : Fiber f s → E) (x : Fiber f s)
    (c d : FiberCurve (E := E) x) (k : ℝ) : Prop :=
  ∃ p q : E,
    HasDerivAt (fun t : ℝ => chartForward (E := E) x.val (c.pt t).val
      (Y (c.pt t))) p 0 ∧
    HasDerivAt (fun t : ℝ => chartForward (E := E) x.val (d.pt t).val
      (Y (d.pt t))) q 0 ∧
    fderiv ℝ (A x.val) ((chartAt E x.val) x.val, velocity c, velocity d)
      (chartForward (E := E) x.val x.val (Y x), p, q) = k

def LieZero {s : S} (A : X → E × E × E → ℝ)
    (Y : Fiber f s → E) : Prop :=
  ∀ (x : Fiber f s) (c d : FiberCurve (E := E) x),
    LieValue A Y x c d 0

private theorem value_add {s : S} {A : X → E × E × E → ℝ}
    {Y Z : Fiber f s → E} {x : Fiber f s}
    {c d : FiberCurve (E := E) x} {a b : ℝ}
    (hy : LieValue A Y x c d a) (hz : LieValue A Z x c d b) :
    LieValue A (fun y => Y y + Z y) x c d (a + b) := by
  obtain ⟨p, q, hp, hq, he⟩ := hy
  obtain ⟨r, t, hr, ht, hf⟩ := hz
  refine ⟨p + r, q + t, ?_, ?_, ?_⟩
  · simp only [map_add]
    exact hp.add hr
  · simp only [map_add]
    exact hq.add ht
  · simp only [map_add]
    rw [← he, ← hf]
    exact map_add
      (fderiv ℝ (A x.val) ((chartAt E x.val) x.val, velocity c, velocity d))
      (chartForward (E := E) x.val x.val (Y x), p, q)
      (chartForward (E := E) x.val x.val (Z x), r, t)

private theorem value_sub {s : S} {A : X → E × E × E → ℝ}
    {Y Z : Fiber f s → E} {x : Fiber f s}
    {c d : FiberCurve (E := E) x} {a b : ℝ}
    (hy : LieValue A Y x c d a) (hz : LieValue A Z x c d b) :
    LieValue A (fun y => Y y - Z y) x c d (a - b) := by
  obtain ⟨p, q, hp, hq, he⟩ := hy
  obtain ⟨r, t, hr, ht, hf⟩ := hz
  refine ⟨p - r, q - t, ?_, ?_, ?_⟩
  · simp only [map_sub]
    exact hp.sub hr
  · simp only [map_sub]
    exact hq.sub ht
  · simp only [map_sub]
    rw [← he, ← hf]
    exact map_sub
      (fderiv ℝ (A x.val) ((chartAt E x.val) x.val, velocity c, velocity d))
      (chartForward (E := E) x.val x.val (Y x), p, q)
      (chartForward (E := E) x.val x.val (Z x), r, t)

/-- Subtracting a form-preserving lift leaves precisely the Lie
 derivative of the difference field on the fiber. -/
private theorem difference_iff {s : S} {A : X → E × E × E → ℝ}
    {Y Z W : Fiber f s → E} (hy : LieZero A Y)
    (e : ∀ x, Z x - Y x = W x) : LieZero A Z ↔ LieZero A W := by
  constructor
  · intro hz x c d
    have h := value_sub (hz x c d) (hy x c d)
    have hw : (fun y => Z y - Y y) = W := funext e
    rw [hw, sub_zero] at h
    exact h
  · intro hw x c d
    have h := value_add (hw x c d) (hy x c d)
    have hz : (fun y => W y + Y y) = Z :=
      funext fun y => (sub_eq_iff_eq_add.mp (e y)).symm
    rw [hz, add_zero] at h
    exact h

variable {B : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace S] [ChartedSpace B S]

/-- Projection onto the vertical tangent using the given splitting. -/
def verticalPart (H : SmoothLift (E := E) (B := B) f) (x : X) (v : E) :
    LinearMap.ker (differential (E := E) (B := B) f x) :=
  ⟨v - H.val x (differential (E := E) (B := B) f x v), by
    change differential (E := E) (B := B) f x
      (v - H.val x (differential (E := E) (B := B) f x v)) = 0
    rw [map_sub, H.property.1 x, sub_self]⟩

theorem verticalPart_val (H : SmoothLift (E := E) (B := B) f) (x : X)
    (v : LinearMap.ker (differential (E := E) (B := B) f x)) :
    verticalPart H x v.val = v := by
  apply Subtype.ext
  have hv : differential (E := E) (B := B) f x v.val = 0 := v.property
  change v.val - H.val x (differential (E := E) (B := B) f x v.val) = v.val
  rw [hv, map_zero, sub_zero]

variable {V : X → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  (j : ∀ x : X, LinearMap.ker (differential (E := E) (B := B) f x) ≃ₗ[ℝ] V x)
  (H : SmoothLift (E := E) (B := B) f)
  (twoForm : ∀ x : X, V x →ₗ[ℝ] V x →ₗ[ℝ] ℝ)

/-- Extend the relative form by annihilating the reference horizontal
 distribution. The same extension is used to test every lift. -/
def extendForm (x : X) (v w : E) : ℝ :=
  twoForm x (j x (verticalPart H x v)) (j x (verticalPart H x w))

theorem extendForm_vertical (x : X)
    (v w : LinearMap.ker (differential (E := E) (B := B) f x)) :
    extendForm j H twoForm x v.val w.val = twoForm x (j x v) (j x w) := by
  simp only [extendForm, verticalPart_val]

/-- Tangent map of the inverse total-space chart at its coordinate argument. -/
def fromChart (a : X) (z : E) : E →ₗ[ℝ] E :=
  (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
    (fun y : E => (chartAt E a).symm y) z).toLinearMap

def chartForm (a : X) (p : E × E × E) : ℝ :=
  extendForm j H twoForm ((chartAt E a).symm p.1)
    (fromChart a p.1 p.2.1) (fromChart a p.1 p.2.2)

def coordinateVector (a : X) (v : V a) : E :=
  chartForward (E := E) a a (verticalReal (j a) v)

def formDerivative (a : X) (u v w : V a) : ℝ :=
  fderiv ℝ (fun z : E => chartForm j H twoForm a
    (z, coordinateVector j a v, coordinateVector j a w))
    ((chartAt E a) a) (coordinateVector j a u)

variable [∀ x, Module ℂ (V x)]

/-- The vertical complex structure in total-space coordinates, extended
 by zero on the reference horizontal distribution. -/
def chartJ (a : X) (p : E × E) : E :=
  let y := (chartAt E a).symm p.1
  let v := verticalPart H y (fromChart a p.1 p.2)
  chartForward (E := E) a y (verticalReal (j y) (Complex.I • j y v))

def complexDerivative (a : X) (u v : V a) : E :=
  fderiv ℝ (fun z : E => chartJ j H a (z, coordinateVector j a v))
    ((chartAt E a) a) (coordinateVector j a u)

/-- A smooth relative Kähler form. The cyclic derivative and the
 Nijenhuis expression are tested only on vertical tangent vectors.
 Multiplication by I in V represents the vertical complex structure. -/
structure FiberwiseKahler where
  form : ∀ x : X, V x →ₗ[ℝ] V x →ₗ[ℝ] ℝ
  smoothJ : ∀ (a : X) (v : E),
    ContDiffAt ℝ ∞ (chartJ j H a) ((chartAt E a) a, v)
  integrable : ∀ (a : X) (u v : V a),
    complexDerivative j H a (Complex.I • u) v -
      complexDerivative j H a (Complex.I • v) u +
      chartJ j H a ((chartAt E a) a,
        complexDerivative j H a v u - complexDerivative j H a u v) = 0
  smoothForm : ∀ (a : X) (v w : E),
    ContDiffAt ℝ ∞ (chartForm j H form a) ((chartAt E a) a, v, w)
  skew : ∀ (a : X) (v w : V a), form a v w = -form a w v
  invariant : ∀ (a : X) (v w : V a),
    form a (Complex.I • v) (Complex.I • w) = form a v w
  positive : ∀ (a : X) (v : V a), v ≠ 0 → 0 < form a v (Complex.I • v)
  closed : ∀ (a : X) (u v w : V a),
    formDerivative j H form a u v w + formDerivative j H form a v w u +
      formDerivative j H form a w u v = 0

/-- Preservation of the relative form, tested on local real base
 fields in the chart centered at s and on all pairs of vertical curves. -/
def Preserves (G : FiberwiseKahler j H)
    (K : SmoothLift (E := E) (B := B) f) : Prop :=
  ∀ (s : S) (u : B → B), ContDiffAt ℝ ∞ u ((chartAt B s) s) →
    LieZero (chartForm j H G.form)
      (fun x : Fiber f s => K.val x.val (u ((chartAt B s) (f x.val))))

/-- On X_s the base field has the single value u(s). Conversely every
 base tangent vector is realized by a locally constant coordinate field. -/
theorem preserves_iff_values (G : FiberwiseKahler j H)
    (K : SmoothLift (E := E) (B := B) f) :
    Preserves j H G K ↔
      ∀ (s : S) (b : B), LieZero (chartForm j H G.form)
        (fun x : Fiber f s => K.val x.val b) := by
  constructor
  · intro h s b
    exact h s (fun _ : B => b) contDiffAt_const
  · intro h s u _
    have hu : (fun x : Fiber f s => K.val x.val (u ((chartAt B s) (f x.val)))) =
        (fun x : Fiber f s => K.val x.val (u ((chartAt B s) s))) := by
      funext x
      exact congrArg (fun t : S => K.val x.val (u ((chartAt B s) t))) x.property
    rw [hu]
    exact h s (u ((chartAt B s) s))

abbrev VerticalField (f : X → S) (s : S) :=
  (x : Fiber f s) → LinearMap.ker (differential (E := E) (B := B) f x.val)

/-- Vanishing of the Lie derivative of the restricted form ω_s.
 The field takes values in ker(df), and all curves lie in X_s.
 The extension used by chartForm restricts to ω_s by extendForm_vertical. -/
def FiberSymplectic (G : FiberwiseKahler j H) (s : S)
    (U : VerticalField (E := E) (B := B) f s) : Prop :=
  LieZero (chartForm j H G.form) (fun x : Fiber f s => (U x).val)

def fiberJ (s : S) (U : VerticalField (E := E) (B := B) f s) :
    VerticalField (E := E) (B := B) f s :=
  fun x => (j x.val).symm (Complex.I • j x.val (U x))

variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [∀ x, IsScalarTower ℝ ℂ (V x)]

/-- The real field whose (1,0) part is D_x(b). Under the realification
 convention of VerticalChangeOfRealLifts this is D_x(b) plus its conjugate. -/
def changeField (D : SmoothTensor j) (s : S) (b : B) :
    VerticalField (E := E) (B := B) f s :=
  fun x => (j x.val).symm (D.val x.val b)

/-- Complex linearity turns the change for ib into J_s times the
 real change for b. -/
theorem changeField_I (D : SmoothTensor j) (s : S) (b : B) :
    changeField j D s (Complex.I • b) = fiberJ j s (changeField j D s b) := by
  funext x
  change (j x.val).symm (D.val x.val (Complex.I • b)) =
    (j x.val).symm (Complex.I • (j x.val) ((j x.val).symm (D.val x.val b)))
  rw [LinearEquiv.apply_symm_apply, map_smul]

variable [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold 𝓘(ℂ, B) ∞ S]

/-- The unique smooth corrected splitting furnished by the classification
 of vertical changes with fixed Dolbeault component. -/
def changedLift (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ f)
    (D : SmoothTensor j) : SmoothLift (E := E) (B := B) f :=
  Classical.choose (((classification j hf H H).2 D).exists)

theorem changedLift_spec (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ f)
    (D : SmoothTensor j) : Correction j H (changedLift j H hf D) D :=
  (Classical.choose_spec (((classification j hf H H).2 D).exists)).1

/-- The symplectic equations for a complex-linear variation of a real
 horizontal lift, the intermediate step in the proof of Lemma 6.8. -/
theorem preserves_iff_fiberwise
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ f)
    (G : FiberwiseKahler j H) (hH : Preserves j H G H)
    (D : SmoothTensor j) :
    Preserves j H G (changedLift j H hf D) ↔
      ∀ (s : S) (b : B),
        FiberSymplectic j H G s (changeField j D s b) ∧
        FiberSymplectic j H G s (fiberJ j s (changeField j D s b)) := by
  have hc := (correction_iff j H (changedLift j H hf D) D).mp
    (changedLift_spec j H hf D)
  have hbase := (preserves_iff_values j H G H).mp hH
  have step (s : S) (b : B) :
      LieZero (chartForm j H G.form)
        (fun x : Fiber f s => (changedLift j H hf D).val x.val b) ↔
      FiberSymplectic j H G s (changeField j D s b) := by
    unfold FiberSymplectic
    apply difference_iff (hbase s b)
    intro x
    exact (hc x.val b).symm
  rw [preserves_iff_values j H G (changedLift j H hf D)]
  constructor
  · intro hK s b
    refine ⟨(step s b).mp (hK s b), ?_⟩
    rw [← changeField_I j D s b]
    exact (step s (Complex.I • b)).mp (hK s (Complex.I • b))
  · intro h s b
    exact (step s b).mpr (h s b).1

end

end NzLean.VariationNonabelianHodgeStructure.SymplecticLiftVariation
