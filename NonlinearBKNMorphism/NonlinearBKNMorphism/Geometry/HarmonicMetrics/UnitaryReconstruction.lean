import NonlinearBKNMorphism.Geometry.HarmonicMetrics.UnitarySymmetryBundle

noncomputable section

open NonlinearHodge.PaperGeometry TopologicalSpace
open scoped Manifold Topology ContDiff BigOperators

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.Simpson

/-!
Li–Sheng, arXiv:2602.13838v3, Definition of a symplectic connection
at lines 1525–1527, Proposition 4.12, and the Simpson mechanism in §5.
The symplectic condition below uses the relative Lie derivative directly.
The Chern coefficients and Higgs conjugate use the same real form and
one fixed compatible atlas.
-/

universe u

section Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

def part10 (L : E → F) (v : E) : F :=
  (2 : ℂ)⁻¹ • (L v - Complex.I • L (Complex.I • v))

def part01 (L : E → F) (v : E) : F :=
  (2 : ℂ)⁻¹ • (L v + Complex.I • L (Complex.I • v))

def ordinaryEquations (dA dB conjugate : E) (p c t : F) : Prop :=
  dB = dA - conjugate ∧ t = (2 : ℂ)⁻¹ • (p - c)

theorem ordinaryEquations_iff (dA dB conjugate : E) (p c t : F) :
    ordinaryEquations dA dB conjugate p c t ↔
      dA = dB + conjugate ∧ p = c + (2 : ℂ) • t := by
  constructor
  · rintro ⟨hD, ht⟩
    refine ⟨(eq_sub_iff_add_eq.mp hD).symm, ?_⟩
    rw [ht, smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0),
      one_smul, add_comm c, sub_add_cancel]
  · rintro ⟨hD, hp⟩
    refine ⟨eq_sub_iff_add_eq.mpr hD.symm, ?_⟩
    have hpc : p - c = (2 : ℂ) • t :=
      sub_eq_iff_eq_add.mpr (hp.trans (add_comm _ _))
    rw [hpc, smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]

/-- The real-form involution gives tc = φ(t). The metric conjugate
in the paper is its negative, accounting for the sign in both formulas. -/
def ordinaryReconstruction (dA dB tc : E) (p c t : F) : Prop :=
  ordinaryEquations dA dB (-tc) p c t ∧
  dA = dB + (-tc) ∧ p = c + (2 : ℂ) • t

theorem ordinaryReconstruction_iff (dA dB tc : E) (p c t : F) :
    ordinaryReconstruction dA dB tc p c t ↔
      dB = dA + tc ∧ t = (2 : ℂ)⁻¹ • (p - c) := by
  constructor
  · rintro ⟨hf, _⟩
    simpa only [ordinaryEquations, sub_neg_eq_add] using hf
  · intro h
    have hf : ordinaryEquations dA dB (-tc) p c t := by
      simpa only [ordinaryEquations, sub_neg_eq_add] using h
    exact ⟨hf, (ordinaryEquations_iff dA dB (-tc) p c t).mp hf⟩

theorem ordinary_chern_forced (dA dB conjugate : E) (p c t : F)
    (h : ordinaryEquations dA dB conjugate p c t) :
    c = p - (2 : ℂ) • t := by
  have he := (ordinaryEquations_iff dA dB conjugate p c t).mp h
  exact eq_sub_iff_add_eq.mpr he.2.symm

end Calculus

/-! Pure lifts and the relative Lie derivative. -/

/-- A complex-linear splitting induces the canonical A Dolbeault operator. -/
theorem pure_lift (X S : ComplexManifold.{u}) (C : ComplexFamily X S)
    (x : X.carrier) (v : S.model) :
    dbarDifference X S (complexA X) (asFamily X S C) x v = 0 := by
  simp only [dbarDifference, antiComponent, complexA, asFamily, map_smul,
    smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel, smul_zero, neg_zero]

/-- Extend the vertical form by the vertical projection along C.
The relative Lie derivative on vertical arguments is computed using
this extension. Its horizontal field is the C-lift of an arbitrary
smooth real vector field on an arbitrary open set of the base. -/
def PreservesRelativeForm (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) (g : Tensor2 X) (C : ComplexFamily X S) : Prop :=
  ∀ (U : Set S.carrier), IsOpen U → ∀ V : FieldOn S,
    (∀ s, s ∈ U → smoothAtR (fieldInChart S V s) (center S s)) →
    ∀ x, f x ∈ U → ∀ u v,
      Vertical X S f x u → Vertical X S f x v →
      metricLieDerivative X (relativeForm X S f C (complexA X) g)
        (fun y => C y (V (f y))) x u v = 0

/-- The extension kills horizontal vectors, and relativeForm_vertical
identifies its restriction with the given fiberwise form. -/
theorem relativeForm_horizontal (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) (H C : ComplexFamily X S) (g : Tensor2 X)
    (hg : FiberMetric X S f H g) (hc : RealLift X S f (asFamily X S C))
    (x : X.carrier) (v : S.model) (w : X.model) :
    relativeForm X S f C (complexA X) g x (C x v) w = 0 := by
  have hp : dHol X S f x (C x v) = v := hc.2.2 x v
  have hz (z : X.model) : g x 0 z = 0 := by
    simpa only [map_zero] using hg.2.1 x 0 z
  simp only [relativeForm, verticalPart, hp, sub_self, complexA, smul_zero, hz]

/-- The symplectic almost connection is the (1,0) part of a pure
real connection preserving the relative Kähler form. -/
def SymplecticLift (X S : ComplexManifold.{u}) (f : X.carrier → S.carrier)
    (g : Tensor2 X) (C : ComplexFamily X S) : Prop :=
  RealLift X S f (asFamily X S C) ∧
  (∀ x v, dbarDifference X S (complexA X) (asFamily X S C) x v = 0) ∧
  PreservesRelativeForm X S f g C

theorem symplecticLift_iff (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) (g : Tensor2 X) (C : ComplexFamily X S) :
    SymplecticLift X S f g C ↔
      RealLift X S f (asFamily X S C) ∧ PreservesRelativeForm X S f g C := by
  constructor
  · intro h
    exact ⟨h.1, h.2.2⟩
  · rintro ⟨hl, hd⟩
    exact ⟨hl, pure_lift X S C, hd⟩

/-- The B-linear part of H provides a representative for the canonical
B Dolbeault operator in an ordinary unitary frame. -/
def linearLiftB (X S : ComplexManifold.{u}) (H : ComplexFamily X S)
    (J : Family X X) : Family X S :=
  fun x v => (2 : ℂ)⁻¹ • (H x v - J x (H x (Complex.I • v)))

theorem linearLiftB_spec (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) (H : ComplexFamily X S)
    (J : Family X X) (theta : Family X S)
    (hH : FlatHolomorphic X S f H) (hT : HolomorphicHiggs X S f J theta)
    (x : X.carrier) (v : S.model) :
    dHol X S f x (linearLiftB X S H J x v) = v ∧
    linearLiftB X S H J x (Complex.I • v) = J x (linearLiftB X S H J x v) := by
  have hp (w : S.model) : dHol X S f x (H x w) = w := hH.lift.2.2 x w
  have hn (w : X.model) : J x (-w) = -J x w := by
    simpa using (hT.linearJ x).2 (-1 : ℝ) w
  have hs (w z : X.model) : J x (w - z) = J x w - J x z := by
    simp only [sub_eq_add_neg, (hT.linearJ x).1, hn]
  have hh (w : X.model) : J x ((2 : ℂ)⁻¹ • w) = (2 : ℂ)⁻¹ • J x w := by
    simpa using (hT.linearJ x).2 ((2 : ℝ)⁻¹) w
  constructor
  · unfold linearLiftB
    rw [map_smul, map_sub, hT.projects, hp v, hp (Complex.I • v),
      smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add,
      ← two_smul ℂ v, smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0),
      one_smul]
  · unfold linearLiftB
    rw [hh, hs, hT.squareJ, smul_smul, Complex.I_mul_I, neg_one_smul,
      map_neg, hn, sub_neg_eq_add, sub_neg_eq_add, add_comm]

section FrameCoordinates

variable {X S Y : ComplexManifold.{u}} {f : X.carrier → S.carrier}

def frameValue (a : FiberChart X S Y f) (R : Family X S) : FieldForm S Y :=
  fun s v y => dSmooth X Y a.fiberCoord (a.assemble s y) (R (a.assemble s y) v)

def frame01 (a : FiberChart X S Y f) (R : Family X S) : FieldForm S Y :=
  fun s v y => part01 (fun w => frameValue a R s w y) v

def frame10 (a : FiberChart X S Y f) (R : Family X S) : FieldForm S Y :=
  fun s v y => part10 (fun w => frameValue a R s w y) v

end FrameCoordinates

/-- Proposition 4.12 prescribes the Chern coefficients b and φ(b).
Here b is the canonical A Dolbeault operator minus the product operator.
The real and imaginary parts of the Higgs field are global smooth forms
in the same descended real bundle. The five frame identities include
both directions of the ordinary Simpson reconstruction. -/
def OrdinaryFrameEquations (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) (A : OrdinaryContext X S f)
    (H C : ComplexFamily X S) (J : Family X X) (theta : Family X S)
    (P Q : BundleOneForm A) (a : FiberChart X S A.Y f) : Prop :=
  ∃ (b bc t tc : FieldForm S A.Y) (br bi : ModelForm S A.K.model),
    AdaptedOn S A.Y A.K a.base (-Complex.I) b bc br bi ∧
    AdaptedOn S A.Y A.K a.base Complex.I t tc (P.coeff a) (Q.coeff a) ∧
    ∀ s, s ∈ a.base → ∀ v : S.model,
      frame01 a (asFamily X S H) s v = b s v ∧
      frame01 a (asFamily X S C) s v = b s v ∧
      frame10 a (asFamily X S C) s v = bc s v ∧
      frameValue a theta s v = t s v ∧
      ∀ y : A.Y.carrier,
        ordinaryReconstruction (b s v y)
          (frame01 a (linearLiftB X S H J) s v y) (tc s v y)
          (H (a.assemble s y) v) (C (a.assemble s y) v) (theta (a.assemble s y) v)

/-- Extract the Chern coefficient and Higgs conjugation identities as
equalities of entire fields. Both conjugations use exactly A.K. -/
theorem OrdinaryFrameEquations.coefficient_laws
    {X S : ComplexManifold.{u}} {f : X.carrier → S.carrier}
    {A : OrdinaryContext X S f} {H C : ComplexFamily X S}
    {J : Family X X} {theta : Family X S} {P Q : BundleOneForm A}
    {a : FiberChart X S A.Y f}
    (h : OrdinaryFrameEquations X S f A H C J theta P Q a)
    (s : S.carrier) (hs : s ∈ a.base) (v : S.model) :
    frame01 a (asFamily X S C) s v = frame01 a (asFamily X S H) s v ∧
    Conjugates A.K (frame01 a (asFamily X S H) s v)
      (frame10 a (asFamily X S C) s v) ∧
    ∃ q : FieldOn A.Y, Conjugates A.K (frameValue a theta s v) q ∧
      ∀ y : A.Y.carrier,
        frame01 a (linearLiftB X S H J) s v y =
          frame01 a (asFamily X S H) s v y + q y ∧
        theta (a.assemble s y) v = (2 : ℂ)⁻¹ •
          (H (a.assemble s y) v - C (a.assemble s y) v) := by
  obtain ⟨b, bc, t, tc, br, bi, hb, ht, he⟩ := h
  obtain ⟨hl, hc, hu, hv, hr⟩ := he s hs v
  refine ⟨hc.trans hl.symm, ?_, tc s v, ?_, ?_⟩
  · rw [hl, hu]
    exact hb.conjugates s hs v
  · rw [hv]
    exact ht.conjugates s hs v
  · intro y
    rw [hl]
    exact (ordinaryReconstruction_iff _ _ _ _ _ _).mp (hr y)

/-- The compatible unitary atlas is fixed externally. The model metric
realizes g in these charts. Its real symmetry bundle simultaneously
supplies the Chern coefficients and the conjugation of the Higgs field. -/
def OrdinarySimpson (X S : ComplexManifold.{u}) (f : X.carrier → S.carrier)
    (A : OrdinaryContext X S f) (H : ComplexFamily X S)
    (J : Family X X) (theta : Family X S) (g : Tensor2 X) : Prop :=
  ∃ (h : Tensor2 A.Y) (C : ComplexFamily X S) (P Q : BundleOneForm A),
    ModelKahler A.Y h ∧
    (∀ V ∈ A.K.fields, InfinitesimalIsometry A.Y h V) ∧
    SymplecticLift X S f g C ∧
    SmoothSymmetryBundle A ∧
    (∀ a ∈ A.atlas, UnitaryChart X S A.Y f g h a ∧
      OrdinaryFrameEquations X S f A H C J theta P Q a) ∧
    ∀ a ∈ A.atlas, ∀ b ∈ A.atlas, CompatibleCharts X S A.Y f A.K a b

end ComplexFiberBundle.Geometry.HarmonicMetrics.Simpson

end
