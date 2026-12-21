import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HarmonicBundleGeometry

noncomputable section

open NonlinearHodge.PaperGeometry TopologicalSpace
open scoped Manifold Topology ContDiff BigOperators

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.Simpson

/-!
Li–Sheng, arXiv:2602.13838v3, §§4–5, lines 1567–1599 and 1871–1892.
The real space of symmetries and its basis are fixed on the model fiber.
Its bundle on the base is obtained by descent using actual push-forwards.

Smoothness is tested in the realization as families of vector fields.
The tests use ordinary real derivatives on finite-dimensional parameter
spaces, including the fiber coordinate. Parameter derivatives of every
order must be represented by elements of the prescribed real subspace.
The presentation of that subspace carries no independently chosen
topology or norm.
-/

universe u

/-- Algebraic coordinates for the real space of symmetries. -/
structure RealModel where
  carrier : Type u
  [groupInst : AddCommGroup carrier]
  [moduleInst : Module ℝ carrier]

instance realModelGroup (M : RealModel.{u}) : AddCommGroup M.carrier := M.groupInst

instance realModelModule (M : RealModel.{u}) : Module ℝ M.carrier := M.moduleInst

abbrev FieldOn (Y : ComplexManifold.{u}) := Y.carrier → Y.model

/-- Express a field in the fixed chart centered at y. -/
def fieldInChart (Y : ComplexManifold.{u}) (V : FieldOn Y)
    (y : Y.carrier) (z : Y.model) : Y.model :=
  let p := unchart Y y z
  changeTangent Y p y p (V p)

/-- Coordinate formula for the Lie derivative of a covariant two-tensor.
It applies to both the metric and the relative alternating form. -/
def metricLieDerivative (Y : ComplexManifold.{u}) (h : Tensor2 Y)
    (V : FieldOn Y) : Tensor2 Y :=
  fun y u v =>
    let D := realDerivative (fieldInChart Y V y) (center Y y)
    scalarDerivative (tensorCoefficients Y h y u v) (center Y y) (V y) +
      h y (D u) v + h y u (D v)

/-- Line 1567. Holomorphic vector fields with Killing real part. -/
def InfinitesimalIsometry (Y : ComplexManifold.{u}) (h : Tensor2 Y)
    (V : FieldOn Y) : Prop :=
  (∀ y, DifferentiableAt ℂ (fieldInChart Y V y) (center Y y)) ∧
  ∀ y u v, metricLieDerivative Y h V y u v = 0

/-- One fixed totally real subspace of fields on Y with an algebraic
basis and a linear coordinate identification onto precisely that space.
Membership in the infinitesimal isometries is checked against the model
metric in OrdinarySimpson. No bracket closure or rank is prescribed. -/
structure SymmetrySpace (Y : ComplexManifold.{u}) where
  fields : Set (FieldOn Y)
  zero_mem : (0 : FieldOn Y) ∈ fields
  sub_mem : ∀ {V W : FieldOn Y}, V ∈ fields → W ∈ fields → V - W ∈ fields
  scalar_mem : ∀ {V : FieldOn Y}, V ∈ fields → ∀ r : ℝ, (r : ℂ) • V ∈ fields
  totallyReal : ∀ {V : FieldOn Y}, V ∈ fields → Complex.I • V ∈ fields → V = 0
  basisIndex : Type u
  basis : basisIndex → FieldOn Y
  realSpan : ∀ V : FieldOn Y, V ∈ fields ↔
    ∃ (s : Finset basisIndex) (a : basisIndex → ℝ),
      V = ∑ i ∈ s, (a i : ℂ) • basis i
  independent : ∀ (s : Finset basisIndex) (a : basisIndex → ℝ),
    (∑ i ∈ s, (a i : ℂ) • basis i) = (0 : FieldOn Y) →
      ∀ i ∈ s, a i = 0
  model : RealModel.{u}
  realize : model.carrier → FieldOn Y
  injective : Function.Injective realize
  realize_add : ∀ u v, realize (u + v) = realize u + realize v
  realize_smul : ∀ (r : ℝ) u, realize (r • u) = (r : ℂ) • realize u
  realize_range : ∀ V : FieldOn Y, V ∈ fields ↔
    ∃ u : model.carrier, realize u = V

theorem realize_mem {Y : ComplexManifold.{u}} (K : SymmetrySpace Y)
    (u : K.model.carrier) : K.realize u ∈ K.fields :=
  (K.realize_range _).mpr ⟨u, rfl⟩

theorem realize_sub {Y : ComplexManifold.{u}} (K : SymmetrySpace Y)
    (u v : K.model.carrier) :
    K.realize (u - v) = K.realize u - K.realize v := by
  apply eq_sub_iff_add_eq.mpr
  rw [← K.realize_add, sub_add_cancel]

section SmoothFields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiate only the parameters, with the fiber point fixed.
The result is a single field on the entire model fiber. -/
def parameterDerivative (Y : ComplexManifold.{u}) (F : E → FieldOn Y)
    (x : E) (n : ℕ) (v : Fin n → E) : FieldOn Y :=
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  fun y => iteratedFDeriv ℝ n (fun z : E => F z y) x v

/-- Smooth families in the real subspace W of smooth vector fields.
Joint smoothness supplies the derivatives in fiber charts. The second
condition keeps the parameter derivatives in W, including order zero. -/
def SmoothFieldFamilyAt (Y : ComplexManifold.{u}) (W : Set (FieldOn Y))
    (F : E → FieldOn Y) (x : E) : Prop :=
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  (∀ y : Y.carrier, ContDiffAt ℝ ∞
    (fun p : E × Y.model => fieldInChart Y (F p.1) y p.2)
    (x, center Y y)) ∧
  ∀ (n : ℕ) (v : Fin n → E), parameterDerivative Y F x n v ∈ W

def SmoothInSpace {Y : ComplexManifold.{u}} (K : SymmetrySpace Y)
    (a : E → K.model.carrier) (x : E) : Prop :=
  SmoothFieldFamilyAt Y K.fields (fun z => K.realize (a z)) x

/-- Smoothness depends only on the realized subspace and family.
Changing the linear coordinate presentation preserves the test. -/
theorem smoothInSpace_congr {Y : ComplexManifold.{u}}
    (K L : SymmetrySpace Y) (a : E → K.model.carrier) (b : E → L.model.carrier)
    (x : E) (hk : K.fields = L.fields)
    (he : ∀ z, K.realize (a z) = L.realize (b z)) :
    SmoothInSpace K a x ↔ SmoothInSpace L b x := by
  have hf : (fun z => K.realize (a z)) = (fun z => L.realize (b z)) := funext he
  unfold SmoothInSpace
  rw [hk, hf]

/-- Every parameter derivative has one unique coefficient representing
it simultaneously at all points of the fiber. -/
theorem field_derivative {Y : ComplexManifold.{u}} (K : SymmetrySpace Y)
    {a : E → K.model.carrier} {x : E} (h : SmoothInSpace K a x)
    (n : ℕ) (v : Fin n → E) :
    ∃! u : K.model.carrier,
      K.realize u = parameterDerivative Y (fun z => K.realize (a z)) x n v := by
  obtain ⟨u, hu⟩ := (K.realize_range _).mp (h.2 n v)
  exact ⟨u, hu, fun w hw => K.injective (hw.trans hu.symm)⟩

/-- Coordinate interpretation of smoothness in the real subspace of
smooth fields. Joint smoothness tests the evaluations in fiber charts.
For differentiation in the subspace, each parameter differential must
have a single model coordinate valid on the entire fiber. The following
criterion recovers these coordinates at every order, without imposing
a rank bound or a separate norm on the real model. -/
theorem smoothInSpace_iff_modelDerivatives {Y : ComplexManifold.{u}}
    (K : SymmetrySpace Y) (a : E → K.model.carrier) (x : E) :
    SmoothInSpace K a x ↔
      (letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
       ∀ y : Y.carrier, ContDiffAt ℝ ∞
         (fun p : E × Y.model => fieldInChart Y (K.realize (a p.1)) y p.2)
         (x, center Y y)) ∧
      ∀ n : ℕ, ∃! D : (Fin n → E) → K.model.carrier,
        ∀ (v : Fin n → E) (y : Y.carrier), K.realize (D v) y =
          parameterDerivative Y (fun z => K.realize (a z)) x n v y := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro n
    have hd (v : Fin n → E) := (K.realize_range _).mp (h.2 n v)
    refine ⟨fun v => (hd v).choose, ?_, ?_⟩
    · intro v y
      exact congrFun (hd v).choose_spec y
    · intro D hD
      funext v
      apply K.injective
      funext y
      exact (hD v y).trans (congrFun (hd v).choose_spec y).symm
  · rintro ⟨hs, hd⟩
    refine ⟨hs, ?_⟩
    intro n v
    obtain ⟨D, hD, _⟩ := hd n
    exact (K.realize_range _).mpr ⟨D v, funext (hD v)⟩

end SmoothFields

/-- The graph of conjugation on the complexification of the fixed real
subspace, evaluated on full fields. -/
def Conjugates {Y : ComplexManifold.{u}} (K : SymmetrySpace Y)
    (P Q : FieldOn Y) : Prop :=
  ∃ a ∈ K.fields, ∃ b ∈ K.fields,
    P = a + Complex.I • b ∧ Q = a - Complex.I • b

/-- Total reality makes conjugation independent of decomposition. -/
theorem conjugate_unique {Y : ComplexManifold.{u}} (K : SymmetrySpace Y)
    {P Q Q' : FieldOn Y} (h : Conjugates K P Q) (h' : Conjugates K P Q') :
    Q = Q' := by
  obtain ⟨a, ha, b, hb, hp, hq⟩ := h
  obtain ⟨c, hc, d, hd, hp', hq'⟩ := h'
  have e : a - c = Complex.I • (d - b) := by
    rw [smul_sub]
    apply sub_eq_iff_eq_add.mpr
    have he : a + Complex.I • b =
        (Complex.I • d - Complex.I • b + c) + Complex.I • b := by
      rw [add_comm (Complex.I • d - Complex.I • b) c, add_assoc c, sub_add_cancel]
      exact hp.symm.trans hp'
    exact add_right_cancel he
  have hm : Complex.I • (d - b) ∈ K.fields := by
    rw [← e]
    exact K.sub_mem ha hc
  have hdb : d = b := sub_eq_zero.mp (K.totallyReal (K.sub_mem hd hb) hm)
  subst d
  rw [sub_self, smul_zero] at e
  have hac : a = c := sub_eq_zero.mp e
  rw [hq, hq', hac]

theorem conjugate_reverse {Y : ComplexManifold.{u}} (K : SymmetrySpace Y)
    {P Q : FieldOn Y} (h : Conjugates K P Q) : Conjugates K Q P := by
  obtain ⟨a, ha, b, hb, hp, hq⟩ := h
  have hn : -b ∈ K.fields := by
    have hs := K.sub_mem K.zero_mem hb
    rw [zero_sub] at hs
    exact hs
  refine ⟨a, ha, -b, hn, ?_, ?_⟩
  · rw [hq, smul_neg, sub_eq_add_neg]
  · rw [hp, smul_neg, sub_neg_eq_add]

abbrev FieldForm (S Y : ComplexManifold.{u}) :=
  S.carrier → S.model → FieldOn Y

abbrev ModelForm (S : ComplexManifold.{u}) (M : RealModel.{u}) :=
  S.carrier → S.model → M.carrier

/-- Real linearity and smoothness on the base tangent bundle in a
fixed full-fiber chart. -/
def SmoothModelForm (S : ComplexManifold.{u}) {Y : ComplexManifold.{u}}
    (K : SymmetrySpace Y) (U : Set S.carrier) (L : ModelForm S K.model) : Prop :=
  letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
  ∀ s, s ∈ U →
    (∀ v w, L s (v + w) = L s v + L s w) ∧
    (∀ (r : ℝ) v, L s ((r : ℂ) • v) = r • L s v) ∧
    ∀ v : S.model, SmoothInSpace K (fun z : S.model × S.model =>
      let t := unchart S s z.1
      L t (changeTangent S s t t z.2)) (center S s, v)

/-- Smooth linear changes of bundle coordinates carry every smooth
parameter family of fields to a smooth parameter family. The base
point and the input field can both vary with the parameters. -/
def SmoothTransitionAt (S : ComplexManifold.{u}) {Y : ComplexManifold.{u}}
    (K : SymmetrySpace Y)
    (P : S.carrier → (K.model.carrier ≃ₗ[ℝ] K.model.carrier))
    (s : S.carrier) : Prop :=
  letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set E), IsOpen U → ∀ x ∈ U,
    ∀ (q : E → S.model) (a : E → K.model.carrier),
      q x = center S s → ContDiffOn ℝ ∞ q U →
      (∀ z ∈ U, SmoothInSpace K a z) →
      SmoothInSpace K (fun z => P (unchart S s (q z)) (a z)) x

/-- Smooth evaluated fields on the product, including the tangent
argument expressed in the fixed base chart. -/
def SmoothCoefficients (S Y : ComplexManifold.{u}) (U : Set S.carrier)
    (F : FieldForm S Y) : Prop :=
  ∀ s, s ∈ U → ∀ (v : S.model) (y : Y.carrier),
    smoothAtR (fun z : (S.model × S.model) × Y.model =>
      let t := unchart S s z.1.1
      fieldInChart Y (F t (changeTangent S s t t z.1.2)) y z.2)
      ((center S s, v), center Y y)

def FormOfType (S Y : ComplexManifold.{u}) (U : Set S.carrier)
    (epsilon : ℂ) (F : FieldForm S Y) : Prop :=
  SmoothCoefficients S Y U F ∧
  ∀ s, s ∈ U → ∀ y : Y.carrier,
    realLinear (fun v : S.model => F s v y) ∧
    ∀ v, F s (Complex.I • v) y = epsilon • F s v y

/-- Real and imaginary bundle coefficients realize a complexified form
and its conjugate. The respective types are opposite. -/
structure AdaptedOn (S Y : ComplexManifold.{u}) (K : SymmetrySpace Y)
    (U : Set S.carrier) (epsilon : ℂ) (F Fc : FieldForm S Y)
    (P Q : ModelForm S K.model) : Prop where
  form : FormOfType S Y U epsilon F
  conjugateForm : FormOfType S Y U (-epsilon) Fc
  realSmooth : SmoothModelForm S K U P
  imaginarySmooth : SmoothModelForm S K U Q
  coefficients : ∀ s, s ∈ U → ∀ v,
    F s v = K.realize (P s v) + Complex.I • K.realize (Q s v) ∧
    Fc s v = K.realize (P s v) - Complex.I • K.realize (Q s v)

theorem AdaptedOn.conjugates {S Y : ComplexManifold.{u}} {K : SymmetrySpace Y}
    {U : Set S.carrier} {epsilon : ℂ} {F Fc : FieldForm S Y}
    {P Q : ModelForm S K.model} (h : AdaptedOn S Y K U epsilon F Fc P Q)
    (s : S.carrier) (hs : s ∈ U) (v : S.model) :
    Conjugates K (F s v) (Fc s v) :=
  ⟨K.realize (P s v), realize_mem K _, K.realize (Q s v), realize_mem K _,
    h.coefficients s hs v⟩

/-! Unitary charts and descent of their fixed real symmetry space. -/

def UnitaryChart (X S Y : ComplexManifold.{u}) (f : X.carrier → S.carrier)
    (g : Tensor2 X) (h : Tensor2 Y) (a : FiberChart X S Y f) : Prop :=
  ∀ x, f x ∈ a.base →
    (∀ u, Vertical X S f x u →
      dSmooth X Y a.fiberCoord x (Complex.I • u) =
        Complex.I • dSmooth X Y a.fiberCoord x u) ∧
    ∀ u v, Vertical X S f x u → Vertical X S f x v →
      h (a.fiberCoord x) (dSmooth X Y a.fiberCoord x u)
        (dSmooth X Y a.fiberCoord x v) = g x u v

/-- Lines 1586–1599. The push-forward preserves the real subspace.
The right logarithmic derivative in every real base direction is a
field in that same subspace. Both orders of charts are tested. -/
def CompatibleCharts (X S Y : ComplexManifold.{u}) (f : X.carrier → S.carrier)
    (K : SymmetrySpace Y) (a b : FiberChart X S Y f) : Prop :=
  let U := a.base ∩ b.base
  let change := fun (s : S.carrier) (y : Y.carrier) =>
    a.fiberCoord (b.assemble s y)
  (∀ s, s ∈ U → ∀ V ∈ K.fields, ∃ W ∈ K.fields,
    ∀ y, dSmooth Y Y (change s) y (V y) = W (change s y)) ∧
  ∃ A : FieldForm S Y, SmoothCoefficients S Y U A ∧
    ∀ s, s ∈ U → ∀ v, A s v ∈ K.fields ∧
      ∀ y, dSmooth S Y (fun t => change t y) s v = A s v (change s y)

/-- A fixed representative of the unitary atlas class, its model fiber,
its real symmetry space, and the corresponding linear transitions. -/
structure OrdinaryContext (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) where
  Y : ComplexManifold.{u}
  K : SymmetrySpace Y
  atlas : Set (FiberChart X S Y f)
  transition : FiberChart X S Y f → FiberChart X S Y f → S.carrier →
    (K.model.carrier ≃ₗ[ℝ] K.model.carrier)

section Frames

variable {X S : ComplexManifold.{u}} {f : X.carrier → S.carrier}

abbrev FrameAt (A : OrdinaryContext X S f) (s : S.carrier) :=
  {a : FiberChart X S A.Y f // a ∈ A.atlas ∧ s ∈ a.base}

/-- Smooth linear descent data for the real symmetry bundle.
Every transition is the push-forward by the actual change of unitary
coordinates. Identity and cocycle laws give the fiber trivializations. -/
structure SmoothSymmetryBundle (A : OrdinaryContext X S f) : Prop where
  cover : ∀ s : S.carrier, ∃ a ∈ A.atlas, s ∈ a.base
  identity : ∀ (s : S.carrier) (a : FrameAt A s) (u : A.K.model.carrier),
    A.transition a.val a.val s u = u
  cocycle : ∀ (s : S.carrier) (a b c : FrameAt A s) (u : A.K.model.carrier),
    A.transition a.val b.val s (A.transition b.val c.val s u) =
      A.transition a.val c.val s u
  smooth : ∀ (s : S.carrier) (a b : FrameAt A s),
    SmoothTransitionAt S A.K (A.transition a.val b.val) s
  push : ∀ (s : S.carrier) (a b : FrameAt A s) (u : A.K.model.carrier)
      (y : A.Y.carrier),
    let g := fun z : A.Y.carrier => a.val.fiberCoord (b.val.assemble s z)
    dSmooth A.Y A.Y g y (A.K.realize u y) =
      A.K.realize (A.transition a.val b.val s u) (g y)

/-- The actual descended real fiber consists of compatible coordinates
in all frames available at the base point. -/
def symmetryFiber (A : OrdinaryContext X S f) (s : S.carrier) :
    Submodule ℝ (FrameAt A s → A.K.model.carrier) where
  carrier := {u | ∀ a b : FrameAt A s,
    u a = A.transition a.val b.val s (u b)}
  zero_mem' := by
    intro a b
    exact (map_zero (A.transition a.val b.val s)).symm
  add_mem' := by
    intro u v hu hv a b
    change u a + v a = A.transition a.val b.val s (u b + v b)
    rw [map_add, ← hu a b, ← hv a b]
  smul_mem' := by
    intro r u hu a b
    change r • u a = A.transition a.val b.val s (r • u b)
    rw [map_smul, ← hu a b]

/-- Evaluation in any frame gives a linear trivialization. -/
def symmetryFrame (A : OrdinaryContext X S f) (h : SmoothSymmetryBundle A)
    (s : S.carrier) (a : FrameAt A s) :
    ↥(symmetryFiber A s) ≃ₗ[ℝ] A.K.model.carrier where
  toFun v := v.val a
  invFun u := ⟨fun b => A.transition b.val a.val s u, by
    intro b c
    exact (h.cocycle s b c a u).symm⟩
  left_inv v := by
    apply Subtype.ext
    funext b
    have hv : ∀ b c : FrameAt A s,
        v.val b = A.transition b.val c.val s (v.val c) := v.property
    exact (hv b a).symm
  right_inv u := h.identity s a u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem symmetryFrame_change (A : OrdinaryContext X S f)
    (h : SmoothSymmetryBundle A) (s : S.carrier) (a b : FrameAt A s)
    (v : ↥(symmetryFiber A s)) :
    symmetryFrame A h s a v =
      A.transition a.val b.val s (symmetryFrame A h s b v) := by
  have hv : ∀ c d : FrameAt A s,
      v.val c = A.transition c.val d.val s (v.val d) := v.property
  exact hv a b

/-- A smooth one-form with values in the descended real bundle. -/
structure BundleOneForm (A : OrdinaryContext X S f) where
  coeff : FiberChart X S A.Y f → ModelForm S A.K.model
  smooth : ∀ a ∈ A.atlas, SmoothModelForm S A.K a.base (coeff a)
  glues : ∀ (s : S.carrier) (a b : FrameAt A s) (v : S.model),
    coeff a.val s v = A.transition a.val b.val s (coeff b.val s v)

def BundleOneForm.value {A : OrdinaryContext X S f} (q : BundleOneForm A)
    (s : S.carrier) (v : S.model) : ↥(symmetryFiber A s) :=
  ⟨fun a => q.coeff a.val s v, by
    intro a b
    exact q.glues s a b v⟩

theorem BundleOneForm.value_in_frame {A : OrdinaryContext X S f}
    (q : BundleOneForm A) (h : SmoothSymmetryBundle A)
    (s : S.carrier) (a : FrameAt A s) (v : S.model) :
    symmetryFrame A h s a (q.value s v) = q.coeff a.val s v := rfl

/-- Surjectivity of push-forward on the prescribed real space.
Together with the forward condition in CompatibleCharts this expresses
(g_ab)_* K = K in the atlas compatibility definition at lines 1585–1591.
The other compatibility condition concerns the velocity in every real
base direction. -/
theorem SmoothSymmetryBundle.push_onto {A : OrdinaryContext X S f}
    (h : SmoothSymmetryBundle A) (s : S.carrier) (a b : FrameAt A s)
    (W : FieldOn A.Y) (hW : W ∈ A.K.fields) :
    ∃ V ∈ A.K.fields, ∀ y : A.Y.carrier,
      dSmooth A.Y A.Y (fun z => a.val.fiberCoord (b.val.assemble s z)) y (V y) =
        W (a.val.fiberCoord (b.val.assemble s y)) := by
  obtain ⟨u, hu⟩ := (A.K.realize_range W).mp hW
  obtain ⟨v, hv⟩ := (A.transition a.val b.val s).surjective u
  refine ⟨A.K.realize v, realize_mem A.K v, ?_⟩
  intro y
  rw [← hu, ← hv]
  exact h.push s a b v y

end Frames

end ComplexFiberBundle.Geometry.HarmonicMetrics.Simpson

end
