import NonlinearBKNMorphism.Geometry.KahlerFibrations.FiberKahlerDescent
import Mathlib.Tactic.Abel

noncomputable section

open NonlinearHodge.PaperGeometry TopologicalSpace
open scoped Manifold Topology ContDiff BigOperators

namespace NzLean.NonlinearHarmonicMetrics.Definition55

universe u

/- Nonlinear Higgs bundles, Definition 5.5 (def:metric_adapted), line 1870.

The domain is specified in the Preliminaries, subsection on Dolbeault
operators and almost complex structures, def: cpx fiber bundle.
The relevant sentences, with mathematical notation rendered in Unicode,
are “A complex fiber bundle over S is a pair (f,T_{X/S}), where f: X → S
is a smooth fiber bundle over S and T_{X/S} is an integrable complex
structure on T_{X/S}^ℝ.” and “We may regard a complex fiber bundle as a
differentiable family of complex manifolds.” The same definition specifies
that sections of f_* T_{X/S} are smooth and fiberwise holomorphic.

We use this differentiable-family presentation. The paragraph preceding
that definition describes the equivalent smooth vertical endomorphism J.
The subsequent lem:isotrivial_cx_fib_bun separately introduces compatible
atlases with biholomorphic fiber transitions for isotrivial bundles.
The Connections subsection explicitly allows complex structures to vary.
Consequently the product trivializations below are real diffeomorphisms,
with smooth variation of the integrable vertical complex structures. -/

/-- The imported coefficient is the pullback of the Hermitian tensor
on both tangent vectors. -/
theorem coefficient_eval (Y : ComplexManifold.{u}) (form : SuspendedMetric.Tensor Y)
    (φ : Y.model → Y.carrier) (a b z : Y.model) :
    SuspendedMetric.coefficient Y form φ a b z =
      form.eval (φ z, mfderiv 𝓘(ℂ, Y.model) 𝓘(ℂ, Y.model) φ z a,
        mfderiv 𝓘(ℂ, Y.model) 𝓘(ℂ, Y.model) φ z b) := rfl

/-- The convention of PaperGeometry.HarmonicMetricDescent is complex
linearity in the second argument. Hermitian symmetry determines the
conjugate linearity in the first argument. -/
theorem positiveHermitian_iff (Y : ComplexManifold.{u}) (form : SuspendedMetric.Tensor Y) :
    SuspendedMetric.PositiveHermitian Y form ↔
      (∀ (y : Y.carrier) (a b c : Y.model),
        form.eval (y,a,b+c) = form.eval (y,a,b) + form.eval (y,a,c)) ∧
      (∀ (z : ℂ) (y : Y.carrier) (a b : Y.model),
        form.eval (y,a,z • b) = z * form.eval (y,a,b)) ∧
      (∀ (y : Y.carrier) (a b : Y.model),
        form.eval (y,a,b) = star (form.eval (y,b,a))) ∧
      (∀ (y : Y.carrier) (a : Y.model),
        a ≠ 0 → 0 < (form.eval (y,a,a)).re) := by
  constructor
  · intro h
    exact ⟨h.add, h.smul, h.hermitian, h.positive⟩
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

abbrev FiberField (Y : ComplexManifold.{u}) :=
  (y : Y.carrier) → TangentSpace 𝓘(ℂ, Y.model) y

/-- The underlying real tangent of a complex manifold carries its
canonical integrable complex structure. -/
def verticalJ (Y : ComplexManifold.{u}) (y : Y.carrier)
    (v : TangentSpace 𝓘(ℂ, Y.model) y) : TangentSpace 𝓘(ℂ, Y.model) y :=
  Complex.I • v

theorem verticalJ_square (Y : ComplexManifold.{u}) (y : Y.carrier)
    (v : TangentSpace 𝓘(ℂ, Y.model) y) :
    verticalJ Y y (verticalJ Y y v) = -v := by
  unfold verticalJ
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

/-- In the complex charts of each fiber, J is multiplication by i.
The complex atlas supplies the fiberwise integrability. -/
theorem chart_verticalJ (Y : ComplexManifold.{u}) (p y : Y.carrier)
    (v : TangentSpace 𝓘(ℂ, Y.model) y) :
    mfderiv 𝓘(ℂ, Y.model) 𝓘(ℂ, Y.model)
        (fun x : Y.carrier => chartAt Y.model p x) y (verticalJ Y y v) =
      Complex.I • (mfderiv 𝓘(ℂ, Y.model) 𝓘(ℂ, Y.model)
        (fun x : Y.carrier => chartAt Y.model p x) y v) := by
  unfold verticalJ
  rw [map_smul]

/-- Components of a vector field in holomorphic coordinates. -/
def fieldInChart (Y : ComplexManifold.{u}) (p : Y.carrier)
    (V : FiberField Y) (z : Y.model) : Y.model :=
  let c := chartAt Y.model p
  mfderiv 𝓘(ℂ, Y.model) 𝓘(ℂ, Y.model) (fun y : Y.carrier => c y)
    (c.symm z) (V (c.symm z))

def HolomorphicField (Y : ComplexManifold.{u}) (V : FiberField Y) : Prop :=
  ∀ p : Y.carrier, DifferentiableOn ℂ (fieldInChart Y p V) (chartAt Y.model p).target

/-- The display following lem:space_Kah_conn defines infinitesimal
automorphisms as holomorphic fields V for which V + conjugate V is
Killing. In holomorphic coordinates the real field has components W,
since the conjugate field annihilates the holomorphic coordinates.
The equation evaluates the Lie derivative of the real metric on two
constant real coordinate vectors. Completeness of the flow is unnecessary. -/
def infinitesimalAut (Y : ComplexManifold.{u}) (form : SuspendedMetric.Tensor Y) :
    Set (FiberField Y) :=
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  {V | HolomorphicField Y V ∧
    ∀ (p : Y.carrier) (z : Y.model), z ∈ (chartAt Y.model p).target →
      ∀ a b : Y.model,
        let W := fieldInChart Y p V
        let g := fun (x u v : Y.model) =>
          (SuspendedMetric.coefficient Y form (chartAt Y.model p).symm u v x).re
        fderiv ℝ (fun x => g x a b) z (W z) +
          g z (fderiv ℝ W z a) b + g z a (fderiv ℝ W z b) = 0}

/-- Preservation of the Hermitian tensor under pullback, tested on
complex differentiable parametrizations, including inverse coordinate
charts. The formula for the derivatives is `coefficient_eval`. -/
def MetricMap (Y : ComplexManifold.{u}) (form : SuspendedMetric.Tensor Y)
    (f : Y.carrier → Y.carrier) : Prop :=
  MDifferentiable 𝓘(ℂ, Y.model) 𝓘(ℂ, Y.model) f ∧
  ∀ (φ : Y.model → Y.carrier) (z : Y.model),
    MDifferentiableAt 𝓘(ℂ, Y.model) 𝓘(ℂ, Y.model) φ z →
    ∀ a b : Y.model,
      SuspendedMetric.coefficient Y form (f ∘ φ) a b z =
        SuspendedMetric.coefficient Y form φ a b z

theorem metricMap_comp (Y : ComplexManifold.{u}) (form : SuspendedMetric.Tensor Y)
    {f g : Y.carrier → Y.carrier} (hf : MetricMap Y form f) (hg : MetricMap Y form g) :
    MetricMap Y form (f ∘ g) := by
  refine ⟨hf.1.comp hg.1, ?_⟩
  intro φ z hφ a b
  have hcomp : MDifferentiableAt 𝓘(ℂ, Y.model) 𝓘(ℂ, Y.model) (g ∘ φ) z :=
    (hg.1 (φ z)).comp z hφ
  exact (hf.2 (g ∘ φ) z hcomp a b).trans (hg.2 φ z hφ a b)

/-- All biholomorphic isometries, with composition and inversion inherited
from the permutation group of the fiber. -/
def automorphisms (Y : ComplexManifold.{u}) (form : SuspendedMetric.Tensor Y) :
    Subgroup (Equiv.Perm Y.carrier) where
  carrier := {e : Equiv.Perm Y.carrier | MetricMap Y form e ∧ MetricMap Y form e.symm}
  one_mem' := by
    have h : MetricMap Y form (id : Y.carrier → Y.carrier) :=
      ⟨mdifferentiable_id, fun _ _ _ _ _ => rfl⟩
    exact ⟨h, h⟩
  mul_mem' := by
    intro e f he hf
    have hcomp := metricMap_comp Y form
      (f := fun x : Y.carrier => e x) (g := fun x : Y.carrier => f x) he.1 hf.1
    have hcompInv := metricMap_comp Y form
      (f := fun x : Y.carrier => f.symm x) (g := fun x : Y.carrier => e.symm x) hf.2 he.2
    exact ⟨hcomp, hcompInv⟩
  inv_mem' := by
    intro e he
    exact ⟨he.2, he.1⟩

/-- A real Lie group structure of dimension n for the compact-open
topology on the actual automorphism group. The model has n real
coordinates and both group operations are smooth. -/
def RealLieDimension (Y : ComplexManifold.{u}) (form : SuspendedMetric.Tensor Y)
    (n : ℕ) : Prop :=
  let A := ↥(automorphisms Y form)
  let E := Fin n → ℝ
  let I := 𝓘(ℝ, E)
  letI : TopologicalSpace A := TopologicalSpace.generateFrom
    {W : Set A | ∃ K U : Set Y.carrier, IsCompact K ∧ IsOpen U ∧
      W = {e : A | ∀ y ∈ K, e.1 y ∈ U}}
  T2Space A ∧ SecondCountableTopology A ∧
    ∃ charts : ChartedSpace E A,
      letI : ChartedSpace E A := charts
      IsManifold I ∞ A ∧
      ContMDiff (ModelWithCorners.prod I I) I ∞ (fun p : A × A => p.1 * p.2) ∧
      ContMDiff I I ∞ (fun e : A => e⁻¹)

/-- Joint real smoothness of the change of fiber coordinates in the base
parameter and the fiber variable. -/
def SmoothChange (S Y : ComplexManifold.{u}) (U : Set S.carrier)
    (t : S.carrier × Y.carrier → Y.carrier) : Prop :=
  letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  ContMDiffOn (ModelWithCorners.prod 𝓘(ℝ, S.model) 𝓘(ℝ, Y.model))
    𝓘(ℝ, Y.model) ∞ t {q | q.1 ∈ U}

def RealDiffeomorphism (X Y : ComplexManifold.{u}) (e : X.carrier ≃ Y.carrier) : Prop :=
  letI : NormedSpace ℝ X.model := NormedSpace.restrictScalars ℝ ℂ X.model
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  ContMDiff 𝓘(ℝ, X.model) 𝓘(ℝ, Y.model) ∞ (fun x : X.carrier => e x) ∧
  ContMDiff 𝓘(ℝ, Y.model) 𝓘(ℝ, X.model) ∞ (fun y : Y.carrier => e.symm y)

/-- Smooth coefficients in a real product chart. Values of the
representing function outside its coordinate domain are unconstrained. -/
def SmoothCoordinate (S Y : ComplexManifold.{u}) (U : Set S.carrier) (p : Y.carrier)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : (s : S.carrier) → s ∈ U → Y.model → E) : Prop :=
  letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  ∃ t : S.carrier × Y.model → E,
    ContMDiffOn (ModelWithCorners.prod 𝓘(ℝ, S.model) 𝓘(ℝ, Y.model))
      𝓘(ℝ, E) ∞ t {q | q.1 ∈ U ∧ q.2 ∈ (chartAt Y.model p).target} ∧
    ∀ (s : S.carrier) (hs : s ∈ U) (z : Y.model),
      z ∈ (chartAt Y.model p).target → t (s, z) = c s hs z

def fiberPoint (X Y : ComplexManifold.{u}) (e : X.carrier ≃ Y.carrier)
    (p : Y.carrier) (z : Y.model) : X.carrier :=
  e.symm ((chartAt Y.model p).symm z)

/-- Differential of the inverse real fiber coordinate map. -/
def toFiber (X Y : ComplexManifold.{u}) (e : X.carrier ≃ Y.carrier)
    (p : Y.carrier) (z a : Y.model) : X.model :=
  letI : NormedSpace ℝ X.model := NormedSpace.restrictScalars ℝ ℂ X.model
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  mfderiv 𝓘(ℝ, Y.model) 𝓘(ℝ, X.model) (fiberPoint X Y e p) z a

/-- Differential of the forward real fiber coordinate map. -/
def fromFiber (X Y : ComplexManifold.{u}) (e : X.carrier ≃ Y.carrier)
    (p : Y.carrier) (z : Y.model) (v : X.model) : Y.model :=
  letI : NormedSpace ℝ X.model := NormedSpace.restrictScalars ℝ ℂ X.model
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  mfderiv 𝓘(ℝ, X.model) 𝓘(ℝ, Y.model)
    (fun x : X.carrier => chartAt Y.model p (e x)) (fiberPoint X Y e p z) v

/-- The vertical endomorphism expressed in an arbitrary real bundle
chart by transporting J through the two real coordinate differentials. -/
def productJ (X Y : ComplexManifold.{u}) (e : X.carrier ≃ Y.carrier)
    (p : Y.carrier) (z a : Y.model) : Y.model :=
  fromFiber X Y e p z
    (verticalJ X (fiberPoint X Y e p z) (toFiber X Y e p z a))

/-- Differentiable-family presentation of def: cpx fiber bundle.

For a smooth bundle, choose a trivialization about every base point.
Surjectivity gives `fiberNonempty`. A typical smooth fiber can be equipped
with the auxiliary complex atlas of any one fiber when the base is
nonempty. For the empty base its choice is immaterial. The conditions
on `trivialize` and `overlaps` use only the underlying real manifolds.

Conversely `productChart` gives the local product equivalences on the
disjoint union of the fibers. Their base transition is the identity.
The field `overlaps` supplies smooth fiber transitions in both directions.
Every fiber carries its own complex manifold atlas, so its complex
structure is integrable. The vertical bracket differentiates along the
fibers. The field `smoothJ` imposes smoothness of the vertical complex
structure in the real product atlas, as required in the Preliminaries.
This permits variation of the complex structures across the base. -/
structure ComplexFamily (S : ComplexManifold.{u}) where
  baseFinite : FiniteDimensional ℂ S.model
  fiber : S.carrier → ComplexManifold.{u}
  fiberFinite : ∀ s : S.carrier, FiniteDimensional ℂ (fiber s).model
  fiberNonempty : ∀ s : S.carrier, Nonempty (fiber s).carrier
  typical : ComplexManifold.{u}
  typicalFinite : FiniteDimensional ℂ typical.model
  patch : S.carrier → Set S.carrier
  patchOpen : ∀ i, IsOpen (patch i)
  covers : ∀ i, i ∈ patch i
  trivialize : ∀ i s : S.carrier, s ∈ patch i → ((fiber s).carrier ≃ typical.carrier)
  fiberSmooth : ∀ (i s : S.carrier) (h : s ∈ patch i),
    RealDiffeomorphism (fiber s) typical (trivialize i s h)
  overlaps : ∀ i j : S.carrier, ∃ t : S.carrier × typical.carrier → typical.carrier,
    SmoothChange S typical (patch i ∩ patch j) t ∧
    ∀ (s : S.carrier) (hi : s ∈ patch i) (hj : s ∈ patch j) (y : typical.carrier),
      t (s, y) = trivialize j s hj ((trivialize i s hi).symm y)
  smoothJ : ∀ (i : S.carrier) (p : typical.carrier) (a : typical.model),
    SmoothCoordinate S typical (patch i) p (E := typical.model) (fun s hs z =>
      productJ (fiber s) typical (trivialize i s hs) p z a)

variable {S : ComplexManifold.{u}}

/-- Every projection has this equivalent presentation of its underlying
total space as the disjoint union of its fibers. -/
def disjointFibers {X : Type u} (p : X → S.carrier) :
    X ≃ (Σ s : S.carrier, {x : X // p x = s}) where
  toFun x := ⟨p x, ⟨x, rfl⟩⟩
  invFun z := z.2.val
  left_inv _ := rfl
  right_inv := by
    intro z
    rcases z with ⟨s, ⟨x, h⟩⟩
    cases h
    rfl

abbrev FamilyTotal (f : ComplexFamily S) :=
  Σ s : S.carrier, (f.fiber s).carrier

def projection (f : ComplexFamily S) : FamilyTotal f → S.carrier :=
  fun x => x.1

theorem projection_surjective (f : ComplexFamily S) : Function.Surjective (projection f) := by
  intro s
  rcases f.fiberNonempty s with ⟨y⟩
  exact ⟨⟨s, y⟩, rfl⟩

/-- Local product charts over the specified open cover, with smooth
transition maps given by `ComplexFamily.overlaps`. -/
def productChart (f : ComplexFamily S) (i : S.carrier) :
    {x : FamilyTotal f // projection f x ∈ f.patch i} ≃
      (↥(f.patch i) × f.typical.carrier) where
  toFun x := (⟨x.val.1, x.property⟩, f.trivialize i x.val.1 x.property x.val.2)
  invFun z := ⟨⟨z.1.val, (f.trivialize i z.1.val z.1.property).symm z.2⟩, z.1.property⟩
  left_inv := by
    intro x
    rcases x with ⟨⟨s, y⟩, hs⟩
    apply Subtype.ext
    exact congrArg (fun v : (f.fiber s).carrier => (⟨s, v⟩ : FamilyTotal f))
      ((f.trivialize i s hs).symm_apply_apply y)
  right_inv := by
    intro z
    rcases z with ⟨⟨s, hs⟩, y⟩
    exact congrArg (fun v : f.typical.carrier => ((⟨s, hs⟩ : ↥(f.patch i)), v))
      ((f.trivialize i s hs).apply_symm_apply y)

theorem productChart_over (f : ComplexFamily S) (i : S.carrier)
    (x : {x : FamilyTotal f // projection f x ∈ f.patch i}) :
    ((productChart f i) x).1.val = projection f x.val := rfl

/-- Joint smoothness of the evaluations of vertical fields in the real
product atlas. -/
def SmoothVertical (f : ComplexFamily S) (U : Set S.carrier)
    (V : ∀ s : S.carrier, s ∈ U → FiberField (f.fiber s)) : Prop :=
  ∀ (i : S.carrier) (p : f.typical.carrier),
    SmoothCoordinate S f.typical (U ∩ f.patch i) p (E := f.typical.model)
      (fun s hs z =>
        let e := f.trivialize i s hs.2
        fromFiber (f.fiber s) f.typical e p z
          (V s hs.1 (fiberPoint (f.fiber s) f.typical e p z)))

/-- A smooth vertical Hermitian tensor whose restrictions are Kähler.
The paper describes its equivalent smooth vertical (1,1)-form.
The imported `SuspendedMetric.Kahler` includes positive Hermitian tensor
laws, smoothness and closedness of the imaginary part in holomorphic
parametrizations. The last field imposes joint smoothness of the tensor,
including its variation in the base direction. -/
structure FiberwiseKahlerMetric (f : ComplexFamily S) where
  form : ∀ s : S.carrier, SuspendedMetric.Tensor (f.fiber s)
  kahler : ∀ s, SuspendedMetric.Kahler (f.fiber s) (form s)
  smooth : ∀ (i : S.carrier) (p : f.typical.carrier) (a b : f.typical.model),
    SmoothCoordinate S f.typical (f.patch i) p (E := ℂ) (fun s hs z =>
      let e := f.trivialize i s hs
      (form s).eval (fiberPoint (f.fiber s) f.typical e p z,
        toFiber (f.fiber s) f.typical e p z a, toFiber (f.fiber s) f.typical e p z b))

/-- A coordinate-constant vector transported to the base tangent space. -/
def baseVector (B : ComplexManifold.{u}) (p s : B.carrier) (u : B.model) :
    TangentSpace 𝓘(ℂ, B.model) s :=
  let c := chartAt B.model p
  mfderiv 𝓘(ℂ, B.model) 𝓘(ℂ, B.model) (fun z : B.model => c.symm z) (c s) u

/-- The relatively holomorphic almost Higgs field in the paragraph
preceding Definition 5.5. Its values are complex linear on the base
tangent spaces and holomorphic on the entire corresponding fiber.
Smoothness is tested on coordinate vectors in each base chart. -/
structure RelativeHiggs (f : ComplexFamily S) where
  value : ∀ s : S.carrier, TangentSpace 𝓘(ℂ, S.model) s →ₗ[ℂ] FiberField (f.fiber s)
  holomorphic : ∀ s v, HolomorphicField (f.fiber s) (value s v)
  smooth : ∀ (p : S.carrier) (u : S.model),
    SmoothVertical f (chartAt S.model p).source (fun s _ => value s (baseVector S p s u))

def SmoothBase (B : ComplexManifold.{u}) (U : Set B.carrier)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : B.carrier → E) : Prop :=
  letI : NormedSpace ℝ B.model := NormedSpace.restrictScalars ℝ ℂ B.model
  ContMDiffOn 𝓘(ℝ, B.model) 𝓘(ℝ, E) ∞ a U

/-- Real linear combinations inside the complex space of vector fields. -/
def realSum (Y : ComplexManifold.{u}) {n : ℕ} (V : Fin n → FiberField Y)
    (c : Fin n → ℝ) : FiberField Y :=
  ∑ j : Fin n, (c j : ℂ) • V j

/-- A real basis of K, expressed by existence and uniqueness of real
coordinates in the indicated frame. -/
def RealFrame (Y : ComplexManifold.{u}) {n : ℕ} (K : Set (FiberField Y))
    (V : Fin n → FiberField Y) : Prop :=
  Function.Injective (realSum Y V) ∧ Set.range (realSum Y V) = K

/-- A smooth real vector bundle of fields presented by local real bases.
The range condition realizes the fibers as real linear subspaces of the
actual vector fields. The transition matrices have smooth real columns
on overlaps. Ordered pairs of patches include the inverse transitions.
Local ranks allow different ranks on disconnected components. -/
structure RealFieldBundle (f : ComplexFamily S) where
  space : ∀ s : S.carrier, Set (FiberField (f.fiber s))
  patch : S.carrier → Set S.carrier
  patchOpen : ∀ i, IsOpen (patch i)
  covers : ∀ i, i ∈ patch i
  rank : S.carrier → ℕ
  frame : (i : S.carrier) → Fin (rank i) → (s : S.carrier) →
    s ∈ patch i → FiberField (f.fiber s)
  basis : ∀ (i s : S.carrier) (hs : s ∈ patch i),
    RealFrame (f.fiber s) (space s) (fun j : Fin (rank i) => frame i j s hs)
  smooth : ∀ i j, SmoothVertical f (patch i) (frame i j)
  transitions : ∀ (i j : S.carrier) (a : Fin (rank i)),
    ∃ c : Fin (rank j) → S.carrier → ℝ,
      (∀ b, SmoothBase S (patch i ∩ patch j) (c b)) ∧
      ∀ (s : S.carrier) (hi : s ∈ patch i) (hj : s ∈ patch j),
        frame i a s hi =
          realSum (f.fiber s) (fun b : Fin (rank j) => frame j b s hj) (fun b => c b s)

/-- Subtraction in each fiber follows from its real frame. -/
theorem fieldBundle_sub_mem {f : ComplexFamily S} (K : RealFieldBundle f) (s : S.carrier)
    {A B : FiberField (f.fiber s)} (hA : A ∈ K.space s) (hB : B ∈ K.space s) :
    A - B ∈ K.space s := by
  have h := (K.basis s s (K.covers s)).2
  rw [← h] at hA hB ⊢
  rcases hA with ⟨a, rfl⟩
  rcases hB with ⟨b, rfl⟩
  refine ⟨fun j => a j - b j, ?_⟩
  simp only [realSum, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]

/-- The condition k_s ∩ i k_s = {0}. -/
def TotallyReal (Y : ComplexManifold.{u}) (K : Set (FiberField Y)) : Prop :=
  K ∩ Set.image (fun V : FiberField Y => Complex.I • V) K = ({0} : Set (FiberField Y))

/-- The internal sum of the given real space and its imaginary multiple. -/
def complexification (Y : ComplexManifold.{u}) (K : Set (FiberField Y)) :
    Set (FiberField Y) :=
  {V | ∃ A ∈ K, ∃ B ∈ K, V = A + Complex.I • B}

/-- The intersection condition in Definition 5.5 makes the displayed sum
an internal direct sum. Both real components of a complexified field are
uniquely determined. -/
theorem decomposition_unique {f : ComplexFamily S} (K : RealFieldBundle f) (s : S.carrier)
    (ht : TotallyReal (f.fiber s) (K.space s))
    {A B C D : FiberField (f.fiber s)}
    (ha : A ∈ K.space s) (hb : B ∈ K.space s)
    (hc : C ∈ K.space s) (hd : D ∈ K.space s)
    (he : A + Complex.I • B = C + Complex.I • D) : A = C ∧ B = D := by
  have hdiff : A - C = Complex.I • (D - B) := by
    calc
      A - C = (A + Complex.I • B) - (C + Complex.I • B) := by abel
      _ = (C + Complex.I • D) - (C + Complex.I • B) := by rw [he]
      _ = Complex.I • (D - B) := by
        rw [smul_sub]
        abel
  have hmem : A - C ∈ K.space s ∩
      Set.image (fun V : FiberField (f.fiber s) => Complex.I • V) (K.space s) :=
    ⟨fieldBundle_sub_mem K s ha hc, D - B, fieldBundle_sub_mem K s hd hb, hdiff.symm⟩
  unfold TotallyReal at ht
  rw [ht] at hmem
  have hac : A = C := sub_eq_zero.mp (Set.mem_singleton_iff.mp hmem)
  refine ⟨hac, ?_⟩
  rw [hac] at he
  have hi : Complex.I • B = Complex.I • D := add_left_cancel he
  have hh : -(Complex.I • (Complex.I • B)) = -(Complex.I • (Complex.I • D)) :=
    congrArg (fun V : FiberField (f.fiber s) => -(Complex.I • V)) hi
  simpa only [smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg] using hh

abbrev ScalarForm (B : ComplexManifold.{u}) :=
  (s : B.carrier) → TangentSpace 𝓘(ℂ, B.model) s →ₗ[ℂ] ℂ

/-- Membership in A^{1,0}(S,k^ℂ) includes fiberwise membership and
smooth complex coefficient one-forms in every local real frame.
The coefficient functions are constrained only on their own patches. -/
def SmoothInComplexification {f : ComplexFamily S} (K : RealFieldBundle f)
    (θ : RelativeHiggs f) : Prop :=
  (∀ s v, θ.value s v ∈ complexification (f.fiber s) (K.space s)) ∧
  ∀ i : S.carrier, ∃ a : Fin (K.rank i) → ScalarForm S,
    (∀ (j : Fin (K.rank i)) (p : S.carrier) (u : S.model),
      SmoothBase S (K.patch i ∩ (chartAt S.model p).source)
        (fun s => a j s (baseVector S p s u))) ∧
    ∀ (s : S.carrier) (h : s ∈ K.patch i) (v : TangentSpace 𝓘(ℂ, S.model) s),
      θ.value s v = ∑ j : Fin (K.rank i), (a j s v) • K.frame i j s h

/-- The two independently defined predicates on a fiberwise metric. -/
structure MetricPredicates (f : ComplexFamily S) where
  autFinite : Prop
  thetaAdapted : RelativeHiggs f → Prop

/-- Nonlinear Higgs bundles, Definition 5.5, def:metric_adapted.

Aut-finiteness chooses a single finite real dimension before quantifying
over the base. Adaptedness for θ chooses a smooth real vector bundle on
S consisting fiberwise of holomorphic Killing fields. Each fiber meets
its imaginary multiple only at zero, giving the direct complexification
proved in `decomposition_unique`. The given θ must be a smooth (1,0)-form
valued in this complexification. The two predicates are independent.
Adaptedness imposes neither aut-finiteness nor Higgs integrability.

This definition supplies the metric predicates used for conjugation and
the Simpson mechanism. The parent comparison in Theorems 1.16 and 6.32
still requires the geometry of arbitrary curve families, the actual
moduli spaces and the nonabelian Hodge comparison. -/
def metricPredicates (f : ComplexFamily S) (m : FiberwiseKahlerMetric f) :
    MetricPredicates f where
  autFinite := ∃ n : ℕ, ∀ s : S.carrier, RealLieDimension (f.fiber s) (m.form s) n
  thetaAdapted := fun θ => ∃ K : RealFieldBundle f,
    (∀ s : S.carrier, K.space s ⊆ infinitesimalAut (f.fiber s) (m.form s)) ∧
    (∀ s : S.carrier, TotallyReal (f.fiber s) (K.space s)) ∧
    SmoothInComplexification K θ

end NzLean.NonlinearHarmonicMetrics.Definition55

end
