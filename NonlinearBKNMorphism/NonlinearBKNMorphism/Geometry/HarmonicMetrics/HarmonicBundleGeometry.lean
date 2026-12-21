import NonlinearBKNMorphism.Geometry.FlatBundles.HolomorphicMonodromy
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section

open NonlinearHodge.PaperGeometry TopologicalSpace
open scoped Manifold Topology ContDiff BigOperators

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.Simpson

/-!
Li–Sheng, arXiv:2602.13838v3, §§1, 4 and 6.1.
Geometric ingredients of Definition 6.33.

The A realization supplies the common real manifold. Tangent vectors
are expressed by their holomorphic components in preferred charts.
All tangent indices are transported into fixed charts before taking
derivatives. The second complex atlas is realized by a real
diffeomorphism to a complex manifold.
-/

universe u

/-- The actual hypotheses on the project's complex manifolds. -/
theorem manifold_properties (M : ComplexManifold.{u}) :
    FiniteDimensional ℂ M.model ∧
    IsManifold 𝓘(ℂ, M.model) ⊤ M.carrier ∧
    T2Space M.carrier ∧ SecondCountableTopology M.carrier :=
  ⟨M.finiteModel, M.smoothAtlas, M.hausdorff, M.countableBasis⟩

section Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

def smoothAtR (f : E → F) (x : E) : Prop :=
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  letI : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  ContDiffAt ℝ ∞ f x

def scalarSmoothAt (f : E → ℝ) (x : E) : Prop :=
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  ContDiffAt ℝ ∞ f x

def realDerivative (f : E → F) (x v : E) : F :=
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  letI : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  fderiv ℝ f x v

def scalarDerivative (f : E → ℝ) (x v : E) : ℝ :=
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  fderiv ℝ f x v

def realLinear (L : E → F) : Prop :=
  (∀ v w : E, L (v + w) = L v + L w) ∧
  ∀ (r : ℝ) (v : E), L ((r : ℂ) • v) = (r : ℂ) • L v

private theorem smoothAtR_add {f g : E → F} {x : E}
    (hf : smoothAtR f x) (hg : smoothAtR g x) :
    smoothAtR (fun z => f z + g z) x := by
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  letI : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  have h : ContDiffAt ℝ ∞ f x := hf
  have k : ContDiffAt ℝ ∞ g x := hg
  exact h.add k

private theorem realLinear_add {L M : E → F}
    (hL : realLinear L) (hM : realLinear M) :
    realLinear (fun v => L v + M v) := by
  constructor
  · intro v w
    change L (v + w) + M (v + w) = (L v + M v) + (L w + M w)
    rw [hL.1, hM.1]
    exact add_add_add_comm _ _ _ _
  · intro r v
    change L ((r : ℂ) • v) + M ((r : ℂ) • v) = (r : ℂ) • (L v + M v)
    rw [hL.2, hM.2, smul_add]

end Calculus

/-! Tangent coordinates on the common smooth manifold. -/

def center (M : ComplexManifold.{u}) (x : M.carrier) : M.model :=
  (chartAt M.model x) x

def unchart (M : ComplexManifold.{u}) (x : M.carrier) (z : M.model) : M.carrier :=
  (chartAt M.model x).symm z

def localMap (M N : ComplexManifold.{u}) (f : M.carrier → N.carrier)
    (x : M.carrier) (z : M.model) : N.model :=
  (chartAt N.model (f x)) (f (unchart M x z))

def dHol (M N : ComplexManifold.{u}) (f : M.carrier → N.carrier)
    (x : M.carrier) : M.model →L[ℂ] N.model :=
  fderiv ℂ (localMap M N f x) (center M x)

def dSmooth (M N : ComplexManifold.{u}) (f : M.carrier → N.carrier)
    (x : M.carrier) (v : M.model) : N.model :=
  realDerivative (localMap M N f x) (center M x) v

/-- Change from tangent coordinates at a to those at b, evaluated at p. -/
def changeTangent (M : ComplexManifold.{u}) (a b p : M.carrier) :
    M.model →L[ℂ] M.model :=
  fderiv ℂ (fun z : M.model => (chartAt M.model b) (unchart M a z))
    ((chartAt M.model a) p)

abbrev Family (X S : ComplexManifold.{u}) := X.carrier → S.model → X.model

abbrev ComplexFamily (X S : ComplexManifold.{u}) :=
  X.carrier → (S.model →L[ℂ] X.model)

def asFamily (X S : ComplexManifold.{u}) (H : ComplexFamily X S) : Family X S :=
  fun x v => H x v

def complexA (X : ComplexManifold.{u}) : Family X X :=
  fun _ v => Complex.I • v

def Vertical (X S : ComplexManifold.{u}) (f : X.carrier → S.carrier)
    (x : X.carrier) (v : X.model) : Prop :=
  dHol X S f x v = 0

/-- Transport both tangent indices into the fixed coordinate systems. -/
def coefficients (X S : ComplexManifold.{u}) (f : X.carrier → S.carrier)
    (L : Family X S) (x : X.carrier) (v : S.model) (z : X.model) : X.model :=
  let y := unchart X x z
  changeTangent X y x y (L y (changeTangent S (f x) (f y) (f y) v))

/-- Joint smoothness in the point and the tangent argument. -/
def SmoothFamily (X S : ComplexManifold.{u}) (f : X.carrier → S.carrier)
    (L : Family X S) : Prop :=
  ∀ (x : X.carrier) (v : S.model),
    smoothAtR (fun p : X.model × S.model => coefficients X S f L x p.2 p.1)
      (center X x, v)

private theorem smoothFamily_add (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) (L M : Family X S)
    (hL : SmoothFamily X S f L) (hM : SmoothFamily X S f M) :
    SmoothFamily X S f (fun x v => L x v + M x v) := by
  intro x v
  have he : (fun p : X.model × S.model =>
      coefficients X S f (fun y w => L y w + M y w) x p.2 p.1) =
      (fun p : X.model × S.model =>
        coefficients X S f L x p.2 p.1 + coefficients X S f M x p.2 p.1) := by
    funext p
    let y := unchart X x p.1
    let w := changeTangent S (f x) (f y) (f y) p.2
    exact map_add (changeTangent X y x y) (L y w) (M y w)
  rw [he]
  exact smoothAtR_add (hL x v) (hM x v)

def RealLift (X S : ComplexManifold.{u}) (f : X.carrier → S.carrier)
    (L : Family X S) : Prop :=
  SmoothFamily X S f L ∧ (∀ x, realLinear (L x)) ∧
  ∀ x v, dHol X S f x (L x v) = v

def productMap (X S Y : ComplexManifold.{u})
    (a : S.carrier → Y.carrier → X.carrier) (s : S.carrier) (y : Y.carrier)
    (z : S.model × Y.model) : X.model :=
  (chartAt X.model (a s y)) (a (unchart S s z.1) (unchart Y y z.2))

/-- A smooth trivialization by an entire model fiber over an open set. -/
structure FiberChart (X S Y : ComplexManifold.{u}) (f : X.carrier → S.carrier) where
  base : Set S.carrier
  openBase : IsOpen base
  fiberCoord : X.carrier → Y.carrier
  assemble : S.carrier → Y.carrier → X.carrier
  leftInv : ∀ x, f x ∈ base → assemble (f x) (fiberCoord x) = x
  rightInv : ∀ s, s ∈ base → ∀ y,
    f (assemble s y) = s ∧ fiberCoord (assemble s y) = y
  continuousCoord : ∀ x, f x ∈ base → ContinuousAt fiberCoord x
  continuousInv : ∀ s, s ∈ base → ∀ y,
    ContinuousAt (fun p : S.carrier × Y.carrier => assemble p.1 p.2) (s, y)
  smoothCoord : ∀ x, f x ∈ base →
    smoothAtR (localMap X Y fiberCoord x) (center X x)
  smoothInv : ∀ s, s ∈ base → ∀ y,
    smoothAtR (productMap X S Y assemble s y) (center S s, center Y y)

def SmoothFiberBundle (X S : ComplexManifold.{u}) (f : X.carrier → S.carrier) : Prop :=
  Function.Surjective f ∧ Continuous f ∧
  (∀ x, smoothAtR (localMap X S f x) (center X x)) ∧
  ∃ Y : ComplexManifold.{u}, ∀ s : S.carrier,
    ∃ a : FiberChart X S Y f, s ∈ a.base

def HolomorphicSubmersion (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) : Prop :=
  MDifferentiable 𝓘(ℂ, X.model) 𝓘(ℂ, S.model) f ∧
  ∀ x, Function.Surjective (fun v => dHol X S f x v)

/-- Holomorphicity of the bundle map and the vanishing bracket on
commuting base coordinate fields. For a vertical map the bracket is
the Higgs integrability equation. -/
def HolomorphicCommuting (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) (L : ComplexFamily X S) : Prop :=
  let A := asFamily X S L
  (∀ (x : X.carrier) (v : S.model), DifferentiableAt ℂ
    (fun p : X.model × S.model => coefficients X S f A x p.2 p.1)
    (center X x, v)) ∧
  ∀ (x : X.carrier) (v w : S.model),
    fderiv ℂ (coefficients X S f A x w) (center X x) (L x v) =
    fderiv ℂ (coefficients X S f A x v) (center X x) (L x w)

/-- Lines 298–302 and 1264. A flat holomorphic connection is an
integrable holomorphic splitting. Completeness of parallel transport
is a separate condition in the paper and is absent in Definition 6.33. -/
structure FlatHolomorphic (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) (H : ComplexFamily X S) : Prop where
  submersion : HolomorphicSubmersion X S f
  lift : RealLift X S f (asFamily X S H)
  flatness : HolomorphicCommuting X S f H

/-- The integrable total complex structure determines the B Dolbeault
operator. A smooth identification with a complex manifold transports
the common projection and the Higgs field to their holomorphic
realizations. The complex-linear vertical field is integrable. -/
structure HolomorphicHiggs (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) (J : Family X X) (theta : Family X S) : Prop where
  smoothJ : SmoothFamily X X (fun x => x) J
  linearJ : ∀ x, realLinear (J x)
  squareJ : ∀ x u, J x (J x u) = -u
  projects : ∀ x u, dHol X S f x (J x u) = Complex.I • dHol X S f x u
  smoothTheta : SmoothFamily X S f theta
  linearTheta : ∀ x, realLinear (theta x)
  complexTheta : ∀ x v, theta x (Complex.I • v) = J x (theta x v)
  vertical : ∀ x v, Vertical X S f x (theta x v)
  realization : ∃ (B : ComplexManifold.{u}) (e : Homeomorph X.carrier B.carrier)
      (T : ComplexFamily B S),
    (∀ x, smoothAtR (localMap X B e x) (center X x)) ∧
    (∀ y, smoothAtR (localMap B X e.symm y) (center B y)) ∧
    (∀ x u, dSmooth X B e x (J x u) = Complex.I • dSmooth X B e x u) ∧
    (∀ x v, dSmooth X B e x (theta x v) = T (e x) v) ∧
    HolomorphicSubmersion B S (fun y => f (e.symm y)) ∧
    (∀ y v, Vertical B S (fun z => f (e.symm z)) y (T y v)) ∧
    HolomorphicCommuting B S (fun y => f (e.symm y)) T

/-! Reference operators and their quotient interpretation in §6.1. -/

/-- A real splitting represents its complexification on the
antiholomorphic base tangent modulo antiholomorphic vertical vectors.
The two reference representatives are fixed on the common bundle. -/
structure ReferencePair (X S : ComplexManifold.{u}) (f : X.carrier → S.carrier) where
  A : Family X S
  B : Family X S
  liftA : RealLift X S f A
  liftB : RealLift X S f B

theorem referencePair_nonempty (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) (H : ComplexFamily X S)
    (h : FlatHolomorphic X S f H) : Nonempty (ReferencePair X S f) :=
  ⟨⟨asFamily X S H, asFamily X S H, h.lift, h.lift⟩⟩

/-- The holomorphic vertical coefficient of a real reference splitting
on an antiholomorphic base argument, relative to the canonical operator. -/
def antiComponent (X S : ComplexManifold.{u}) (J : Family X X)
    (R : Family X S) : Family X S :=
  fun x v => (2 : ℂ)⁻¹ • (R x v + J x (R x (Complex.I • v)))

def VerticalZeroOne (X S : ComplexManifold.{u}) (f : X.carrier → S.carrier)
    (J : Family X X) (a : Family X S) : Prop :=
  SmoothFamily X S f a ∧
  (∀ x, realLinear (a x)) ∧
  (∀ x v, Vertical X S f x (a x v)) ∧
  ∀ x v, J x (a x (Complex.I • v)) = a x v

/-- Two representatives differing by a vertical map define the same
operator precisely when that difference has zero antiholomorphic part. -/
theorem reference_kernel (X S : ComplexManifold.{u}) (J : Family X X)
    (hJ : ∀ x, realLinear (J x)) (R Z : Family X S) :
    antiComponent X S J (fun x v => R x v + Z x v) = antiComponent X S J R ↔
      ∀ x v, J x (Z x (Complex.I • v)) = -(Z x v) := by
  have split : antiComponent X S J (fun x v => R x v + Z x v) =
      (fun x v => antiComponent X S J R x v + antiComponent X S J Z x v) := by
    funext x v
    dsimp only [antiComponent]
    rw [(hJ x).1, add_add_add_comm (R x v) (Z x v)
      (J x (R x (Complex.I • v))) (J x (Z x (Complex.I • v))), smul_add]
  rw [split]
  constructor
  · intro h x v
    have he : antiComponent X S J R x v + antiComponent X S J Z x v =
        antiComponent X S J R x v := congrFun (congrFun h x) v
    have hz : antiComponent X S J Z x v = 0 :=
      add_left_cancel (he.trans (add_zero _).symm)
    have h0 := congrArg (fun w : X.model => (2 : ℂ) • w) hz
    simp only [antiComponent, smul_smul,
      mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul, smul_zero] at h0
    exact add_left_cancel (h0.trans (add_neg_cancel (Z x v)).symm)
  · intro h
    funext x v
    change antiComponent X S J R x v +
      (2 : ℂ)⁻¹ • (Z x v + J x (Z x (Complex.I • v))) = antiComponent X S J R x v
    rw [h x v, add_neg_cancel, smul_zero, add_zero]

/-- Starting with a pure lift, every smooth vertical (0,1)-form is
realized as the coefficient of a real reference splitting. -/
theorem realize_reference (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) (J : Family X X) (L a : Family X S)
    (hJ : ∀ x, realLinear (J x)) (hL : RealLift X S f L)
    (hc : ∀ x v, J x (L x (Complex.I • v)) = -(L x v))
    (ha : VerticalZeroOne X S f J a) :
    ∃ R : Family X S, RealLift X S f R ∧ antiComponent X S J R = a := by
  refine ⟨(fun x v => L x v + a x v), ?_, ?_⟩
  · refine ⟨smoothFamily_add X S f L a hL.1 ha.1,
      fun x => realLinear_add (hL.2.1 x) (ha.2.1 x), ?_⟩
    intro x v
    have hv : dHol X S f x (a x v) = 0 := ha.2.2.1 x v
    change dHol X S f x (L x v + a x v) = v
    rw [map_add, hL.2.2 x v, hv, add_zero]
  · funext x v
    dsimp only [antiComponent]
    rw [(hJ x).1, hc x v, ha.2.2.2 x v,
      add_add_add_comm (L x v) (a x v) (-(L x v)) (a x v),
      add_neg_cancel, zero_add, ← two_smul ℂ (a x v), smul_smul,
      inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]

/-- Canonical Dolbeault operator minus the fixed reference operator. -/
def dbarDifference (X S : ComplexManifold.{u}) (J : Family X X)
    (R : Family X S) (x : X.carrier) (v : S.model) : X.model :=
  -(antiComponent X S J R x v)

/-! Fiber metrics and effective twisting isomorphisms. -/

abbrev Tensor2 (X : ComplexManifold.{u}) :=
  X.carrier → X.model → X.model → ℝ

def tensorCoefficients (X : ComplexManifold.{u}) (g : Tensor2 X)
    (x : X.carrier) (u v : X.model) (z : X.model) : ℝ :=
  let y := unchart X x z
  g y (changeTangent X x y y u) (changeTangent X x y y v)

def SmoothSymmetric (X : ComplexManifold.{u}) (g : Tensor2 X) : Prop :=
  (∀ (x : X.carrier) (u v : X.model), scalarSmoothAt
    (fun p : X.model × X.model × X.model => tensorCoefficients X g x p.2.1 p.2.2 p.1)
    (center X x, u, v)) ∧
  (∀ x u v, g x u v = g x v u) ∧
  (∀ x u v w, g x (u + v) w = g x u w + g x v w) ∧
  ∀ x (r : ℝ) u v, g x ((r : ℂ) • u) v = r * g x u v

/-- Exterior differentiation in the three commuting coordinate directions. -/
def exterior2 (X : ComplexManifold.{u}) (omega : Tensor2 X)
    (x : X.carrier) (u v w : X.model) : ℝ :=
  scalarDerivative (tensorCoefficients X omega x v w) (center X x) u +
  scalarDerivative (tensorCoefficients X omega x w u) (center X x) v +
  scalarDerivative (tensorCoefficients X omega x u v) (center X x) w

def ModelKahler (Y : ComplexManifold.{u}) (h : Tensor2 Y) : Prop :=
  SmoothSymmetric Y h ∧
  (∀ y u, u ≠ 0 → 0 < h y u u) ∧
  (∀ y u v, h y (Complex.I • u) (Complex.I • v) = h y u v) ∧
  ∀ y u v w, exterior2 Y (fun z a b => h z (Complex.I • a) b) y u v w = 0

def verticalPart (X S : ComplexManifold.{u}) (f : X.carrier → S.carrier)
    (H : ComplexFamily X S) (x : X.carrier) (u : X.model) : X.model :=
  u - H x (dHol X S f x u)

/-- A relative metric is represented by its extension by zero along H. -/
def FiberMetric (X S : ComplexManifold.{u}) (f : X.carrier → S.carrier)
    (H : ComplexFamily X S) (g : Tensor2 X) : Prop :=
  SmoothSymmetric X g ∧
  (∀ x v u, g x (H x v) u = 0) ∧
  ∀ x u, Vertical X S f x u → u ≠ 0 → 0 < g x u u

def relativeForm (X S : ComplexManifold.{u}) (f : X.carrier → S.carrier)
    (C : ComplexFamily X S) (J : Family X X) (g : Tensor2 X) : Tensor2 X :=
  fun x u v => g x (J x (verticalPart X S f C x u)) (verticalPart X S f C x v)

theorem relativeForm_vertical (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) (C : ComplexFamily X S) (J : Family X X)
    (g : Tensor2 X) (x : X.carrier) (u v : X.model)
    (hu : Vertical X S f x u) (hv : Vertical X S f x v) :
    relativeForm X S f C J g x u v = g x (J x u) v := by
  unfold Vertical at hu hv
  simp only [relativeForm, verticalPart, hu, hv, map_zero, sub_zero]

def FiberKahler (X S : ComplexManifold.{u}) (f : X.carrier → S.carrier)
    (H : ComplexFamily X S) (J : Family X X) (g : Tensor2 X) : Prop :=
  (∀ x u v, Vertical X S f x u → Vertical X S f x v →
    g x (J x u) (J x v) = g x u v) ∧
  ∀ x u v w, Vertical X S f x u → Vertical X S f x v → Vertical X S f x w →
    exterior2 X (relativeForm X S f H J g) x u v w = 0

/-- The equivalent real formulation of the complex vertical isomorphism
in §6.1. Both maps are extended by zero on the flat horizontal subspace.
The inverse, complex intertwining and isometry identities are vertical. -/
structure IsometricTwist (X S : ComplexManifold.{u})
    (f : X.carrier → S.carrier) (H : ComplexFamily X S)
    (J : Family X X) (g : Tensor2 X) (beta inverse : Family X X) : Prop where
  smooth : SmoothFamily X X (fun x => x) beta
  inverseSmooth : SmoothFamily X X (fun x => x) inverse
  linear : ∀ x, realLinear (beta x)
  inverseLinear : ∀ x, realLinear (inverse x)
  horizontal : ∀ x v, beta x (H x v) = 0
  inverseHorizontal : ∀ x v, inverse x (H x v) = 0
  vertical : ∀ x u, Vertical X S f x u → Vertical X S f x (beta x u)
  inverseVertical : ∀ x u, Vertical X S f x u → Vertical X S f x (inverse x u)
  intertwine : ∀ x u, Vertical X S f x u →
    beta x (Complex.I • u) = J x (beta x u)
  leftInv : ∀ x u, Vertical X S f x u → inverse x (beta x u) = u
  rightInv : ∀ x u, Vertical X S f x u → beta x (inverse x u) = u
  isometry : ∀ x u v, Vertical X S f x u → Vertical X S f x v →
    g x (beta x u) (beta x v) = g x u v

def SameVertical (X S : ComplexManifold.{u}) (f : X.carrier → S.carrier)
    (J : Family X X) : Prop :=
  ∀ x u, Vertical X S f x u → J x u = Complex.I • u

/-- Effectiveness compares the entire vertical complex subbundles.
For unequal subbundles the difference must be nonzero at every point.
For equal subbundles the twist must be the identity. -/
def Effective (X S : ComplexManifold.{u}) (f : X.carrier → S.carrier)
    (J beta : Family X X) : Prop :=
  (SameVertical X S f J ∧
    ∀ x u, Vertical X S f x u → beta x u = u) ∨
  ((¬ SameVertical X S f J) ∧
    ∀ x, ∃ u, Vertical X S f x u ∧ J x u ≠ Complex.I • u)

end ComplexFiberBundle.Geometry.HarmonicMetrics.Simpson

end
