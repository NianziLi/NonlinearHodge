import NonlinearBKNMorphism.Geometry.ChernConnections.ChernManifoldGluing
import NonlinearBKNMorphism.Geometry.KahlerFibrations.SmoothUnitaryGroupAtlas

/-!
Li–Sheng, arXiv:2602.13838v3, Definitions 1.13 and 4.11.

This file presents the geometric domain of the construction. The imported
Kähler condition tests smoothness, real bilinearity, skew symmetry, type
(1,1), positivity and closedness in holomorphic coordinates. The imported
full-fiber frames are smooth in both directions on their product domains.
The real symmetry spaces are given finite-dimensional smooth local frames.
-/

noncomputable section

set_option maxHeartbeats 2700000

open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry (ComplexManifold)
open NonlinearHodge.PaperGeometry.ChernConnection (FullUnitaryFrame)
open NzLean.RelativelyKahlerFibrations.Atlas420

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.Fiberwise

universe u

abbrev realModel (P : ComplexManifold.{u}) : NormedSpace ℝ P.model :=
  NormedSpace.restrictScalars ℝ ℂ P.model

abbrev realTower (P : ComplexManifold.{u}) :
    letI : NormedSpace ℝ P.model := realModel P
    IsScalarTower ℝ ℂ P.model := by
  letI : NormedSpace ℝ P.model := realModel P
  exact ⟨fun r c z =>
    (congrArg (fun a : ℂ => a • z) (Algebra.smul_def r c)).trans
      (mul_smul (algebraMap ℝ ℂ r) c z)⟩

abbrev ModelForm (Y : ComplexManifold.{u}) :=
  {w : Directions Y → ℝ // Kahler Y w}

abbrev Frame (S X Y : ComplexManifold.{u}) (f : X.carrier → S.carrier) :=
  letI : NormedSpace ℝ S.model := realModel S
  letI : NormedSpace ℝ X.model := realModel X
  letI : NormedSpace ℝ Y.model := realModel Y
  FullUnitaryFrame (E := X.model) (B := S.model) (V := Y.model)
    (Y := Y.carrier) f

abbrev Coefficient (S X : ComplexManifold.{u}) :=
  letI : NormedSpace ℝ S.model := realModel S
  letI : NormedSpace ℝ X.model := realModel X
  X.carrier → S.model →L[ℝ] X.model

/-- Tangent components in one fixed holomorphic coordinate system. -/
def inChart (P : ComplexManifold.{u}) (Z : P.carrier → P.model)
    (p : P.carrier) (z : P.model) : P.model :=
  let e := chartAt P.model p
  let q := e.symm z
  mfderiv 𝓘(ℂ,P.model) 𝓘(ℂ,P.model) e q (Z q)

/-- Extend a tangent vector by keeping its holomorphic coordinates fixed. -/
def extendDirection (P : ComplexManifold.{u}) (p : P.carrier)
    (v : P.model) (q : P.carrier) : P.model :=
  let e := chartAt P.model p
  mfderiv 𝓘(ℂ,P.model) 𝓘(ℂ,P.model) e.symm (e q) v

/-- Li–Sheng, §4, immediately after L1560, define aut(Y,ωY) as the
holomorphic fields Z for which Z + Z̄ is Killing. In complex coordinates
the real field Z + Z̄ has velocity V. We test its Killing equation for
the Riemannian metric G(u,v) = ωY(u,Jv) of L1510. The paper's definition
allows fields whose flows are incomplete on a noncompact model. -/
def infinitesimalIsometry {Y : ComplexManifold.{u}} (m : ModelForm Y)
    (Z : Y.carrier → Y.model) : Prop :=
  letI : NormedSpace ℝ Y.model := realModel Y
  ∀ (p : Y.carrier) (z : Y.model), z ∈ (chartAt Y.model p).target →
    let V := inChart Y Z p
    let G := fun (y u v : Y.model) => coefficient Y m.val p y u (Complex.I • v)
    DifferentiableAt ℂ V z ∧
    ∀ u v : Y.model,
      fderiv ℝ (fun y => G y u v) z (V z) +
        G z (fderiv ℝ V z u) v + G z u (fderiv ℝ V z v) = 0

/-- A holomorphic product coordinate system in which the given lift is
parallel. Its domain can be a neighborhood of a point of the total space. -/
def ParallelChart (S X Y : ComplexManifold.{u})
    (f : X.carrier → S.carrier) (H : X.carrier → S.model →L[ℂ] X.model)
    (e : OpenPartialHomeomorph X.carrier (S.carrier × Y.carrier)) : Prop :=
  (∀ x ∈ e.source, (e x).1 = f x) ∧
  MDifferentiableOn 𝓘(ℂ,X.model)
    (ModelWithCorners.prod 𝓘(ℂ,S.model) 𝓘(ℂ,Y.model)) e e.source ∧
  MDifferentiableOn (ModelWithCorners.prod 𝓘(ℂ,S.model) 𝓘(ℂ,Y.model))
    𝓘(ℂ,X.model) e.symm e.target ∧
  ∀ x ∈ e.source, ∀ v : S.model,
    H x v = mfderiv (ModelWithCorners.prod 𝓘(ℂ,S.model) 𝓘(ℂ,Y.model))
      𝓘(ℂ,X.model) e.symm (e x) (v, 0)

/-- A holomorphic splitting with flatness expressed in local parallel
coordinates. This is the local data used by the Simpson construction. -/
structure FlatBundle (S X Y : ComplexManifold.{u}) where
  proj : X.carrier → S.carrier
  onto : Function.Surjective proj
  holomorphic : MDifferentiable 𝓘(ℂ,X.model) 𝓘(ℂ,S.model) proj
  horizontal : X.carrier → S.model →L[ℂ] X.model
  splitting : ∀ x v,
    mfderiv 𝓘(ℂ,X.model) 𝓘(ℂ,S.model) proj x (horizontal x v) = v
  localProducts : ∀ x : X.carrier,
    ∃ e : OpenPartialHomeomorph X.carrier (S.carrier × Y.carrier),
      x ∈ e.source ∧ ParallelChart S X Y proj horizontal e

variable {S X Y : ComplexManifold.{u}}

/-- Whole-fiber parallel product presentations, as used for complete flat
bundles, give the local parallel charts required above. -/
def FlatBundle.ofParallelFrames (f : X.carrier → S.carrier)
    (ho : Function.Surjective f)
    (hh : MDifferentiable 𝓘(ℂ,X.model) 𝓘(ℂ,S.model) f)
    (H : X.carrier → S.model →L[ℂ] X.model)
    (hs : ∀ x v, mfderiv 𝓘(ℂ,X.model) 𝓘(ℂ,S.model) f x (H x v) = v)
    (h : ∀ s : S.carrier, ∃ t : Frame S X Y f,
      s ∈ t.base ∧ ParallelChart S X Y f H t.map) : FlatBundle S X Y where
  proj := f
  onto := ho
  holomorphic := hh
  horizontal := H
  splitting := hs
  localProducts x := by
    obtain ⟨t, ht, hp⟩ := h (f x)
    exact ⟨t.map, (t.source_iff x).mpr ht, hp⟩

abbrev Fiber (F : FlatBundle S X Y) (s : S.carrier) :=
  {x : X.carrier // F.proj x = s}

abbrev dProj (F : FlatBundle S X Y) (x : X.carrier) : X.model →L[ℂ] S.model :=
  mfderiv 𝓘(ℂ,X.model) 𝓘(ℂ,S.model) F.proj x

abbrev Vertical (F : FlatBundle S X Y) (x : X.carrier) : Type u :=
  ↥(LinearMap.ker (dProj F x).toLinearMap)

abbrev FiberForm (F : FlatBundle S X Y) :=
  (x : X.carrier) → Vertical F x → Vertical F x → ℝ

abbrev Along (F : FlatBundle S X Y) :=
  (s : S.carrier) → S.model → Fiber F s → X.model

def fiberValue (F : FlatBundle S X Y) (b : Coefficient S X) : Along F :=
  fun _ v x => b x.val v

def flatLift (F : FlatBundle S X Y) : Along F :=
  fun _ v x => F.horizontal x.val v

/-- Horizontal lift with the unitary fiber coordinate held fixed. -/
def frameLift (F : FlatBundle S X Y) (t : Frame S X Y F.proj) : Along F :=
  letI : NormedSpace ℝ S.model := realModel S
  letI : NormedSpace ℝ X.model := realModel X
  letI : NormedSpace ℝ Y.model := realModel Y
  fun _ v x => mfderiv (ModelWithCorners.prod 𝓘(ℝ,S.model) 𝓘(ℝ,Y.model))
    𝓘(ℝ,X.model) t.map.symm (t.map x.val) (v, 0)

def fiberDerivative (F : FlatBundle S X Y) (t : Frame S X Y F.proj)
    (s : S.carrier) (y : Y.carrier) : Y.model →L[ℂ] X.model :=
  mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,X.model)
    (fun z : Y.carrier => t.map.symm (s,z)) y

/-- In a unitary product chart the inverse fiber parametrization is
holomorphic, its differential identifies the full vertical tangent space,
and the pulled-back form is the specified model form. Smoothness on the
product follows from the full-frame smoothness and the model coefficients. -/
def unitaryFrame (F : FlatBundle S X Y) (m : ModelForm Y)
    (g : FiberForm F) (t : Frame S X Y F.proj) : Prop :=
  ∀ s ∈ t.base,
    MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,X.model)
      (fun y : Y.carrier => t.map.symm (s,y)) ∧
    ∀ y : Y.carrier, ∃ d : Y.model ≃ Vertical F (t.map.symm (s,y)),
      (∀ v, (d v).val = fiberDerivative F t s y v) ∧
      ∀ v w, g (t.map.symm (s,y)) (d v) (d w) = m.val ⟨y, v, w⟩

abbrev FieldMap (F : FlatBundle S X Y) (s : S.carrier) :=
  letI : NormedSpace ℝ Y.model := realModel Y
  letI : NormedSpace ℝ X.model := realModel X
  (Y.carrier → Y.model) →ₗ[ℝ] (Fiber F s → X.model)

/-- Push a model vector field forward by the fiber differential. -/
def pushField (F : FlatBundle S X Y) (t : Frame S X Y F.proj)
    (s : S.carrier) : FieldMap F s :=
  letI : NormedSpace ℝ Y.model := realModel Y
  letI : NormedSpace ℝ X.model := realModel X
  letI : IsScalarTower ℝ ℂ Y.model := realTower Y
  letI : IsScalarTower ℝ ℂ X.model := realTower X
  let L (x : Fiber F s) : Y.model →L[ℝ] X.model :=
    (fiberDerivative F t s (t.map x.val).2).restrictScalars ℝ
  { toFun := fun Z x => L x (Z (t.map x.val).2)
    map_add' := by
      intro Z W
      funext x
      exact (L x).map_add (Z (t.map x.val).2) (W (t.map x.val).2)
    map_smul' := by
      intro r Z
      funext x
      exact (L x).map_smul r (Z (t.map x.val).2) }

theorem pushField_I (F : FlatBundle S X Y) (t : Frame S X Y F.proj)
    (s : S.carrier) (Z : Y.carrier → Y.model) :
    pushField F t s (Complex.I • Z) = Complex.I • pushField F t s Z := by
  funext x
  exact (fiberDerivative F t s (t.map x.val).2).map_smul
    Complex.I (Z (t.map x.val).2)

variable {D : FlatBundle S X Y} {m : ModelForm Y} {g : FiberForm D}

theorem pushField_vertical {t : Frame S X Y D.proj} (ht : unitaryFrame D m g t)
    {s : S.carrier} (hs : s ∈ t.base) (Z : Y.carrier → Y.model)
    (x : Fiber D s) : dProj D x.val (pushField D t s Z x) = 0 := by
  have hx : x.val ∈ t.map.source := (t.source_iff x.val).mpr (by
    rw [x.property]
    exact hs)
  let y := (t.map x.val).2
  have he : t.map.symm (s,y) = x.val := by
    have hp : (s,y) = t.map x.val := by
      apply Prod.ext
      · exact ((t.over x.val hx).trans x.property).symm
      · rfl
    rw [hp, t.map.left_inv hx]
  obtain ⟨d, hd, _⟩ := (ht s hs).2 y
  have hv : dProj D (t.map.symm (s,y)) (d (Z y)).val = 0 := (d (Z y)).property
  rw [hd (Z y), he] at hv
  exact hv

theorem pushField_injective {t : Frame S X Y D.proj} (ht : unitaryFrame D m g t)
    {s : S.carrier} (hs : s ∈ t.base) : Function.Injective (pushField D t s) := by
  intro U V h
  funext y
  have hy : (s,y) ∈ t.map.target := (t.target_iff (s,y)).mpr hs
  have hj : D.proj (t.map.symm (s,y)) = s := by
    rw [← t.over _ (t.map.map_target hy), t.map.right_inv hy]
  have hz := congrFun h (⟨t.map.symm (s,y), hj⟩ : Fiber D s)
  change fiberDerivative D t s (t.map (t.map.symm (s,y))).2
      (U (t.map (t.map.symm (s,y))).2) =
    fiberDerivative D t s (t.map (t.map.symm (s,y))).2
      (V (t.map (t.map.symm (s,y))).2) at hz
  rw [t.map.right_inv hy] at hz
  obtain ⟨d, hd, _⟩ := (ht s hs).2 y
  apply d.injective
  apply Subtype.ext
  rw [hd (U y), hd (V y)]
  exact hz

abbrev Parameters (n : ℕ) := Fin n → ℝ

abbrev ModelBasis (Y : ComplexManifold.{u}) (n : ℕ) :=
  letI : NormedSpace ℝ Y.model := realModel Y
  Parameters n →ₗ[ℝ] (Y.carrier → Y.model)

abbrev FiberBasis (F : FlatBundle S X Y) (s : S.carrier) (n : ℕ) :=
  letI : NormedSpace ℝ X.model := realModel X
  Parameters n →ₗ[ℝ] (Fiber F s → X.model)

abbrev RealFields (P : ComplexManifold.{u}) (A : Type u) :=
  letI : NormedSpace ℝ P.model := realModel P
  Submodule ℝ (A → P.model)

def basisAt (F : FlatBundle S X Y) {n : ℕ} (e : ModelBasis Y n)
    (t : Frame S X Y F.proj) (s : S.carrier) : FiberBasis F s n :=
  letI : NormedSpace ℝ Y.model := realModel Y
  letI : NormedSpace ℝ X.model := realModel X
  (pushField F t s).comp e

def transported (F : FlatBundle S X Y) {n : ℕ} (e : ModelBasis Y n)
    (t : Frame S X Y F.proj) (s : S.carrier) : RealFields X (Fiber F s) :=
  letI : NormedSpace ℝ X.model := realModel X
  LinearMap.range (basisAt F e t s)

/-- Smooth changes of the finite-dimensional real symmetry coordinates.
Both orders of every overlap are required by the atlas. Smoothness on
each fixed vector is the matrix-coefficient criterion in finite dimension. -/
def smoothChanges (F : FlatBundle S X Y) {n : ℕ} (e : ModelBasis Y n)
    (t r : Frame S X Y F.proj) : Prop :=
  letI : NormedSpace ℝ S.model := realModel S
  ∀ s ∈ t.base, s ∈ r.base →
    ∃ M : S.model → (Parameters n ≃ₗ[ℝ] Parameters n),
      (∀ c : Parameters n, ContDiffAt ℝ ∞ (fun z => M z c) (chartAt S.model s s)) ∧
      ∀ q ∈ t.base, q ∈ r.base → q ∈ (chartAt S.model s).source →
        ∀ c : Parameters n, basisAt F e t q c =
          basisAt F e r q (M (chartAt S.model s q) c)

/-- The real subspace represented by a choice of model coordinates. -/
def modelSubspace (P : ComplexManifold.{u}) {n : ℕ} (e : ModelBasis P n) :
    RealFields P P.carrier :=
  letI : NormedSpace ℝ P.model := realModel P
  LinearMap.range e

/-- Transport an arbitrary real subspace by the inverse fiber frame. -/
def pushSubspace (F : FlatBundle S X Y) (K : RealFields Y Y.carrier)
    (t : Frame S X Y F.proj) (s : S.carrier) : RealFields X (Fiber F s) :=
  letI : NormedSpace ℝ Y.model := realModel Y
  letI : NormedSpace ℝ X.model := realModel X
  Submodule.map (pushField F t s) K

/-- Li–Sheng, Definition 4.11 (L1585), the two overlap conditions for a
specified real subspace. Take t = Φ_b, r = Φ_a and g_ab = Φ_a ∘ Φ_b⁻¹.
On each fiber, dΦ_b⁻¹ = dΦ_a⁻¹ ∘ dg_ab identifies invariance under the
pushforward of g_ab with equality of the two transported spaces.
Differentiating Φ_b,s⁻¹(y) = Φ_a,s⁻¹(g_ab(s)y) at fixed y gives the
difference of the two frame lifts as the pushforward by Φ_a,s⁻¹ of
(dg_ab(v) ∘ g_ab(s)⁻¹) in (1,0) coordinates. This gives the second test.
Both tests are pointwise, with no choice of basis or smoothness condition
on the space of fields. -/
def KCompatible (F : FlatBundle S X Y) (T : Set (Frame S X Y F.proj))
    (K : RealFields Y Y.carrier) : Prop :=
  ∀ t ∈ T, ∀ r ∈ T, ∀ s ∈ t.base, s ∈ r.base →
    pushSubspace F K t s = pushSubspace F K r s ∧
    ∀ v : S.model, frameLift F t s v - frameLift F r s v ∈ pushSubspace F K r s

theorem pushSubspace_basis (F : FlatBundle S X Y) {n : ℕ} (e : ModelBasis Y n)
    (t : Frame S X Y F.proj) (s : S.carrier) :
    pushSubspace F (modelSubspace Y e) t s = transported F e t s := by
  letI : NormedSpace ℝ Y.model := realModel Y
  letI : NormedSpace ℝ X.model := realModel X
  apply SetLike.ext
  intro W
  constructor
  · rintro ⟨Z, ⟨c, rfl⟩, h⟩
    exact ⟨c, h⟩
  · rintro ⟨c, h⟩
    exact ⟨e c, ⟨c, rfl⟩, h⟩

/-- The intrinsic compatibility tests in the coordinates used for gluing. -/
theorem kCompatible_iff (F : FlatBundle S X Y) (T : Set (Frame S X Y F.proj))
    {n : ℕ} (e : ModelBasis Y n) :
    KCompatible F T (modelSubspace Y e) ↔
      ∀ t ∈ T, ∀ r ∈ T, ∀ s ∈ t.base, s ∈ r.base →
        transported F e t s = transported F e r s ∧
        ∀ v : S.model, frameLift F t s v - frameLift F r s v ∈ transported F e r s := by
  simp only [KCompatible, pushSubspace_basis]

/-- A modeled fiber metric and the fixed compatible atlas of the Simpson
construction. The rank and basis give coordinates on the model real
space whose transported copies are the fibers of the smooth vector
bundle in Definition of adaptedness (L1870). The same space is fixed for
both Chern construction and conjugation (L1891). Only this subspace is
coordinatized. No aut-finiteness hypothesis on the metric is imposed. -/
structure UnitaryAtlas (F : FlatBundle S X Y) (m : ModelForm Y)
    (g : FiberForm F) where
  frames : Set (Frame S X Y F.proj)
  cover : ∀ s : S.carrier, ∃ t ∈ frames, s ∈ t.base
  unitary : ∀ t ∈ frames, unitaryFrame F m g t
  rank : ℕ
  basis : ModelBasis Y rank
  independent : Function.Injective basis
  isometries : ∀ c : Parameters rank, infinitesimalIsometry m (basis c)
  direct : ∀ c d : Parameters rank, Complex.I • basis c = basis d → basis c = 0
  compatible : KCompatible F frames (modelSubspace Y basis)

/-- The transported coordinates give a basis of the real space on the
whole fiber. In particular the smooth transition matrices identify
coordinates uniquely. -/
theorem basisAt_unique (a : UnitaryAtlas D m g)
    {t : Frame S X Y D.proj} (ht : t ∈ a.frames)
    {s : S.carrier} (hs : s ∈ t.base) (W : Fiber D s → X.model) :
    W ∈ transported D a.basis t s ↔
      ∃! c : Parameters a.rank, basisAt D a.basis t s c = W := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, hc, ?_⟩
    intro d hd
    apply a.independent
    apply pushField_injective (a.unitary t ht) hs
    exact hd.trans hc.symm
  · rintro ⟨c, hc, _⟩
    exact ⟨c, hc⟩

theorem stable (a : UnitaryAtlas D m g)
    {t r : Frame S X Y D.proj} (ht : t ∈ a.frames) (hr : r ∈ a.frames)
    {s : S.carrier} (hs : s ∈ t.base) (hs' : s ∈ r.base) :
    transported D a.basis t s = transported D a.basis r s := by
  exact ((kCompatible_iff D a.frames a.basis).mp a.compatible t ht r hr s hs hs').1

theorem UnitaryAtlas.velocities (a : UnitaryAtlas D m g)
    (t : Frame S X Y D.proj) (ht : t ∈ a.frames)
    (r : Frame S X Y D.proj) (hr : r ∈ a.frames)
    (s : S.carrier) (hs : s ∈ t.base) (hs' : s ∈ r.base) (v : S.model) :
    frameLift D t s v - frameLift D r s v ∈ transported D a.basis r s :=
  ((kCompatible_iff D a.frames a.basis).mp a.compatible t ht r hr s hs hs').2 v

theorem totallyReal (a : UnitaryAtlas D m g)
    {t : Frame S X Y D.proj} (ht : t ∈ a.frames)
    {s : S.carrier} (hs : s ∈ t.base) (W : Fiber D s → X.model)
    (h : W ∈ transported D a.basis t s)
    (hI : Complex.I • W ∈ transported D a.basis t s) : W = 0 := by
  letI : NormedSpace ℝ Y.model := realModel Y
  letI : NormedSpace ℝ X.model := realModel X
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := hI
  have he : Complex.I • a.basis c = a.basis d := by
    apply pushField_injective (a.unitary t ht) hs
    rw [pushField_I]
    exact (congrArg (fun V : Fiber D s → X.model => Complex.I • V) hc).trans hd.symm
  rw [← hc]
  change pushField D t s (a.basis c) = 0
  rw [a.direct c d he, map_zero]

/-- Coordinates of a vertical tensor value in a full product frame. -/
def frameCoordinates (F : FlatBundle S X Y) (t : Frame S X Y F.proj)
    (x : X.carrier) (z : Vertical F x) : S.model × Y.model :=
  letI : NormedSpace ℝ S.model := realModel S
  letI : NormedSpace ℝ X.model := realModel X
  letI : NormedSpace ℝ Y.model := realModel Y
  mfderiv 𝓘(ℝ,X.model) (ModelWithCorners.prod 𝓘(ℝ,S.model) 𝓘(ℝ,Y.model))
    t.map x z.val

theorem frameCoordinates_eq_zero (F : FlatBundle S X Y) (t : Frame S X Y F.proj)
    (x : X.carrier) (hx : F.proj x ∈ t.base) (z : Vertical F x) :
    frameCoordinates F t x z = 0 ↔ z = 0 := by
  letI : NormedSpace ℝ S.model := realModel S
  letI : NormedSpace ℝ X.model := realModel X
  letI : NormedSpace ℝ Y.model := realModel Y
  let L := mfderiv 𝓘(ℝ,X.model)
    (ModelWithCorners.prod 𝓘(ℝ,S.model) 𝓘(ℝ,Y.model)) t.map x
  let M := mfderiv (ModelWithCorners.prod 𝓘(ℝ,S.model) 𝓘(ℝ,Y.model))
    𝓘(ℝ,X.model) t.map.symm (t.map x)
  change L z.val = 0 ↔ z = 0
  constructor
  · intro hz
    have hi : M (L z.val) = z.val :=
      t.deriv_inverse_left ((t.source_iff x).mpr hx) z.val
    rw [hz, map_zero] at hi
    apply Subtype.ext
    exact hi.symm
  · intro hz
    rw [hz]
    exact map_zero L

end ComplexFiberBundle.Geometry.HarmonicMetrics.Fiberwise

end
