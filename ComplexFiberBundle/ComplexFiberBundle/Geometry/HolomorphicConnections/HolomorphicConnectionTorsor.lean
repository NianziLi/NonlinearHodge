import Mathlib.Algebra.Torsor.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import ComplexFiberBundle.Cohomology.Sheaves.TangentSheaves
import ComplexFiberBundle.Cohomology.TensorProducts.BaseProjectionFormula

/-!
Li–Sheng, arXiv:2602.13838v3, §3, Lemma 3.1, source line 1102.

We use the local projection characterization of a holomorphic fibration.
Differentials of biholomorphic coordinates give the tangent frames. The
Jacobians of coordinate changes give regularity of the frames and duals.

A holomorphic connection is a global holomorphic lift of the identity
through the tangent projection after applying Hom(f*TS,-). Subtracting
two lifts gives a holomorphic vertical homomorphism. Adding such a
homomorphism preserves the splitting equation.

The model is the space of global sections of the sheafification of the
sectionwise tensor over the holomorphic functions on S. The sectionwise
identifications below expose the kernel of df, the pulled-back scalar
action, the module tensor, and the effect of the sheafification map on
contraction. In particular the projection formula acts on elementary
tensors by q ⊗ v ↦ (w ↦ q(w) • v).
-/

noncomputable section

namespace NzLean.HolomorphicConnections.Lemma31

open CategoryTheory Opposite TopologicalSpace Filter
open NonlinearHodge NonlinearHodge.PaperGeometry
open scoped Manifold Topology

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u

section GlobalSplittings

variable {X : TopCat.{u}} {E B : X → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
  {p : (x : X) → E x →ₗ[ℂ] B x}
  (L : TangentSheaves.HolomorphicSequence (X := X) p)

/-- Global holomorphic right inverses of the tangent projection. -/
abbrev HolomorphicConnection :=
  {s : L.ambient.sections (⊤ : Opens X) //
    L.projection.hom.app (op (⊤ : Opens X)) s = L.identity}

theorem connection_nonempty_iff :
    Nonempty (HolomorphicConnection L) ↔ L.HasGlobalSplitting := by
  constructor
  · rintro ⟨s⟩
    exact L.identity_lifts_iff.mp ⟨s.val, s.property⟩
  · intro h
    obtain ⟨s, hs⟩ := L.identity_lifts_iff.mpr h
    exact ⟨⟨s, hs⟩⟩

/-- Inclusion of holomorphic vertical homomorphisms. -/
def includeVertical : L.coefficient.sections (⊤ : Opens X) →+
    L.ambient.sections (⊤ : Opens X) where
  toFun a := L.inclusion.hom.app (op (⊤ : Opens X)) a
  map_zero' := rfl
  map_add' _ _ := rfl

theorem includeVertical_injective : Function.Injective (includeVertical L) := by
  intro a b h
  apply Subtype.ext
  funext x
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact congrArg (fun s : L.ambient.sections (⊤ : Opens X) => s.val x v) h

theorem project_lift (s : HolomorphicConnection L)
    (x : (⊤ : Opens X)) (v : B x.val) :
    p x.val (s.val.val x v) = v :=
  congrArg (fun c : L.base.sections (⊤ : Opens X) => c.val x v) s.property

/-- Addition in the ambient section group preserves holomorphicity.
The added homomorphism has zero projection. -/
def translate (a : L.coefficient.sections (⊤ : Opens X))
    (s : HolomorphicConnection L) : HolomorphicConnection L := by
  refine ⟨includeVertical L a + s.val, ?_⟩
  apply Subtype.ext
  funext x
  apply LinearMap.ext
  intro v
  change p x.val ((a.val x v).val + s.val.val x v) = v
  have hz : p x.val (a.val x v).val = 0 := (a.val x v).property
  rw [map_add, hz, zero_add, project_lift L s x v]

/-- The difference of two splittings takes values in the kernel.
Its inclusion is the difference of the original holomorphic sections. -/
def verticalDifference (t s : HolomorphicConnection L) :
    L.coefficient.sections (⊤ : Opens X) := by
  let b : L.ambient.sections (⊤ : Opens X) := t.val - s.val
  have hz (x : (⊤ : Opens X)) (v : B x.val) : p x.val (b.val x v) = 0 := by
    change p x.val (t.val.val x v - s.val.val x v) = 0
    rw [map_sub, project_lift L t x v, project_lift L s x v, sub_self]
  let a (x : (⊤ : Opens X)) : TangentSheaves.Coeff p x.val :=
    (b.val x).codRestrict _ (fun v => hz x v)
  refine ⟨a, ?_⟩
  change L.ambient.pred (U := ⊤)
    (fun x => TangentSheaves.inclusionAt p x.val (a x))
  exact b.property

theorem includeVertical_difference (t s : HolomorphicConnection L) :
    includeVertical L (verticalDifference L t s) = t.val - s.val := rfl

/-- Transport the natural translation and subtraction through an
identification of the coefficient group. The cancellation laws give
free transitivity. -/
abbrev splittingTorsor {M : Type u} [AddCommGroup M]
    (e : M ≃+ L.coefficient.sections (⊤ : Opens X))
    (h : Nonempty (HolomorphicConnection L)) :
    AddTorsor M (HolomorphicConnection L) where
  vadd a s := translate L (e a) s
  zero_vadd s := by
    apply Subtype.ext
    change includeVertical L (e 0) + s.val = s.val
    rw [map_zero, map_zero, zero_add]
  add_vadd a b s := by
    apply Subtype.ext
    change includeVertical L (e (a + b)) + s.val =
      includeVertical L (e a) + (includeVertical L (e b) + s.val)
    rw [map_add, map_add, add_assoc]
  vsub t s := e.symm (verticalDifference L t s)
  nonempty := h
  vsub_vadd' t s := by
    apply Subtype.ext
    change includeVertical L (e (e.symm (verticalDifference L t s))) + s.val = t.val
    rw [e.apply_symm_apply, includeVertical_difference L, sub_add_cancel]
  vadd_vsub' a s := by
    change e.symm (verticalDifference L (translate L (e a) s) s) = a
    apply e.injective
    rw [e.apply_symm_apply]
    apply includeVertical_injective L
    rw [includeVertical_difference L]
    change includeVertical L (e a) + s.val - s.val = includeVertical L (e a)
    exact add_sub_cancel_right _ _

end GlobalSplittings

section GlobalSections

variable {Y : TopCat.{u}}
  {F G : CategoryTheory.Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}}

/-- Evaluation of an additive sheaf isomorphism on the entire space. -/
def sectionsIso (e : F ≅ G) :
    F.obj.obj (op (⊤ : Opens Y)) ≅ G.obj.obj (op (⊤ : Opens Y)) where
  hom := e.hom.hom.app (op (⊤ : Opens Y))
  inv := e.inv.hom.app (op (⊤ : Opens Y))
  hom_inv_id := congrArg
    (fun m : F ⟶ F => m.hom.app (op (⊤ : Opens Y))) e.hom_inv_id
  inv_hom_id := congrArg
    (fun m : G ⟶ G => m.hom.app (op (⊤ : Opens Y))) e.inv_hom_id

end GlobalSections

section TensorComparison

open NonlinearHodge.PaperGeometry.TensorSheafification

private theorem evaluateMap {C : Type*} [Category C]
    {P Q : C ⥤ AddCommGrpCat.{u}} {g h : P ⟶ Q}
    (e : g = h) (j : C) (x : P.obj j) :
    g.app j x = h.app j x := by
  rw [e]

/-- Evaluate the factorization through sheafification on an actual
section of the presheaf tensor. This follows from the project's
factorization lemma using the local bijectivity supplied by the cover. -/
private theorem tensorIsoOnOpen
    {Y : TopCat.{u}} {ι : Type*} (U : CoverDolbeault.OpenCover Y ι)
    {A : (Opens Y)ᵒᵖ ⥤ CommRingCat.{u}}
    (hA : Presheaf.IsSheaf (Opens.grothendieckTopology Y) (A ⋙ forget₂ _ RingCat))
    (P Q : PresheafOfModules.{u} (A ⋙ forget₂ _ RingCat))
    (K : SheafOfModules.{u} (TensorSheafification.ringSheaf hA))
    (η : PresheafOfModulesOfCommRing.Monoidal.tensorObj P Q ⟶ K.val)
    (hb : ∀ i (W : Opens Y), W ≤ U.U i → Function.Bijective (η.app (op W)))
    (O : Opens Y)
    (z : (PresheafOfModulesOfCommRing.Monoidal.tensorObj P Q).obj (op O)) :
    (TensorSheafification.tensorIsoOfCover U hA P Q K η hb).hom.val.app (op O)
      ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
        (PresheafOfModulesOfCommRing.Monoidal.tensorObj P Q).presheaf).app (op O) z) =
    η.app (op O) z := by
  have h := TensorLocalCriterion.locallyBijective_of_cover U
    ((PresheafOfModules.toPresheaf _).map η) hb
  letI : PresheafOfModules.IsLocallyInjective (Opens.grothendieckTopology Y) η := h.1
  letI : PresheafOfModules.IsLocallySurjective (Opens.grothendieckTopology Y) η := h.2
  exact evaluateMap
    (TensorSheafification.isoOfLocallyBijective_fac (H := K) η) (op O) z

end TensorComparison

/-- A coordinate neighborhood with holomorphic coordinate map and inverse.
The order ⊤ in ContMDiffOn is the analytic order. -/
structure HolChart (M E : Type u) [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M]
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (J : ModelWithCorners ℂ F F) where
  e : OpenPartialHomeomorph M F
  forward : ContMDiffOn 𝓘(ℂ,E) J ⊤ e e.source
  backward : ContMDiffOn J 𝓘(ℂ,E) ⊤ e.symm e.target

namespace HolChart

section Differential

variable {M E F : Type u} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {J : ModelWithCorners ℂ F F} (c : HolChart M E J)

def domain : Opens M := ⟨c.e.source, c.e.open_source⟩

theorem forwardAt (x : c.domain) :
    ContMDiffAt 𝓘(ℂ,E) J ⊤ c.e x.val :=
  c.forward.contMDiffAt (c.e.open_source.mem_nhds x.property)

theorem backwardAt (x : c.domain) :
    ContMDiffAt J 𝓘(ℂ,E) ⊤ c.e.symm (c.e x.val) :=
  c.backward.contMDiffAt (c.e.open_target.mem_nhds (c.e.map_source x.property))

theorem forwardMD (x : c.domain) :
    MDifferentiableAt 𝓘(ℂ,E) J c.e x.val :=
  (c.forwardAt x).mdifferentiableAt (by simp)

theorem backwardMD (x : c.domain) :
    MDifferentiableAt J 𝓘(ℂ,E) c.e.symm (c.e x.val) :=
  (c.backwardAt x).mdifferentiableAt (by simp)

def forwardD (x : M) : E →L[ℂ] F := mfderiv 𝓘(ℂ,E) J c.e x

def backwardD (y : F) : F →L[ℂ] E := mfderiv J 𝓘(ℂ,E) c.e.symm y

/-- Differentiate the local left inverse identity. -/
theorem leftD (x : c.domain) (v : E) :
    c.backwardD (c.e x.val) (c.forwardD x.val v) = v := by
  have germ : c.e.symm ∘ c.e =ᶠ[𝓝 x.val] id := by
    filter_upwards [c.e.open_source.mem_nhds x.property] with y hy
    exact c.e.left_inv hy
  have h := germ.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ,E))
  rw [mfderiv_comp x.val (I' := J) (c.backwardMD x) (c.forwardMD x),
    mfderiv_id] at h
  exact congrArg (fun A : E →L[ℂ] E => A v) h

/-- Differentiate the local right inverse identity. -/
theorem rightD (x : c.domain) (w : F) :
    c.forwardD x.val (c.backwardD (c.e x.val) w) = w := by
  have germ : c.e ∘ c.e.symm =ᶠ[𝓝 (c.e x.val)] id := by
    filter_upwards [c.e.open_target.mem_nhds (c.e.map_source x.property)] with y hy
    exact c.e.right_inv hy
  have ha : MDifferentiableAt 𝓘(ℂ,E) J c.e (c.e.symm (c.e x.val)) := by
    rw [c.e.left_inv x.property]
    exact c.forwardMD x
  have h := germ.mfderiv_eq (I := J) (I' := J)
  rw [mfderiv_comp (c.e x.val) (I' := 𝓘(ℂ,E)) ha (c.backwardMD x),
    mfderiv_id] at h
  have h' : c.forwardD (c.e.symm (c.e x.val)) (c.backwardD (c.e x.val) w) = w :=
    congrArg (fun A : F →L[ℂ] F => A w) h
  rw [c.e.left_inv x.property] at h'
  exact h'

/-- The coordinate trivialization of the tangent space. -/
def D (x : c.domain) : E ≃L[ℂ] F where
  toLinearEquiv :=
    { toFun := c.forwardD x.val
      invFun := c.backwardD (c.e x.val)
      left_inv := c.leftD x
      right_inv := c.rightD x
      map_add' v w := map_add (c.forwardD x.val) v w
      map_smul' z v := map_smul (c.forwardD x.val) z v }
  continuous_toFun := (c.forwardD x.val).continuous
  continuous_invFun := (c.backwardD (c.e x.val)).continuous

theorem hasD (x : c.domain) :
    HasMFDerivAt 𝓘(ℂ,E) J c.e x.val (c.D x).toContinuousLinearMap :=
  (c.forwardMD x).hasMFDerivAt

theorem hasInvD (x : c.domain) :
    HasMFDerivAt J 𝓘(ℂ,E) c.e.symm (c.e x.val) (c.D x).symm.toContinuousLinearMap :=
  (c.backwardMD x).hasMFDerivAt

end Differential

section Changes

variable {S B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [TopologicalSpace S] [ChartedSpace B S]
  (a b : HolChart S B 𝓘(ℂ,B))

/-- Jacobian of the change from coordinates b to coordinates a. -/
def jacobian (s : S) : B →L[ℂ] B :=
  fderiv ℂ (a.e ∘ b.e.symm) (b.e s)

theorem jacobian_apply (s : S) (ha : s ∈ a.domain) (hb : s ∈ b.domain) (v : B) :
    a.jacobian b s v = a.D ⟨s,ha⟩ ((b.D ⟨s,hb⟩).symm v) := by
  have h : HasMFDerivAt 𝓘(ℂ,B) 𝓘(ℂ,B) a.e (b.e.symm (b.e s))
      (a.D ⟨s,ha⟩).toContinuousLinearMap := by
    rw [b.e.left_inv hb]
    exact a.hasD ⟨s,ha⟩
  have hc : HasFDerivAt (a.e ∘ b.e.symm)
      ((a.D ⟨s,ha⟩).toContinuousLinearMap.comp
        (b.D ⟨s,hb⟩).symm.toContinuousLinearMap) (b.e s) :=
    hasMFDerivAt_iff_hasFDerivAt.mp (h.comp (b.e s) (b.hasInvD ⟨s,hb⟩))
  exact congrArg (fun A : B →L[ℂ] B => A v) hc.fderiv

/-- The derivative of an analytic coordinate change is holomorphic. -/
theorem jacobian_holomorphic (s : S) (ha : s ∈ a.domain) (hb : s ∈ b.domain) :
    MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B →L[ℂ] B) (a.jacobian b) s := by
  have h : ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,B) ⊤ a.e (b.e.symm (b.e s)) := by
    rw [b.e.left_inv hb]
    exact a.forwardAt ⟨s,ha⟩
  have hc : ContDiffAt ℂ ⊤ (a.e ∘ b.e.symm) (b.e s) :=
    contMDiffAt_iff_contDiffAt.mp (h.comp (b.e s) (b.backwardAt ⟨s,hb⟩))
  have hd : ContDiffAt ℂ 1 (fderiv ℂ (a.e ∘ b.e.symm)) (b.e s) :=
    hc.fderiv_right le_top
  have hm : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B →L[ℂ] B)
      (fderiv ℂ (a.e ∘ b.e.symm)) (b.e s) :=
    mdifferentiableAt_iff_differentiableAt.mpr (hd.differentiableAt (by simp))
  exact hm.comp s (b.forwardMD ⟨s,hb⟩)

end Changes

end HolChart

open CoverDolbeault HolomorphicFrames
open AdaptedFrames AdaptedFrames.Atlas
open BaseTangentFrame BaseTangentFrame.HolomorphicOnBase

section BaseCoordinates

variable (B S : Type u) [NormedAddCommGroup B] [NormedSpace ℂ B]
  [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) ⊤ S]

/-- All biholomorphic base coordinates cover S since they include chartAt. -/
def coordinateCover : OpenCover S (HolChart S B 𝓘(ℂ,B)) where
  U a := a.domain
  covers s := by
    let a : HolChart S B 𝓘(ℂ,B) :=
      { e := chartAt B s
        forward := by apply contMDiffOn_chart
        backward := by apply contMDiffOn_chart_symm }
    exact ⟨a, mem_chart_source B s⟩

/-- Coordinate differentials give the holomorphic tangent atlas. -/
def tangentFrames : Frames (X := TopCat.of S) (coordinateCover B S)
    (fun s => TangentSpace 𝓘(ℂ,B) s) B where
  coord a s := (a.D s).toLinearEquiv

/-- The inclusion of ℂ into the global holomorphic functions. -/
def complexConstants : ℂ →+* ↥(holomorphicScalars B (⊤ : Opens S)) where
  toFun z := ⟨fun _ => z, by
    intro x
    refine ⟨fun _ : S => z, ?_, ⊤, x.property, le_rfl, fun _ => rfl⟩
    apply mdifferentiableAt_const⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

variable {B S} [FiniteDimensional ℂ B]

/-- The coordinate tangent basis obtained using the inverse Jacobian. -/
def coordinateBasis (a : HolChart S B 𝓘(ℂ,B)) (s : a.domain) :
    Module.Basis (Fin (Module.finrank ℂ B)) ℂ B :=
  (Module.finBasis ℂ B).map (a.D s).symm.toLinearEquiv

private def matrixColumn (v : B) : (B →L[ℂ] B) →ₗ[ℂ] B where
  toFun A := A v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def matrixRow (q : Module.Dual ℂ B) :
    (B →L[ℂ] B) →ₗ[ℂ] (B →L[ℂ] ℂ) where
  toFun A := LinearMap.toContinuousLinearMap (q.comp A.toLinearMap)
  map_add' A A' := by
    ext v : 1
    exact map_add q (A v) (A' v)
  map_smul' z A := by
    ext v : 1
    exact q.map_smul z (A v)

omit [IsManifold 𝓘(ℂ,B) ⊤ S] in
private theorem afterMatrix {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (L : (B →L[ℂ] B) →ₗ[ℂ] W) {g : S → (B →L[ℂ] B)} {s : S}
    (hg : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B →L[ℂ] B) g s) :
    MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,W) (fun y => L (g y)) s := by
  let K : (B →L[ℂ] B) →L[ℂ] W := LinearMap.toContinuousLinearMap L
  have hK : MDifferentiableAt 𝓘(ℂ,B →L[ℂ] B) 𝓘(ℂ,W) K (g s) :=
    mdifferentiableAt_iff_differentiableAt.mpr (K.differentiable (g s))
  exact hK.comp s hg

/-- In another chart the basis vectors are columns of a transition Jacobian. -/
theorem coordinateVectors_regular (a : HolChart S B 𝓘(ℂ,B))
    (r : Fin (Module.finrank ℂ B)) :
    Regular (E := B) (tangentFrames B S) (U := a.domain)
      (fun s => coordinateBasis a s r) := by
  intro x i hx
  let v := (Module.finBasis ℂ B) r
  refine ⟨fun s => i.jacobian a s v,
    afterMatrix (matrixColumn v) (i.jacobian_holomorphic a x.val hx x.property),
    a.domain ⊓ i.domain, ⟨x.property,hx⟩, inf_le_left, inf_le_right, ?_⟩
  intro y
  change i.jacobian a y.val v = i.D ⟨y.val,y.property.2⟩
    (coordinateBasis a ⟨y.val,y.property.1⟩ r)
  rw [coordinateBasis, Module.Basis.map_apply]
  exact i.jacobian_apply a y.val y.property.2 y.property.1 v

/-- Dual coordinates are rows of the Jacobian of the reverse change. -/
theorem coordinateCovectors_regular (a : HolChart S B 𝓘(ℂ,B))
    (r : Fin (Module.finrank ℂ B)) :
    Regular (E := B) (dualFrames (tangentFrames B S)) (U := a.domain)
      (fun s => (coordinateBasis a s).coord r) := by
  intro x i hx
  let q : Module.Dual ℂ B := (Module.finBasis ℂ B).coord r
  let L : (B →L[ℂ] B) →ₗ[ℂ] (B →L[ℂ] ℂ) := matrixRow (B := B) q
  refine ⟨fun s => L (a.jacobian i s),
    afterMatrix L (a.jacobian_holomorphic i x.val x.property hx),
    a.domain ⊓ i.domain, ⟨x.property,hx⟩, inf_le_left, inf_le_right, ?_⟩
  intro y
  ext v : 1
  exact congrArg (fun w : B => q w)
    (a.jacobian_apply i y.val y.property.1 y.property.2 v)

end BaseCoordinates

/-- A local projection chart. B is the base coordinate space and V is
the vertical coordinate space, of complex dimensions n and m respectively. -/
structure ProjectionPatch (E B V : Type u)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {X S : Type u} [TopologicalSpace X] [ChartedSpace E X]
    [TopologicalSpace S] [ChartedSpace B S] (f : X → S) where
  total : HolChart X E (𝓘(ℂ,B).prod 𝓘(ℂ,V))
  base : HolChart S B 𝓘(ℂ,B)
  inBase : ∀ x : total.domain, f x.val ∈ base.domain
  equation : ∀ x : total.domain, (total.e x.val).1 = base.e (f x.val)

section Fibrations

variable {X S : Type u} (E B V : Type u)
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace S] [ChartedSpace B S]

/-- Holomorphicity and the local projection condition at every point.
Neither compactness nor properness is required. -/
def IsHolomorphicFibration (f : X → S) : Prop :=
  (∀ x, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B) f x) ∧
  ∀ x : X, ∃ p : ProjectionPatch E B V f, x ∈ p.total.domain

variable {E B V} {f : X → S} (hf : IsHolomorphicFibration E B V f)

def adaptedCover : OpenCover X (ProjectionPatch E B V f) where
  U p := p.total.domain
  covers := hf.2

/-- The adapted atlas is constructed from the local projection charts.
The differential data come from differentiating the chart identities. -/
def atlasOf : AdaptedFrames.Atlas (E := E) (B := B) f (adaptedCover hf) V where
  chart p := p.total.e
  base p := p.base.e
  source _ := rfl
  inBase p x := p.inBase x
  adapted p x := p.equation x
  holomorphic := hf.1
  totalD p x := p.total.D x
  baseD p x := p.base.D ⟨f x.val,p.inBase x⟩
  total_derivative p x := p.total.hasD x
  base_derivative p x := p.base.hasD ⟨f x.val,p.inBase x⟩

variable [IsManifold 𝓘(ℂ,B) ⊤ S]

/-- Pull back regular sections using the base coordinates in the adapted
atlas. A witnessing holomorphic germ on S is composed with f. -/
private theorem pullRegular {Z : S → Type u}
    [∀ s, AddCommGroup (Z s)] [∀ s, Module ℂ (Z s)]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (A : Frames (X := TopCat.of S) (coordinateCover B S) Z W)
    (C : Frames (X := TopCat.of X) (adaptedCover hf) (fun x => Z (f x)) W)
    (hc : ∀ (p : ProjectionPatch E B V f) (x : p.total.domain) (v : Z (f x.val)),
      A.coord p.base ⟨f x.val,p.inBase x⟩ v = C.coord p x v)
    {O : Opens S} {q : (s : O) → Z s.val}
    (hq : Regular (E := B) A (U := O) q) :
    Regular (E := E) C (U := framePreimage (atlasOf hf) O)
      (fun x => q ⟨f x.val,x.property⟩) := by
  intro x p hx
  obtain ⟨g,hg,D,hD,hO,_,he⟩ :=
    hq ⟨f x.val,x.property⟩ p.base (p.inBase ⟨x.val,hx⟩)
  let U := framePreimage (atlasOf hf) D ⊓ p.total.domain
  have hU : U ≤ framePreimage (atlasOf hf) O := fun _ hy => hO hy.1
  refine ⟨g ∘ f, hg.comp x.val (hf.1 x.val), U, ⟨hD,hx⟩, hU, inf_le_right, ?_⟩
  intro y
  exact (he ⟨f y.val,y.property.1⟩).trans
    (hc p ⟨y.val,y.property.2⟩ (q ⟨f y.val,hO y.property.1⟩))

variable [FiniteDimensional ℂ B]

/-- The coordinate tangent basis and its dual pull back holomorphically. -/
def finiteFrame (a : HolChart S B 𝓘(ℂ,B)) :
    BaseTangentFrame (atlasOf hf) a.domain (Module.finrank ℂ B) where
  basis s := coordinateBasis a s
  columns r := pullRegular hf (tangentFrames B S) (atlasOf hf).baseFrame
    (fun _ _ _ => rfl) (coordinateVectors_regular a r)
  rows r := pullRegular hf (dualFrames (tangentFrames B S))
    (dualFrames (atlasOf hf).baseFrame) (fun _ _ _ => rfl)
    (coordinateCovectors_regular a r)

/-- Supply the compatible finite frames needed by the geometric projection
formula, using the coordinate atlas of the given base manifold. -/
def geometricFrameCover : TangentFrameCover (tangentFrames B S) (atlasOf hf)
    (HolChart S B 𝓘(ℂ,B)) where
  cover := coordinateCover B S
  rank _ := Module.finrank ℂ B
  frames := finiteFrame hf
  regular a := ⟨coordinateVectors_regular a, coordinateCovectors_regular a⟩

open scoped TensorProduct

/-- The module of sections of Ω¹_S on O. -/
abbrev cotangentOver (O : Opens S) : ModuleCat.{u} (↥(holomorphicScalars B O)) :=
  (cotangentModuleSheaf (tangentFrames B S)).val.obj (op O)

/-- Its elements are regular covector fields in the dual tangent frames. -/
def cotangentOn (O : Opens S) :
    cotangentOver (B := B) O ≃+
      (regularSections (E := B) (dualFrames (tangentFrames B S))).sections O :=
  AddEquiv.refl _

/-- The module of sections of the holomorphic direct image on O. -/
abbrev verticalOver (O : Opens S) : ModuleCat.{u} (↥(holomorphicScalars B O)) :=
  (directVerticalModuleSheaf (atlasOf hf)).val.obj (op O)

/-- Unfold the direct image all the way to vertical fields on f⁻¹(O).
The regularity test is in the total tangent frames of X, hence joint in
the base and fiber variables. Both directions of this identification
are the identity on the underlying fields. -/
def directVerticalOn (O : Opens S) :
    verticalOver hf O ≃
      {v : (x : {y : X // f y ∈ O}) →
          LinearMap.ker (TangentSequence.projection (E := E) (B := B) f x.val) //
        Regular (E := E) (atlasOf hf).totalFrame
          (U := framePreimage (atlasOf hf) O) (fun x => (v x).val)} :=
  Equiv.refl _

/-- The field is annihilated by the complex differential of f. -/
theorem directVertical_df (O : Opens S) (v : verticalOver hf O)
    (x : {y : X // f y ∈ O}) :
    mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x.val ((directVerticalOn hf O v).val x).val = 0 :=
  ((directVerticalOn hf O v).val x).property

/-- The module action on the direct image pulls a holomorphic scalar
back along f. -/
theorem directVertical_smul (O : Opens S) (a : ↥(holomorphicScalars B O))
    (v : verticalOver hf O) (x : {y : X // f y ∈ O}) :
    (directVerticalOn hf O (a • v)).val x =
      a.val ⟨f x.val,x.property⟩ • (directVerticalOn hf O v).val x := rfl

/-- The target K of the projection formula consists of vertical
homomorphisms on f⁻¹(O) with holomorphic ambient inclusion. -/
def directHomOn (O : Opens S) :
    (directHomModuleSheaf (atlasOf hf)).val.obj (op O) ≃+
      (atlasOf hf).holomorphicSequence.coefficient.sections
        (framePreimage (atlasOf hf) O) :=
  AddEquiv.refl _

/-- The presheaf tensor of the two geometric module sheaves. -/
abbrev tensorPresheaf :
    PresheafOfModules.{u} (scalarRingSheaf B (TopCat.of S)).obj :=
  PresheafOfModulesOfCommRing.Monoidal.tensorObj
    (cotangentModuleSheaf (tangentFrames B S)).val
    (directVerticalModuleSheaf (atlasOf hf)).val

abbrev tensorPresheafAt (O : Opens S) : ModuleCat.{u} (↥(holomorphicScalars B O)) :=
  (tensorPresheaf hf).obj (op O)

/-- On every open, the presheaf uses the ordinary module tensor over
𝒪_S(O). This identification preserves that module structure. -/
def sectionTensorOn (O : Opens S) :
    ((cotangentOver (B := B) O) ⊗[holomorphicScalars B O] (verticalOver hf O))
      ≃ₗ[↥(holomorphicScalars B O)] tensorPresheafAt hf O :=
  LinearEquiv.refl _ _

/-- The tensor product as a sheaf of modules on S. -/
abbrev baseTensorSheaf : SheafOfModules.{u} (scalarRingSheaf B (TopCat.of S)) :=
  TensorSheafification.tensorSheaf (scalarRingSheaf B (TopCat.of S)).property
    (cotangentModuleSheaf (tangentFrames B S)).val
    (directVerticalModuleSheaf (atlasOf hf)).val

/-- The imported tensor sheaf is precisely the sheafification of the
presheaf whose openwise module tensor was identified above. -/
theorem tensor_is_sheafification :
    baseTensorSheaf hf =
      (PresheafOfModules.sheafification
        (𝟙 (scalarRingSheaf B (TopCat.of S)).obj)).obj (tensorPresheaf hf) := rfl

/-- Send an openwise tensor to its section in the sheafification. -/
def tensorSection (O : Opens S)
    (t : (cotangentOver (B := B) O) ⊗[holomorphicScalars B O] (verticalOver hf O)) :
    (baseTensorSheaf hf).val.obj (op O) :=
  (CategoryTheory.toSheafify (Opens.grothendieckTopology S)
    (tensorPresheaf hf).presheaf).app (op O) (sectionTensorOn hf O t)

/-- On every subopen of a coordinate domain the contraction is bijective,
by the project's expansion in the regular tangent frame and its dual. -/
theorem chartContractionBijective (a : HolChart S B 𝓘(ℂ,B))
    (O : Opens S) (h : O ≤ a.domain) :
    Function.Bijective ((geometricFrameCover hf).contractionMorphism.app (op O)) :=
  (geometricFrameCover hf).contraction_bijective_of_frame O
    (((geometricFrameCover hf).regular a).restrict h)

/-- The sheaf projection formula extends the given presheaf contraction.
This equality holds on arbitrary opens, including those admitting no
single coordinate frame. -/
theorem projection_section (O : Opens S)
    (t : (cotangentOver (B := B) O) ⊗[holomorphicScalars B O] (verticalOver hf O)) :
    (geometricFrameCover hf).sheafProjectionFormula.hom.val.app (op O)
      (tensorSection hf O t) =
    (geometricFrameCover hf).contractionMorphism.app (op O)
      (sectionTensorOn hf O t) := by
  let D := geometricFrameCover hf
  exact tensorIsoOnOpen (Y := TopCat.of S) D.cover
    (scalarRingSheaf B (TopCat.of S)).property
    (cotangentModuleSheaf (tangentFrames B S)).val
    (directVerticalModuleSheaf (atlasOf hf)).val
    (directHomModuleSheaf (atlasOf hf)) D.contractionMorphism
    (fun i W h => chartContractionBijective hf i W h)
    O (sectionTensorOn hf O t)

/-- The natural contraction formula, evaluated at x over O and a tangent
vector w at f(x), after applying the sheafification map. -/
theorem projection_tmul (O : Opens S)
    (q : cotangentOver (B := B) O) (v : verticalOver hf O)
    (x : {y : X // f y ∈ O}) (w : TangentSpace 𝓘(ℂ,B) (f x.val)) :
    (directHomOn hf O
      ((geometricFrameCover hf).sheafProjectionFormula.hom.val.app (op O)
        (tensorSection hf O (q ⊗ₜ[holomorphicScalars B O] v)))).val x w =
      (cotangentOn (B := B) O q).val ⟨f x.val,x.property⟩ w •
        (directVerticalOn hf O v).val x := by
  rw [projection_section hf O]
  exact (geometricFrameCover hf).contraction_apply_tmul O q v x w

/-- Global sections of Ω¹_S ⊗_𝒪_S f_*^{hol} T_{X/S}.
Evaluation on the maximal open follows sheafification. -/
abbrev globalTensorSections : ModuleCat.{u} (↥(holomorphicScalars B (⊤ : Opens S))) :=
  (baseTensorSheaf hf).val.obj (op (⊤ : Opens S))

/-- The complex vector space H⁰ of the tensor sheaf, by restriction of
scalars along the inclusion of ℂ into the global holomorphic functions. -/
abbrev modelH0 : ModuleCat.{u} ℂ :=
  letI : Module ℂ (globalTensorSections hf) :=
    Module.compHom (globalTensorSections hf) (complexConstants B S)
  ModuleCat.of ℂ (globalTensorSections hf)

/-- Evaluate the geometric module-sheaf isomorphism at S and take its
underlying additive equivalence. The target is the holomorphic vertical
Hom section group on all of X. -/
def globalContraction : modelH0 hf ≃+
    (atlasOf hf).holomorphicSequence.coefficient.sections (⊤ : Opens X) :=
  (sectionsIso (Y := TopCat.of S)
    ((SheafOfModules.toSheaf (scalarRingSheaf B (TopCat.of S))).mapIso
      (geometricFrameCover hf).sheafProjectionFormula)).addCommGroupIsoToAddEquiv

/-- The global equivalence used for translations has the same pointwise
contraction rule as the local sheaf map. -/
theorem globalContraction_tmul
    (q : cotangentOver (B := B) (⊤ : Opens S))
    (v : verticalOver hf (⊤ : Opens S))
    (x : (⊤ : Opens X)) (w : TangentSpace 𝓘(ℂ,B) (f x.val)) :
    (globalContraction hf (tensorSection hf (⊤ : Opens S)
      (q ⊗ₜ[holomorphicScalars B (⊤ : Opens S)] v))).val x w =
      (cotangentOn (B := B) (⊤ : Opens S) q).val ⟨f x.val,x.property⟩ w •
        (directVerticalOn hf (⊤ : Opens S) v).val x :=
  projection_tmul hf (⊤ : Opens S) q v x w

end Fibrations

/-- Li–Sheng, Lemma 3.1. Whenever holomorphic connections are nonempty,
they form an affine space over H⁰(S, Ω¹_S ⊗ f_*^{hol} T_{X/S}).
The two equations specify the natural translation and difference inside
the ambient holomorphic Hom sheaf. -/
theorem holomorphicConnectionsFormAffineSpace
    {X S E B V : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ⊤ X]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) ⊤ S]
    {f : X → S} (hf : IsHolomorphicFibration E B V f)
    (h : Nonempty (HolomorphicConnection (atlasOf hf).holomorphicSequence)) :
    ∃ tors : AddTorsor (modelH0 hf)
        (HolomorphicConnection (atlasOf hf).holomorphicSequence),
      letI := tors
      (∀ (a : modelH0 hf) (s : HolomorphicConnection (atlasOf hf).holomorphicSequence),
        (a +ᵥ s).val = includeVertical (atlasOf hf).holomorphicSequence
          (globalContraction hf a) + s.val) ∧
      (∀ (t s : HolomorphicConnection (atlasOf hf).holomorphicSequence),
        includeVertical (atlasOf hf).holomorphicSequence
          (globalContraction hf (t -ᵥ s)) = t.val - s.val) := by
  let L := (atlasOf hf).holomorphicSequence
  let e := globalContraction hf
  refine ⟨splittingTorsor L e h, ?_⟩
  constructor
  · intro a s
    rfl
  · intro t s
    change includeVertical L (e (e.symm (verticalDifference L t s))) = t.val - s.val
    rw [e.apply_symm_apply, includeVertical_difference L]

end NzLean.HolomorphicConnections.Lemma31

end
