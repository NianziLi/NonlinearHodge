import NonlinearBKNMorphism.Analysis.Schwarz.Applications
import NonlinearBKNMorphism.Geometry.Correspondence.SuspensionMorphism
import NonlinearBKNMorphism.Geometry.Sections.FirstOrder

/-!
# Sections of a flat bundle and common fixed points

For Corollary 3.22 no reductive presentation is needed. We work with
a cover and the diagonal identifications on a general associated bundle.
We first identify actual right inverses with equivariant functions.
Holomorphicity is then checked using the moving product coordinates.
The differential of a horizontal sheet identifies the resulting
constant lifts with flatness for the real connection in Section 2.
-/

noncomputable section
open NonlinearHodge.PaperGeometry
open scoped Manifold Topology ContDiff
open Filter
namespace NonlinearBKNMorphism.Schwarz

open Sections Graphs.Suspension ChernLu
universe u v w

/-- A regular covering and a realization of its diagonal suspension.
The map `display` sends a pair to its equivalence class in the given
total space, with `read` recovering the fiber coordinate in one sheet. -/
structure Suspension (Γ : Type*) [Group Γ] (P Y : ComplexManifold.{u})
    [MulAction Γ P.carrier] [MulAction Γ Y.carrier] {X : Type v} {S : Type w} (f : X → S) where
  π : P.carrier → S
  onto : Function.Surjective π
  invariant : ∀ (γ : Γ) p, π (γ • p) = π p
  transitive : ∀ p q, π p = π q → ∃ γ : Γ, γ • p = q
  display : P.carrier → Y.carrier → X
  projects : ∀ p y, f (display p y) = π p
  cover : ∀ x, ∃ p y, display p y = x
  orbit : ∀ (γ : Γ) p y, display (γ • p) (γ • y) = display p y
  read : P.carrier → X → Y.carrier
  inverse : ∀ p, ∀ᶠ q in 𝓝 p, ∀ y, read p (display q y) = y

namespace Suspension
variable {Γ : Type*} [Group Γ] {P Y : ComplexManifold.{u}}
    [MulAction Γ P.carrier] [MulAction Γ Y.carrier] {X : Type v} {S : Type w} {f : X → S}
    (A : Suspension Γ P Y f)

theorem read_display (p : P.carrier) (y : Y.carrier) : A.read p (A.display p y) = y :=
  (A.inverse p).self_of_nhds y

theorem display_injective (p : P.carrier) : Function.Injective (A.display p) :=
  Function.LeftInverse.injective (A.read_display p)

theorem display_read (p : P.carrier) (x : X) (hx : f x = A.π p) :
    A.display p (A.read p x) = x := by
  obtain ⟨q,y,rfl⟩ := A.cover x
  obtain ⟨γ,rfl⟩ := A.transitive q p ((A.projects q y).symm.trans hx)
  rw [← A.orbit γ q y, A.read_display]

abbrev Equivariant (Γ : Type*) [Group Γ] (P Y : ComplexManifold.{u})
    [MulAction Γ P.carrier] [MulAction Γ Y.carrier] :=
  {g : P.carrier → Y.carrier // ∀ (γ : Γ) p, g (γ • p) = γ • g p}


def lift (u : {u : S → X // Function.RightInverse u f}) : Equivariant Γ P Y :=
  ⟨fun p => A.read p (u.val (A.π p)), by
    intro γ p
    apply A.display_injective (γ • p)
    simp only [A.invariant, A.orbit]
    exact (A.display_read _ _ ((u.property _).trans (A.invariant γ p).symm)).trans
      (A.display_read _ _ (u.property _)).symm⟩

theorem lift_apply (u : {u : S → X // Function.RightInverse u f}) (p : P.carrier) :
    A.display p ((A.lift u).val p) = u.val (A.π p) :=
  A.display_read _ _ (u.property _)

def descend (g : Equivariant Γ P Y) : {u : S → X // Function.RightInverse u f} :=
  ⟨fun s => A.display (A.onto s).choose (g.val (A.onto s).choose), fun s =>
    (A.projects _ _).trans (A.onto s).choose_spec⟩

theorem descend_apply (g : Equivariant Γ P Y) (p : P.carrier) :
    (A.descend g).val (A.π p) = A.display p (g.val p) := by
  obtain ⟨γ,hγ⟩ := A.transitive _ p (A.onto (A.π p)).choose_spec
  exact (A.orbit γ _ _).symm.trans (by rw [← g.property γ, hγ])

def sectionEquiv : {u : S → X // Function.RightInverse u f} ≃ Equivariant Γ P Y where
  toFun := A.lift
  invFun := A.descend
  left_inv u := by
    apply Subtype.ext
    funext s
    obtain ⟨p,rfl⟩ := A.onto s
    exact (A.descend_apply (A.lift u) p).trans (A.lift_apply u p)
  right_inv g := by
    apply Subtype.ext
    funext p
    exact A.display_injective p ((A.lift_apply _ _).trans (A.descend_apply g p))


variable {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace X] [ChartedSpace (B × V) X]

/-- Holomorphic local product coordinates. Only the germ of the inverse
on the base and of the fiber coordinate at each point is used. -/
structure Charts (A : Suspension Γ P Y f) (B V : Type u)
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [ChartedSpace B S] [ChartedSpace (B × V) X] where
  projection : MDifferentiable 𝓘(ℂ,P.model) 𝓘(ℂ,B) A.π
  branch : P.carrier → S → P.carrier
  right : ∀ p, A.π ∘ branch p =ᶠ[𝓝 (A.π p)] id
  center : ∀ p, branch p (A.π p) = p
  local_inverse : ∀ p, MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,P.model) (branch p) (A.π p)
  product : MDifferentiable (𝓘(ℂ,P.model).prod 𝓘(ℂ,Y.model)) 𝓘(ℂ,B × V)
    (Function.uncurry A.display)
  coordinate : ∀ p y, MDifferentiableAt 𝓘(ℂ,B × V) 𝓘(ℂ,Y.model) (A.read p) (A.display p y)

section Holomorphic
variable (C : Charts A B V)

include C in
theorem lift_holomorphic (u : {u : S → X // Function.RightInverse u f})
    (hu : MDifferentiable 𝓘(ℂ,B) 𝓘(ℂ,B × V) u.val) :
    MDifferentiable 𝓘(ℂ,P.model) 𝓘(ℂ,Y.model) (A.lift u).val := by
  intro p
  have he : (A.lift u).val =ᶠ[𝓝 p] A.read p ∘ u.val ∘ A.π := by
    filter_upwards [A.inverse p] with q hq
    exact ((congrArg (A.read p) (A.lift_apply u q).symm).trans (hq _)).symm
  have hr : MDifferentiableAt 𝓘(ℂ,B × V) 𝓘(ℂ,Y.model) (A.read p) (u.val (A.π p)) := by
    rw [← A.lift_apply]
    exact C.coordinate p _
  exact (hr.comp p ((hu _).comp p (C.projection p))).congr_of_eventuallyEq he

include C in
theorem descend_holomorphic (g : Equivariant Γ P Y)
    (hg : MDifferentiable 𝓘(ℂ,P.model) 𝓘(ℂ,Y.model) g.val) :
    MDifferentiable 𝓘(ℂ,B) 𝓘(ℂ,B × V) (A.descend g).val := by
  intro s
  obtain ⟨p,rfl⟩ := A.onto s
  have he : (A.descend g).val =ᶠ[𝓝 (A.π p)]
      (fun q => A.display q (g.val q)) ∘ C.branch p := by
    filter_upwards [C.right p] with t ht
    exact (congrArg (A.descend g).val ht.symm).trans (A.descend_apply g _)
  have hm : MDifferentiable 𝓘(ℂ,P.model) 𝓘(ℂ,B × V) (fun q => A.display q (g.val q)) :=
    C.product.comp (mdifferentiable_id.prodMk hg)
  exact ((hm _).comp _ (C.local_inverse p)).congr_of_eventuallyEq he

end Holomorphic

/-- The real model used by the Chern-Lu estimates is obtained by
restriction of the complex scalars on the base. -/
theorem realCharts (B : Type u) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] (S : Type w) [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S] : IsManifold 𝓘(ℝ,B) 2 S := by
  let _ := FiniteDimensional.completeSpace ℂ B
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have h := (StructureGroupoid.compatible (contDiffGroupoid 1 𝓘(ℂ,B)) he he').1
  let g := e.symm.trans e'
  change ContDiffOn ℂ 1 g (g.source ∩ Set.range (id : B → B)) at h
  change ContDiffOn ℝ 2 g (g.source ∩ Set.range (id : B → B))
  rw [Set.range_id, Set.inter_univ] at h ⊢
  have ho := (e.symm.trans e').open_source
  have ha := MultiComplexRegularity.differentiableOn_analyticOnNhd ho
    (h.differentiableOn one_ne_zero)
  exact ContDiffOn.restrict_scalars ℝ (ha.contDiffOn ho.uniqueDiffOn)


variable [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X]

abbrev HolomorphicSections (B V : Type u)
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [ChartedSpace B S] [ChartedSpace (B × V) X] (f : X → S) :=
  {u : SmoothSection B V f // MDifferentiable 𝓘(ℂ,B) 𝓘(ℂ,B × V) u.map}

def holomorphicEquiv (C : Charts A B V) :
    HolomorphicSections B V f ≃ EquivariantSection Γ P Y where
  toFun u :=
    ⟨⟨(A.lift ⟨u.val.map,u.val.right⟩).val, A.lift_holomorphic C _ u.property⟩,
      (A.lift ⟨u.val.map,u.val.right⟩).property⟩
  invFun g :=
    let h := A.descend_holomorphic C ⟨g.val,g.property⟩ g.val.holomorphic
    let v := A.descend ⟨g.val,g.property⟩
    ⟨⟨v.val,real_smooth h,v.property⟩,h⟩
  left_inv u := by
    apply Subtype.ext
    obtain ⟨⟨u,h,r⟩,hu⟩ := u
    have he : (A.descend (A.lift ⟨u,r⟩)).val = u :=
      congrArg Subtype.val (A.sectionEquiv.left_inv ⟨u,r⟩)
    exact SmoothSection.mk.injEq .. |>.mpr he
  right_inv g := by
    apply Subtype.ext
    apply ComplexManifold.HolomorphicMap.ext
    intro p
    exact congrFun (congrArg Subtype.val (A.sectionEquiv.right_inv ⟨g.val,g.property⟩)) p


omit [NormedSpace ℝ B] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X] in
theorem projection_surjective (C : Charts A B V) (p : P.carrier) :
    Function.Surjective (show P.model →L[ℂ] B from mfderiv 𝓘(ℂ,P.model) 𝓘(ℂ,B) A.π p) := by
  have h := (C.right p).mfderiv_eq (I := 𝓘(ℂ,B)) (I' := 𝓘(ℂ,B))
  rw [mfderiv_comp _ (C.projection _) (C.local_inverse p), mfderiv_id] at h
  let a : P.carrier → P.model →L[ℂ] B := fun q => mfderiv 𝓘(ℂ,P.model) 𝓘(ℂ,B) A.π q
  intro v
  refine ⟨mfderiv 𝓘(ℂ,B) 𝓘(ℂ,P.model) (C.branch p) (A.π p) v,?_⟩
  have t : a (C.branch p (A.π p)) (mfderiv 𝓘(ℂ,B) 𝓘(ℂ,P.model) (C.branch p) (A.π p) v) = v :=
    DFunLike.congr_fun h v
  rw [C.center] at t
  exact t

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X] in
theorem du_eq (u : HolomorphicSections B V f) (s : S) (b : B) :
    du u.val s b = mfderiv 𝓘(ℂ,B) 𝓘(ℂ,B × V) u.val.map s b := by
  have hr := u.val.smooth.mdifferentiable (by decide) s
  have hc := u.property s
  let g := chartAt (B × V) (u.val.map s) ∘ u.val.map ∘ (chartAt B s).symm
  let p := chartAt B s s
  have hw : DifferentiableWithinAt ℂ g (Set.range (id : B → B)) p :=
    hc.differentiableWithinAt_writtenInExtChartAt
  rw [Set.range_id, differentiableWithinAt_univ] at hw
  change mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B × V) u.val.map s b = _
  unfold mfderiv
  rw [ite_eq_left hr, ite_eq_left hc]
  change fderivWithin ℝ g (Set.range (id : B → B)) p b =
    fderivWithin ℂ g (Set.range (id : B → B)) p b
  rw [Set.range_id, fderivWithin_univ, fderivWithin_univ, (hw.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

variable [IsManifold 𝓘(ℝ,B × V) ∞ X] (H : RealConnection B V f)

/-- The tangent to a sheet with constant fiber coordinate is the
horizontal lift in the original real connection. -/
def Parallel : Prop := ∀ p y (v : P.model),
    mfderiv 𝓘(ℂ,P.model) 𝓘(ℂ,B × V) (fun q => A.display q y) p v =
      H.lift (A.display p y) (mfderiv 𝓘(ℂ,P.model) 𝓘(ℂ,B) A.π p v)

omit [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X] in
theorem read_horizontal (C : Charts A B V) (hH : A.Parallel H) (p : P.carrier)
    (x : X) (hx : f x = A.π p) (v : P.model) :
    mfderiv 𝓘(ℂ,B × V) 𝓘(ℂ,Y.model) (A.read p) x
      (H.lift x (mfderiv 𝓘(ℂ,P.model) 𝓘(ℂ,B) A.π p v)) = 0 := by
  obtain ⟨y,rfl⟩ : ∃ y, A.display p y = x := ⟨_,A.display_read p x hx⟩
  have he : A.read p ∘ (fun q => A.display q y) =ᶠ[𝓝 p] (fun _ => y) :=
    (A.inverse p).mono fun _ hq => hq y
  have hd : MDifferentiableAt 𝓘(ℂ,P.model) 𝓘(ℂ,B × V) (fun q => A.display q y) p :=
    (C.product (p,y)).comp (f := fun q => (q,y)) p
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have e := he.mfderiv_eq (I := 𝓘(ℂ,P.model)) (I' := 𝓘(ℂ,Y.model))
  rw [mfderiv_comp p (C.coordinate p y) hd, mfderiv_const] at e
  rw [← hH]
  exact DFunLike.congr_fun e v


local instance realFiber (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance towerFiber (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model

/-- The actual vertical differential, expressed in the moving fiber
coordinate. The argument is a vector on the base, not on the cover. -/
def column (u : SmoothSection B V f) (p : P.carrier) : B →ₗ[ℝ] Y.model := by
  let L : (B × V) →L[ℂ] Y.model :=
    mfderiv 𝓘(ℂ,B × V) 𝓘(ℂ,Y.model) (A.read p) (u.map (A.π p))
  exact (L.restrictScalars ℝ).toLinearMap.comp
    ((NzLean.ComplexGeometry.Definition21.verticalSpace B V f
      (u.map (A.π p))).subtype.comp (realDerivative u H (A.π p)))

theorem lift_derivative (C : Charts A B V) (hH : A.Parallel H)
    (u : HolomorphicSections B V f) (p : P.carrier) (v : P.model) :
    mfderiv 𝓘(ℂ,P.model) 𝓘(ℂ,Y.model) (A.holomorphicEquiv C u).val p v =
      A.column H u.val p (mfderiv 𝓘(ℂ,P.model) 𝓘(ℂ,B) A.π p v) := by
  let w : {u : S → X // Function.RightInverse u f} := ⟨u.val.map,u.val.right⟩
  have he : (A.lift w).val =ᶠ[𝓝 p] A.read p ∘ u.val.map ∘ A.π := by
    filter_upwards [A.inverse p] with q hq
    exact ((congrArg (A.read p) (A.lift_apply w q).symm).trans (hq _)).symm
  have hr : MDifferentiableAt 𝓘(ℂ,B × V) 𝓘(ℂ,Y.model) (A.read p) (u.val.map (A.π p)) := by
    change MDifferentiableAt _ _ _ (w.val (A.π p))
    rw [← A.lift_apply]
    exact C.coordinate p _
  have e := he.mfderiv_eq (I := 𝓘(ℂ,P.model)) (I' := 𝓘(ℂ,Y.model))
  rw [mfderiv_comp p hr ((u.property _).comp p (C.projection p)),
    mfderiv_comp p (u.property _) (C.projection p)] at e
  let b : B := mfderiv 𝓘(ℂ,P.model) 𝓘(ℂ,B) A.π p v
  refine (DFunLike.congr_fun e v).trans ?_
  let L : (B × V) →L[ℂ] Y.model :=
    mfderiv 𝓘(ℂ,B × V) 𝓘(ℂ,Y.model) (A.read p) (u.val.map (A.π p))
  change L (mfderiv 𝓘(ℂ,B) 𝓘(ℂ,B × V) u.val.map (A.π p) b) =
    L (realDerivative u.val H (A.π p) b).val
  have h₀ : L (H.lift (u.val.map (A.π p)) b) = 0 :=
    A.read_horizontal H C hH p _ (u.val.right _) v
  rw [realDerivative_apply, du_eq]
  erw [map_sub L, h₀, sub_zero]

theorem flat_of_constant (C : Charts A B V) (hH : A.Parallel H)
    (u : HolomorphicSections B V f) (y : Y.carrier)
    (he : ∀ p, (A.holomorphicEquiv C u).val p = y) : IsFlat u.val H := by
  rw [isFlat_iff]
  intro s b
  obtain ⟨p,rfl⟩ := A.onto s
  obtain ⟨v,rfl⟩ := A.projection_surjective C p b
  have e : u.val.map ∘ A.π = fun q => A.display q y := by
    funext q
    rw [← he q]
    exact (A.lift_apply ⟨u.val.map,u.val.right⟩ q).symm
  have h := mfderiv_comp p (u.property (A.π p)) (C.projection p)
  rw [e] at h
  rw [du_eq]
  exact ((DFunLike.congr_fun h.symm v).trans (hH p y v)).trans
    (congrArg (fun x => H.lift x (mfderiv 𝓘(ℂ,P.model) 𝓘(ℂ,B) A.π p v)) (congrFun e p).symm)


theorem column_linear (C : Charts A B V) (hH : A.Parallel H)
    (u : HolomorphicSections B V f) (p : P.carrier) (a : ℂ) (b : B) :
    A.column H u.val p (a • b) = a • A.column H u.val p b := by
  obtain ⟨v,rfl⟩ := A.projection_surjective C p b
  let L : P.model →L[ℂ] B := mfderiv 𝓘(ℂ,P.model) 𝓘(ℂ,B) A.π p
  let R : P.model →L[ℂ] Y.model :=
    mfderiv 𝓘(ℂ,P.model) 𝓘(ℂ,Y.model) (A.holomorphicEquiv C u).val p
  have h (w : P.model) : R w = A.column H u.val p (L w) := A.lift_derivative H C hH u p w
  change A.column H u.val p (a • L v) = a • A.column H u.val p (L v)
  rw [← map_smul L, ← h, ← h, map_smul]

def complexColumn (C : Charts A B V) (hH : A.Parallel H)
    (u : HolomorphicSections B V f) (p : P.carrier) : B →ₗ[ℂ] Y.model where
  toFun := A.column H u.val p
  map_add' := map_add _
  map_smul' := A.column_linear H C hH u p

theorem flat_iff_constant [PreconnectedSpace P.carrier] (C : Charts A B V)
    (hH : A.Parallel H) (u : HolomorphicSections B V f) (p₀ : P.carrier) :
    IsFlat u.val H ↔ ∀ p, (A.holomorphicEquiv C u).val p = (A.holomorphicEquiv C u).val p₀ := by
  refine ⟨fun h => ?_, A.flat_of_constant H C hH u _⟩
  have hz (p : P.carrier) :
      mfderiv 𝓘(ℂ,P.model) 𝓘(ℂ,Y.model) (A.holomorphicEquiv C u).val p = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    refine (A.lift_derivative H C hH u p v).trans ?_
    change mfderiv 𝓘(ℂ,B × V) 𝓘(ℂ,Y.model) (A.read p) (u.val.map (A.π p))
      (realDerivative u.val H (A.π p) (mfderiv 𝓘(ℂ,P.model) 𝓘(ℂ,B) A.π p v)).val = 0
    rw [h (A.π p)]
    exact map_zero _
  exact fun p => (locallyConstant_of_zero (A.holomorphicEquiv C u).val.holomorphic hz
    ).apply_eq_of_preconnectedSpace p p₀

/-- Even without curvature inequalities, horizontal holomorphic sections
are classified by the common fixed points. -/
def flatSectionsEquivFixed [PreconnectedSpace P.carrier] (C : Charts A B V)
    (hH : A.Parallel H) (p₀ : P.carrier) :
    {u : HolomorphicSections B V f // IsFlat u.val H} ≃ MulAction.fixedPoints Γ Y.carrier where
  toFun u := ⟨(A.holomorphicEquiv C u.val).val p₀, fun γ => by
    rw [← (A.holomorphicEquiv C u.val).property]
    exact (A.flat_iff_constant H C hH u.val p₀).mp u.property _⟩
  invFun y :=
    let g : EquivariantSection Γ P Y :=
      ⟨⟨fun _ => y.val, mdifferentiable_const⟩, fun γ _ => (y.property γ).symm⟩
    ⟨(A.holomorphicEquiv C).symm g, A.flat_of_constant H C hH _ y.val (fun p => by
      rw [Equiv.apply_symm_apply])⟩
  left_inv u := by
    apply Subtype.ext
    apply (A.holomorphicEquiv C).injective
    refine ((A.holomorphicEquiv C).apply_symm_apply _).trans ?_
    apply Subtype.ext
    apply ComplexManifold.HolomorphicMap.ext
    intro p
    exact ((A.flat_iff_constant H C hH u.val p₀).mp u.property p).symm
  right_inv y := by
    apply Subtype.ext
    exact congrArg (fun g : EquivariantSection Γ P Y => g.val p₀)
      ((A.holomorphicEquiv C).apply_symm_apply
        ⟨⟨fun _ => y.val, mdifferentiable_const⟩, fun γ _ => (y.property γ).symm⟩)


section Curvature

variable [PreconnectedSpace P.carrier]
    {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W]

/-- Local unitary frames and the two curvature bounds in Corollary 3.22,
now imposed on an actual section over S. The columns are measured on
the specified base basis by the differential of the fiber coordinate. -/
def CurvatureData (b : S → Module.Basis ι ℂ B) (W : Type*)
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (μ κ : ℝ) (u : HolomorphicSections B V f) : Prop :=
  ∃ (v : S → ι → W) (t : ∀ s, Frame b v s W) (T : S → KahlerTensor W),
    (∀ p : P.carrier, ∃ U : Y.model ≃ₗ[ℂ] W,
      ∀ i, U (A.column H u.val p (b (A.π p) i)) = v (A.π p) i) ∧
    (∀ s, (t s).Holomorphic) ∧ (∀ s, (t s).FlatChart) ∧
    (∀ s, ∃ K, (t s).CotangentMatrix K ∧ Frame.LowerBound K μ) ∧
    (∀ s x y, (t s).bisectional x y = -(T s).K x y) ∧
    (∀ s x, κ * ‖x‖ ^ 4 ≤ (T s).K x x)

variable (C : Charts A B V) (hH : A.Parallel H)
    (b : S → Module.Basis ι ℂ B) (hS : CompactSpace S)
    {μ κ : ℝ} (hm : 0 ≤ μ) (hk : 0 ≤ κ) (hpos : 0 < μ + κ)

omit [PreconnectedSpace P.carrier] in
include C hH hS hm hk hpos in
theorem lift_zero (u : HolomorphicSections B V f) (h : A.CurvatureData H b W μ κ u)
    (p : P.carrier) :
    mfderiv 𝓘(ℂ,P.model) 𝓘(ℂ,Y.model) (A.holomorphicEquiv C u).val p = 0 := by
  obtain ⟨v,t,T,hcol,hh,hflat,hb,hR,hf⟩ := h
  let _ := realCharts B S
  have hz := flatOfCurvature b v T hS (Frame.energy_smooth t (fun s => (hh s).smooth))
    (kahlerChernLu t T hh hflat hR) (fun s => (t s).grad_nonneg) hm
    (fun s => by
      obtain ⟨K,hK,hl⟩ := hb s
      exact (t s).base_lower_bound (stdOrthonormalBasis ℂ W) hK hl) hk hf hpos
  obtain ⟨U,hU⟩ := hcol p
  have hc : A.complexColumn H C hH u p = 0 := by
    apply (b (A.π p)).ext
    intro i
    apply U.injective
    change U (A.column H u.val p (b (A.π p) i)) = U 0
    rw [hU, hz, map_zero]
  apply ContinuousLinearMap.ext
  intro z
  exact (A.lift_derivative H C hH u p z).trans
    (DFunLike.congr_fun hc (mfderiv 𝓘(ℂ,P.model) 𝓘(ℂ,B) A.π p z))




include C hH hS hm hk hpos in
/-- Corollary 3.22. Every holomorphic section is flat for the original
connection, tested by the vanishing of its vertical differential. -/
theorem isFlat (u : HolomorphicSections B V f) (h : A.CurvatureData H b W μ κ u) :
    IsFlat u.val H := by
  by_cases hP : Nonempty P.carrier
  · obtain ⟨p⟩ := hP
    apply (A.flat_iff_constant H C hH u p).mpr
    exact fun q => (locallyConstant_of_zero (A.holomorphicEquiv C u).val.holomorphic
      (A.lift_zero H C hH b hS hm hk hpos u h)).apply_eq_of_preconnectedSpace q p
  · intro s
    exact False.elim (hP ⟨(A.onto s).choose⟩)

variable (h : ∀ u : HolomorphicSections B V f, A.CurvatureData H b W μ κ u)

/-- Evaluation at a chosen lift and descent of the constant equivariant
map are the two inverse maps in Corollary 3.22. -/
def fixedPoints (C : Charts A B V) (hH : A.Parallel H)
    (b : S → Module.Basis ι ℂ B) (hS : CompactSpace S)
    {μ κ : ℝ} (hm : 0 ≤ μ) (hk : 0 ≤ κ) (hpos : 0 < μ + κ)
    (h : ∀ u : HolomorphicSections B V f, A.CurvatureData H b W μ κ u)
    (p₀ : P.carrier) : HolomorphicSections B V f ≃ MulAction.fixedPoints Γ Y.carrier :=
  let e : HolomorphicSections B V f ≃ {u : HolomorphicSections B V f // IsFlat u.val H} :=
    { toFun := fun u => ⟨u,A.isFlat H C hH b hS hm hk hpos u (h u)⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  e.trans (A.flatSectionsEquivFixed H C hH p₀)

theorem fixedPoints_apply (u : HolomorphicSections B V f) (p₀ : P.carrier) :
    (A.fixedPoints H C hH b hS hm hk hpos h p₀ u).val =
      A.read p₀ (u.val.map (A.π p₀)) := rfl

theorem fixedPoints_symm_apply (y : MulAction.fixedPoints Γ Y.carrier) (p₀ p : P.carrier) :
    ((A.fixedPoints H C hH b hS hm hk hpos h p₀).symm y).val.map (A.π p) =
      A.display p y.val :=
  A.descend_apply ⟨fun _ => y.val,fun γ _ => (y.property γ).symm⟩ p

include C hH hS hm hk hpos h in
theorem exists_iff_common_fixed_point (p₀ : P.carrier) :
    Nonempty (HolomorphicSections B V f) ↔ ∃ y : Y.carrier, ∀ γ : Γ, γ • y = y := by
  rw [(A.fixedPoints H C hH b hS hm hk hpos h p₀).nonempty_congr]
  exact ⟨fun ⟨y⟩ => ⟨y.val,y.property⟩, fun ⟨y,hy⟩ => ⟨⟨y,hy⟩⟩⟩

end Curvature

end Suspension
end NonlinearBKNMorphism.Schwarz
