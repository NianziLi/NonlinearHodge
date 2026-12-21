import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianAtlas
import NonlinearBKNMorphism.Geometry.Subfibrations.LeviForm

/-!
# The almost complex structure on a pullback

The Cartesian differential intertwines the product endomorphism and
the endomorphism on the pullback, even at ramification points.
-/

open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open Filter Set

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian

universe u v w z a

variable {D B V : Type u} {M : Type a} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ,D) ∞ M]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]

  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]

variable (P : ComplexFiberBundleOver B V X S Y) (p : M → S)
    (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)

local notation "IM" => 𝓘(ℝ,D)
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IE" => 𝓘(ℝ,D × V)
local notation "IS" => 𝓘(ℝ,B)

open Graphs

/-- Regard a bundle almost complex structure as a tangent endomorphism. -/
def onTotal (J : TotalJ P) : AlmostComplex (B × V) X := ⟨J.J,J.square⟩

variable (t : Cartesian p P.f)

local notation "E" => D × V

/-- The derivative of the forgetful map identifies the two vertical spaces. -/
def fiberEquiv (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p) (t : Cartesian p P.f) :
    letI := atlas P p hp
    verticalSpace D V («over» p P.f) t ≃ₗ[ℝ] verticalSpace B V P.f t.val.2 := by
  let _ := atlas P p hp
  let A := (realD D B p t.val.1).toLinearMap
  let C := bundleD (B := B) (V := V) P.f t.val.2
  let e := tangentEquiv P p hp t
  let L := baseProjection A C
  refine (show verticalSpace D V («over» p P.f) t ≃ₗ[ℝ] LinearMap.ker L from ?_).trans
    (verticalIso A C)
  exact
    { toFun := fun v => ⟨e v.val,v.property⟩
      invFun := fun w => ⟨e.symm w.val,(congrArg L (e.apply_symm_apply w.val)).trans w.property⟩
      left_inv := fun v => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun v => Subtype.ext (e.apply_symm_apply _)
      map_add' := fun v w => Subtype.ext (map_add e _ _)
      map_smul' := fun a v => Subtype.ext (map_smul e _ _) }

theorem fiberEquiv_val :
    letI := atlas P p hp
    ∀ v : verticalSpace D V («over» p P.f) t,
      (fiberEquiv P p hp t v).val = realD E (B × V) (forget p P.f) t v.val := by
  intro v
  rfl

omit [TopologicalSpace M] in
theorem over_surjective : Function.Surjective («over» p P.f) := by
  intro y
  obtain ⟨x,hx⟩ := P.surjective (p y)
  exact ⟨⟨(y,x),hx.symm⟩,rfl⟩

theorem over_submersion :
    letI := atlas P p hp
    Function.Surjective (realD E D («over» p P.f) t) := by
  let _ := atlas P p hp
  let A := (realD D B p t.val.1).toLinearMap
  let C := bundleD (B := B) (V := V) P.f t.val.2
  exact (submersive A C (submersion P t.val.2)).comp (tangentEquiv P p hp t).surjective

/-- Pull back an arbitrary splitting along the base differential. -/
def lift (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p) (t : Cartesian p P.f) (H : Horizontal P) :
    D →ₗ[ℝ] E :=
  (tangentEquiv P p hp t).symm.toLinearMap.comp
    (pullLift (realD D B p t.val.1).toLinearMap
      (bundleD (B := B) (V := V) P.f t.val.2) (H.lift t.val.2) (H.base t.val.2))

theorem lift_val (H : Horizontal P) (v : D) :
    (tangentEquiv P p hp t (lift P p hp t H v)).val =
      (v,H.lift t.val.2 (realD D B p t.val.1 v)) :=
  congrArg Subtype.val ((tangentEquiv P p hp t).apply_symm_apply _)

/-- The relative endomorphism transported by the actual derivative of
the second projection. -/
def verticalJ (hp : ContMDiff IM IS ∞ p) :
    letI := atlas P p hp
    VerticalEnd D V («over» p P.f) := by
  let _ := atlas P p hp
  let e := fiberEquiv P p hp
  exact fun t => (e t).symm.toLinearMap.comp ((P.J t.val.2).comp (e t).toLinearMap)

theorem fiberEquiv_complex :
    letI := atlas P p hp
    ∀ v : verticalSpace D V («over» p P.f) t,
      fiberEquiv P p hp t (verticalJ P p hp t v) =
        P.J t.val.2 (fiberEquiv P p hp t v) := by
  intro v
  exact (fiberEquiv P p hp t).apply_symm_apply _

theorem vertical_square :
    letI := atlas P p hp
    ∀ v : verticalSpace D V («over» p P.f) t,
      verticalJ P p hp t (verticalJ P p hp t v) = -v := by
  let _ := atlas P p hp
  intro v
  apply (fiberEquiv P p hp t).injective
  rw [fiberEquiv_complex,fiberEquiv_complex,P.square,map_neg]

variable [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D]
  (hol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p) (J : TotalJ P)

private def kernelJ (hp : ContMDiff IM IS ∞ p)
    (hol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p) (J : TotalJ P) (t : Cartesian p P.f) :
    let T := tangentPullback (realD D B p t.val.1).toLinearMap
      (bundleD (B := B) (V := V) P.f t.val.2)
    T →ₗ[ℝ] T := by
  let A := (realD D B p t.val.1).toLinearMap
  let C := bundleD (B := B) (V := V) P.f t.val.2
  let L := (complexJ D M).J t.val.1
  let K := (complexJ B S).J (p t.val.1)
  exact
    { toFun := fun v => ⟨(L v.val.1,J.J t.val.2 v.val.2),
        tangentPullback_stable A C L (J.J t.val.2) K
          (complexJ_mfderiv (hol _) ((hp _).mdifferentiableAt (by simp))) (J.base _) v⟩
      map_add' := fun x y => Subtype.ext (Prod.ext (map_add L _ _) (map_add (J.J _) _ _))
      map_smul' := fun a x => Subtype.ext (Prod.ext (map_smul L _ _) (map_smul (J.J _) _ _)) }

/-- The structure induced by restricting the product endomorphism. -/
def almost (hp : ContMDiff IM IS ∞ p)
    (hol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p) (J : TotalJ P) :
    letI := atlas P p hp
    AlmostComplex E (Cartesian p P.f) := by
  let _ := atlas P p hp
  let e := tangentEquiv P p hp
  let R := kernelJ P p hp hol J
  refine ⟨fun t => (e t).symm.toLinearMap.comp ((R t).comp (e t).toLinearMap),?_⟩
  intro x v
  change (e x).symm (R x (e x ((e x).symm (R x (e x v))))) = -v
  rw [(e x).apply_symm_apply]
  have h (w) : R x (R x w) = -w :=
    Subtype.ext (Prod.ext ((complexJ D M).sq _ w.val.1) (J.square _ w.val.2))
  rw [h,map_neg]
  exact congrArg Neg.neg ((e x).symm_apply_apply (show E from v))

theorem almost_val (v : E) :
    letI := atlas P p hp
    (tangentEquiv P p hp t ((almost P p hp hol J).J t v)).val =
      ((complexJ D M).J t.val.1 (tangentEquiv P p hp t v).val.1,
        J.J t.val.2 (tangentEquiv P p hp t v).val.2) :=
  congrArg Subtype.val ((tangentEquiv P p hp t).apply_symm_apply
    (kernelJ P p hp hol J t (tangentEquiv P p hp t v)))

theorem projections_pseudo :
    letI := atlas P p hp
    PseudoHolomorphic (almost P p hp hol J) (complexJ D M) («over» p P.f) ∧
      PseudoHolomorphic (almost P p hp hol J) (onTotal P J) (forget p P.f) := by
  let _ := atlas P p hp
  exact ⟨fun y v => congrArg Prod.fst (almost_val P p hp y hol J v),
    fun y v => congrArg Prod.snd (almost_val P p hp y hol J v)⟩

theorem almost_vertical :
    letI := atlas P p hp
    ∀ v : verticalSpace D V («over» p P.f) t,
      (almost P p hp hol J).J t v.val = (verticalJ P p hp t v).val := by
  let _ := atlas P p hp
  intro v
  apply (tangentEquiv P p hp t).injective
  apply Subtype.ext
  refine (almost_val P p hp t hol J v.val).trans (Prod.ext ?_ ?_)
  · exact ((congrArg ((complexJ D M).J _) v.property).trans (map_zero _)).trans
      (show realD E D («over» p P.f) t (verticalJ P p hp t v).val = 0 from
        (verticalJ P p hp t v).property).symm
  · exact (J.vertical _ (fiberEquiv P p hp t v)).trans
      (congrArg Subtype.val (fiberEquiv_complex P p hp t v).symm)

/-- The canonical section is pseudo-holomorphic exactly when the map
defining it is pseudo-holomorphic. -/
theorem liftSection_pseudo_iff (u : M → X) (hu : ContMDiff IM IX ∞ u)
    (hπ : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) (P.f ∘ u)) :
    letI := atlas P (P.f ∘ u) (P.smooth.comp hu)
    PseudoHolomorphic (complexJ D M) (almost P (P.f ∘ u) (P.smooth.comp hu) hπ J)
      (liftSection P.f u) ↔ PseudoHolomorphic (complexJ D M) (onTotal P J) u := by
  let _ := atlas P (P.f ∘ u) (P.smooth.comp hu)
  let e := tangentEquiv P (P.f ∘ u) (P.smooth.comp hu)
  have equivAt (x : M) (v : D) :
      let y := liftSection P.f u x
      let L := realD D E (liftSection P.f u) x
      L ((complexJ D M).J x v) = (almost P (P.f ∘ u) (P.smooth.comp hu) hπ J).J y (L v) ↔
        realD D (B × V) u x ((complexJ D M).J x v) = J.J (u x) (realD D (B × V) u x v) := by
    dsimp only
    erw [← (e (liftSection P.f u x)).injective.eq_iff,← Subtype.val_inj]
    unfold e
    erw [tangent_liftSection P u hu,almost_val,tangent_liftSection P u hu]
    exact ⟨fun h => congrArg Prod.snd h,fun h => Prod.ext rfl h⟩
  exact ⟨fun h x v => (equivAt x v).mp (h x v),fun h x v => (equivAt x v).mpr (h x v)⟩

end NonlinearBKNMorphism.Subfibrations.Cartesian
