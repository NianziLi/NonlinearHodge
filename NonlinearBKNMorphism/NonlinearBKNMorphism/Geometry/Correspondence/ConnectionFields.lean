import NonlinearBKNMorphism.Geometry.Sections.TotalConnection
import NonlinearBKNMorphism.Geometry.ComplexBundles.ProductHorizontalLift
import NonlinearBKNMorphism.Geometry.ComplexBundles.VerticalTypeProjection

/-!
# Recovering the two fields of a connection splitting

Given two real connections, take the vertical difference of their
lifts, complexify and project to the relative holomorphic tangent.
Its restrictions to the two base types are smooth. Their real parts
recover the prescribed difference.
-/

noncomputable section
namespace NonlinearBKNMorphism.Sections

open scoped Manifold ContDiff Topology
open Filter Bundle
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.Foundations.VerticalTypeProjection

open private chart_eval from NonlinearBKNMorphism.Geometry.Sections.TotalConnection

namespace ConnectionFields

universe u v w z
variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)
  (H K : RealConnection B V P.f)

local notation "IX" => 𝓘(ℝ,B × V)
local notation "TX" => TangentBundle IX X


omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [FiniteDimensional ℝ V] [T2Space X] [SecondCountableTopology X] in
/-- The section test in the tangent chart agrees with smoothness
as a map to the tangent bundle. -/
theorem section_iff (a : (x : X) → RealT B V x) (x : X) :
    SmoothTangentAt B V a x ↔ ContMDiffAt IX (ModelWithCorners.prod IX IX) ∞
      (fun y => (⟨y,a y⟩ : TX)) x := by
  rw [contMDiffAt_totalSpace_iff]
  constructor
  · intro h
    refine ⟨contMDiffAt_id,h.congr_of_eventuallyEq ?_⟩
    filter_upwards [(chartAt (B × V) x).open_source.mem_nhds (mem_chart_source _ _)] with y hy
    exact chart_eval x y hy (a y)
  · intro h
    apply h.2.congr_of_eventuallyEq
    filter_upwards [(chartAt (B × V) x).open_source.mem_nhds (mem_chart_source _ _)] with y hy
    exact (chart_eval x y hy (a y)).symm

/-- A smooth real projector gives a smooth lift of a moving base vector. -/
theorem smooth_lift (a : X → B) (x : X) (ha : Trivialization.SmoothRealBaseAt P a x) :
    SmoothTangentAt B V (fun y => H.lift y (a y)) x := by
  obtain ⟨U,e,hx,he⟩ := P.locallyTrivial (P.f x)
  have ht : x ∈ e.source := by rw [he.source_eq]; exact hx
  let w := fun y => Trivialization.H B V e y (a y)
  let s := fun y => (⟨y,w y⟩ : TX)
  have hs : ContMDiffAt IX (ModelWithCorners.prod IX IX) ∞ s x :=
    (section_iff w x).mp (Trivialization.smoothH P he ht a ha)
  have hv := (H.smooth (s x)).comp x hs
  apply (section_iff _ _).mpr
  apply (hs.sub_section hv).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem ht] with y hy
  have h : bundleD (B := B) (V := V) P.f y (w y) = a y :=
    Trivialization.rightInverse P he hy (a y)
  change (⟨y,H.lift y (a y)⟩ : TX) = ⟨y,w y - (w y -
      H.lift y (bundleD (B := B) (V := V) P.f y (w y)))⟩
  rw [h,sub_sub_cancel]


def difference (x : X) : CVec B →ₗ[ℂ] verticalC P x :=
  (cMap (K.lift x - H.lift x)).codRestrict _ (by
    intro a
    change cMap (bundleD (B := B) (V := V) P.f x) (cMap (K.lift x - H.lift x) a) = 0
    apply vec_ext
    · change bundleD (B := B) (V := V) P.f x (K.lift x (vr a) - H.lift x (vr a)) = 0
      rw [map_sub,K.right,H.right,sub_self]
    · change bundleD (B := B) (V := V) P.f x (K.lift x (vi a) - H.lift x (vi a)) = 0
      rw [map_sub,K.right,H.right,sub_self])

theorem smooth_difference (a : X → CVec B) (x : X) (ha : SmoothBaseAt B V P.f a x) :
    SmoothComplexAt B V (fun y => (difference P H K y (a y)).val) x := by
  obtain ⟨s,hs,hr,hi⟩ := ha
  have d (b : X → B) (hb : Trivialization.SmoothRealBaseAt P b x) :
      SmoothTangentAt B V (fun y => K.lift y (b y) - H.lift y (b y)) x := by
    unfold SmoothTangentAt
    simp only [map_sub]
    exact (smooth_lift P K b x hb).sub (smooth_lift P H b x hb)
  exact ⟨d (fun y => vr (a y)) ⟨s,hs,hr⟩,d (fun y => vi (a y)) ⟨s,hs,hi⟩⟩

/-- Identify the quotient projection used in the section operators
with the smooth first component of the vertical type decomposition. -/
theorem smooth_project (a : (y : X) → verticalC P y) (x : X)
    (ha : SmoothComplexAt B V (fun y => (a y).val) x) :
    SmoothComplexAt B V (fun y => (project10 P y (a y)).val) x := by
  obtain ⟨_,e,add,smooth,_⟩ := smoothVerticalTypeProjection P
  have eq (y : X) : project10 P y (a y) = (e y (a y)).1 := by
    apply includeVertical_injective
    rw [project10_class]
    apply (quotient_eq_iff (P.T01 y) _ _).mpr
    let t : complexVertical P y := a y
    have h : t.val = (e y t).1.val + (e y t).2.val :=
      (congrArg Subtype.val ((e y).symm_apply_apply t)).symm.trans
        (add y (e y t).1 (e y t).2)
    change t.val - (e y t).1.val ∈ P.T01 y
    rw [h,add_sub_cancel_left]
    exact (e y t).2.property
  simp_rw [eq]
  exact ((smooth a x).mp ha).1

def field (x : X) : CVec B →ₗ[ℂ] P.T10 x := (project10 P x).comp (difference P H K x)

theorem smooth_field (a : X → CVec B) (x : X) (ha : SmoothBaseAt B V P.f a x) :
    SmoothComplexAt B V (fun y => (field P H K y (a y)).val) x :=
  smooth_project P _ x (smooth_difference P H K a x ha)

/-- The complex-linear part of the vertical displacement. -/
def theta : AlmostHiggsField P where
  field x := (field P H K x).comp holomorphicInclusion
  smooth a x ha := smooth_field P H K (fun y => incl10 (a y)) x ha

/-- The other type, written on the antiholomorphic subspace. -/
def thetaBar (x : X) : antiSpace B →ₗ[ℂ] P.T10 x :=
  (field P H K x).comp (antiSpace B).subtype

theorem smooth_bar : SmoothConjugateField P (thetaBar P H K) :=
  fun a x ha => smooth_field P H K (fun y => (a y).val) x ha


/-- The extracted pair reconstructs the original real connection. -/
theorem recover (x : X) (b : B) :
    H.lift x b + realShift P (theta P H K) (thetaBar P H K) x b = K.lift x b := by
  let φ := theta P H K
  let ψ := thetaBar P H K
  let Δ := K.lift x - H.lift x
  let r := cMap Δ (incl10 b) - cMap (realShift P φ ψ x) (incl10 b)
  have neg (v : P.T10 x) : barV v.val ∈ P.T01 x :=
    (P.conjugate_mem x v.val).mp v.property
  have hv : r ∈ P.T01 x := by
    unfold r
    rw [realShift10,← sub_sub]
    exact (P.T01 x).sub_mem (project10_remainder P x (difference P H K x (incl10 b)))
      (neg (ψ x (baseBar b)))
  have hc : barV r ∈ P.T01 x := by
    have he : barV (incl10 b) = incl01 b := by
      apply vec_ext
      · rfl
      · exact neg_neg _
    unfold r
    rw [barV_sub,← cMap_barV,← cMap_barV,he,realShift01,← sub_sub]
    exact (P.T01 x).sub_mem (project10_remainder P x (difference P H K x (incl01 b)))
      (neg (φ.field x b))
  have hz := P.intersection_zero x r ((P.conjugate_mem x r).mpr hc) hv
  have e : K.lift x b - H.lift x b = realShift P φ ψ x b :=
    sub_eq_zero.mp (congrArg vr hz)
  exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp e).symm

theorem total :
    totalConnection P H (theta P H K) (thetaBar P H K) (smooth_bar P H K) = K := by
  have eq_conn {U W : RealConnection B V P.f} (h : ∀ x b, U.lift x b = W.lift x b) :
      U = W := by
    have e : U.lift = W.lift := funext fun x => LinearMap.ext (h x)
    cases U
    cases W
    cases e
    rfl
  exact eq_conn (recover P H K)


variable (φ : AlmostHiggsField P) (ψ : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (hs : SmoothConjugateField P ψ)

private theorem displacement (x : X) :
    (totalConnection P H φ ψ hs).lift x - H.lift x = realShift P φ ψ x := by
  change (H.lift x + realShift P φ ψ x) - H.lift x = _
  exact add_sub_cancel_left _ _

private theorem negative_zero (x : X) (v : P.T10 x) :
    (P.T01 x).mkQ (barV v.val) = 0 := by
  change barV v.val ∈ LinearMap.ker (P.T01 x).mkQ
  rw [Submodule.ker_mkQ]
  exact (P.conjugate_mem x v.val).mp v.property

theorem extract (x : X) (b : B) :
    (theta P H (totalConnection P H φ ψ hs)).field x b = φ.field x b := by
  apply includeVertical_injective
  change includeVertical P x (project10 P x
    (difference P H (totalConnection P H φ ψ hs) x (incl10 b))) = _
  rw [project10_class]
  change (P.T01 x).mkQ
    (cMap ((totalConnection P H φ ψ hs).lift x - H.lift x) (incl10 b)) = _
  rw [displacement,realShift10,map_add,negative_zero,add_zero]
  rfl

theorem extract_bar (x : X) (a : antiSpace B) :
    thetaBar P H (totalConnection P H φ ψ hs) x a = ψ x a := by
  obtain ⟨b,rfl⟩ := baseBar_surjective a
  apply includeVertical_injective
  change includeVertical P x (project10 P x
    (difference P H (totalConnection P H φ ψ hs) x (incl01 b))) = _
  rw [project10_class]
  change (P.T01 x).mkQ
    (cMap ((totalConnection P H φ ψ hs).lift x - H.lift x) (incl01 b)) = _
  rw [displacement,realShift01,map_add,negative_zero,add_zero]
  rfl

/-- The field pair is uniquely determined by the choice of the two
connections. This does not assert that the pair is harmonic. -/
def equivalence : RealConnection B V P.f ≃
    AlmostHiggsField P × {ψ : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x // SmoothConjugateField P ψ} where
  toFun K := (theta P H K,⟨thetaBar P H K,smooth_bar P H K⟩)
  invFun t := totalConnection P H t.1 t.2.val t.2.property
  left_inv := total P H
  right_inv := by
    rintro ⟨φ,ψ,h⟩
    refine Prod.ext ?_ (Subtype.ext (funext fun x => LinearMap.ext (extract_bar P H φ ψ h x)))
    have e : (theta P H (totalConnection P H φ ψ h)).field = φ.field :=
      funext fun x => LinearMap.ext (extract P H φ ψ h x)
    change theta P H (totalConnection P H φ ψ h) = φ
    generalize θeq : theta P H (totalConnection P H φ ψ h) = θ at e ⊢
    cases φ
    cases θ
    cases e
    rfl

end ConnectionFields
end NonlinearBKNMorphism.Sections

