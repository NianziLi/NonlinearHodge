import NonlinearBKNMorphism.Geometry.Correspondence.GraphQuotient

/-!
# Recovery of a quotient operator before integrability

Smoothness is tested on local representatives. A preexisting smooth
quotient splitting provides real lifts of the moving base columns.
Their graphs supply smooth representatives of the new splitting.
-/

noncomputable section

namespace NonlinearBKNMorphism.Graphs.DolbeaultModel

open Filter TopologicalSpace Sections ComplexCoordinates
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open scoped Manifold ContDiff Topology

set_option maxHeartbeats 450000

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
  {P : ComplexFiberBundleOver B V X S Y}
  (I : TotalJ P)

variable (H : Horizontal P)

/-- Any representative of a splitting above a base vector has the
prescribed real projection. -/
theorem representative_real (D : QuotientDbar P) (x : X) (a : antiSpace B)
    (w : ComplexTangent B V x) (hw : (barred (P.T10 x)).mkQ w = D.val x a) :
    bundleD (B := B) (V := V) P.f x (vr w) = vr a.val := by
  have h := ((isDbar_iff_liftedColumns P D.val).mp D.property).1 x a
  rw [← hw] at h
  exact congrArg vr h

/-- Graph lifts of smooth quotient columns are smooth under the
pointwise regularity hypothesis on the total almost complex structure. -/
theorem graphSplitting_isDbar
    (h : ∀ (A : (t : X) → RealT B V t) (x : X), SmoothTangentAt B V A x →
      SmoothTangentAt B V (fun t => I.J t (A t)) x) :
    VerticalTranslation.IsDbar P (graphSplitting I H) := by
  refine (isDbar_iff_liftedColumns P _).mpr ⟨graphSplitting_right I H,?_⟩
  obtain ⟨D⟩ := quotientDbar_nonempty P
  intro A x hx v
  obtain ⟨L,hL,he⟩ := ((isDbar_iff_liftedColumns P D.val).mp D.property).2 A x hx v
  let R (t : X) := vr (L t)
  refine ⟨fun t => vec (R t) (I.J t (R t)),⟨hL.1,h R x hL.1⟩,?_⟩
  filter_upwards [he] with t ht
  exact (graphSplitting_apply I H t (A.uMap t v) (R t)
    (representative_real D t (A.uMap t v) (L t) ht)).symm

theorem graphSplitting_iff (D : QuotientDbar P) :
    D.val = graphSplitting I H ↔ dolbeaultJ P D = I := by
  constructor
  · intro h
    have he : (dolbeaultJ P D).J = I.J := by
      funext x
      apply LinearMap.ext
      intro r
      symm
      apply (mem_antiPlane_iff P D x r (I.J x r)).mp
      let b := bundleD (B := B) (V := V) P.f x r
      let a : antiSpace B := ⟨vec b (Complex.I • b),b,rfl⟩
      refine ⟨a,?_⟩
      change identifyQuotient P x (D.val x a) = _
      rw [h,graphSplitting_apply I H x a r rfl]
      rfl
    suffices ∀ A K : TotalJ P, A.J = K.J → A = K from this _ _ he
    rintro ⟨a,_,_,_⟩ ⟨b,_,_,_⟩ e
    cases e
    rfl
  · intro e
    subst I
    funext x
    apply LinearMap.ext
    intro a
    obtain ⟨w,hw⟩ := (barred (P.T10 x)).mkQ_surjective (D.val x a)
    have hm : vec (vr w) (vi w) ∈ antiPlane P D x := by
      rw [show vec (vr w) (vi w) = w from vec_ext rfl rfl]
      exact ⟨a,(congrArg (identifyQuotient P x) hw).symm⟩
    have hi := (mem_antiPlane_iff P D x _ _).mp hm
    rw [graphSplitting_apply _ H x a (vr w) (representative_real D x a w hw),← hw]
    exact congrArg (barred (P.T10 x)).mkQ (vec_ext rfl hi)

/-- The real almost complex structure determines the operator uniquely.
No integrability assumption is required. -/
theorem existsUnique_operator_of_smooth
    (h : ∀ (A : (t : X) → RealT B V t) (x : X), SmoothTangentAt B V A x →
      SmoothTangentAt B V (fun t => I.J t (A t)) x) :
    ∃! D : QuotientDbar P, dolbeaultJ P D = I := by
  obtain ⟨K⟩ := horizontal_nonempty P
  let d : QuotientDbar P := ⟨graphSplitting I K, graphSplitting_isDbar I K h⟩
  exact ⟨d,(graphSplitting_iff I K d).mp rfl,
    fun D hD => Subtype.ext ((graphSplitting_iff I K D).mpr hD)⟩

end NonlinearBKNMorphism.Graphs.DolbeaultModel
