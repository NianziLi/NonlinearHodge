import NonlinearBKNMorphism.Geometry.Correspondence.IntegrableAtlas

/-!
# A quotient splitting from a total almost complex structure

Take the graph of the total almost complex structure over any real
horizontal lift. Differences of lifts give vertical (0,1) vectors.
Thus the quotient class is independent of the horizontal lift, and
the resulting map on the antiholomorphic base tangent is complex linear.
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

local notation "df" => bundleD (B := B) (V := V) P.f

/-- The class of an antiholomorphic vector in the actual tangent quotient. -/
def graphClass (x : X) (r : RealT B V x) : QuotientFiber P x :=
  (barred (P.T10 x)).mkQ (vec r (I.J x r))

theorem graphClass_congr (x : X) {r t : RealT B V x}
    (h : df x r = df x t) : graphClass I x r = graphClass I x t := by
  let k : verticalSpace B V P.f x := ⟨r - t, by
    change df x (r - t) = 0
    rw [map_sub,h,sub_self]⟩
  apply (quotient_eq_iff (barred (P.T10 x)) _ _).mpr
  rw [barred_eq]
  refine ⟨k,?_⟩
  apply vec_ext
  · rfl
  · exact ((I.vertical x k).symm.trans (map_sub (I.J x) r t)).symm

theorem graphClass_project (x : X) (a : antiSpace B) (r : RealT B V x)
    (h : df x r = vr a.val) : baseProjection P x (graphClass I x r) = a.val := by
  obtain ⟨b,hb⟩ := a.property
  have hr : df x r = b := h.trans (congrArg vr hb.symm)
  rw [← hb]
  apply vec_ext
  · exact hr
  · exact (I.base x r).trans (congrArg (Complex.I • ·) hr)

theorem graphClass_scale (x : X) (r : RealT B V x) (c : ℂ) :
    graphClass I x (c.re • r - c.im • I.J x r) = c • graphClass I x r := by
  unfold graphClass
  rw [← map_smul (barred (P.T10 x)).mkQ]
  apply congrArg
  apply vec_ext
  · rfl
  · change I.J x (c.re • r - c.im • I.J x r) = c.re • I.J x r + c.im • r
    rw [map_sub,map_smul,map_smul,I.square,smul_neg,sub_neg_eq_add]

variable (H : Horizontal P)

/-- A pointwise representative of the splitting. No regularity of the
auxiliary horizontal space is needed. -/
def graphSplitting : MapFamily P := fun x =>
  { toFun := fun a => graphClass I x (H.lift x (vr a.val))
    map_add' := by
      intro a b
      change graphClass I x (H.lift x (vr a.val + vr b.val)) = _
      rw [map_add]
      unfold graphClass
      rw [← map_add (barred (P.T10 x)).mkQ]
      apply congrArg
      exact vec_ext rfl (map_add (I.J x) _ _)
    map_smul' := by
      intro c a
      change graphClass I x (H.lift x (vr (c • a.val))) =
        c • graphClass I x (H.lift x (vr a.val))
      rw [← graphClass_scale]
      apply graphClass_congr
      obtain ⟨b,hb⟩ := a.property
      rw [H.base,map_sub,map_smul,map_smul,I.base,H.base,← hb]
      rfl }

theorem graphSplitting_apply (x : X) (a : antiSpace B) (r : RealT B V x)
    (h : df x r = vr a.val) : graphSplitting I H x a = graphClass I x r :=
  graphClass_congr I x ((H.base x (vr a.val)).trans h.symm)

theorem graphSplitting_right (x : X) (a : antiSpace B) :
    baseProjection P x (graphSplitting I H x a) = a.val :=
  graphClass_project I x a _ (H.base x _)

end NonlinearBKNMorphism.Graphs.DolbeaultModel
