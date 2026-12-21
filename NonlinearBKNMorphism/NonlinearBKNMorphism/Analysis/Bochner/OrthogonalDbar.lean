import NonlinearBKNMorphism.Geometry.Correspondence.BundleGraph
import NonlinearBKNMorphism.Geometry.Correspondence.QuotientOperators
import NonlinearBKNMorphism.Geometry.Correspondence.ExteriorSectionsAll

/-!
# The Dolbeault operator of an orthogonal lift

For a real form of type (1,1) the orthogonal complement of the vertical
tangent space is complex. Positivity is needed only on the vertical space.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open MeasureTheory TopologicalSpace Coupling
open scoped Manifold Topology ContDiff

universe u v w z


open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Definition216
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Vanishing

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

open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open Graphs.Hamiltonian Linearization

variable {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
    {ωX : Subfibrations.TwoForm (B × V) X} {D : QuotientDbar P}

local notation "W" => (fun x => bilinear (Global.val ωX x))

/-- The almost complex structure belonging to the Dolbeault operator. -/
def quotientJ (P : ComplexFiberBundleOver B V X S Y) (D : QuotientDbar P) :
    Subfibrations.AlmostComplex (B × V) X where
  J := Sections.inducedJ P D
  sq := Sections.inducedJ_square P D

theorem Induces.lift_complex (hW : Induces g H W)
    (hJ : Subfibrations.TypeEleven (quotientJ P D) ωX) (x : X) (b : B) :
    Sections.inducedJ P D x (H.lift x b) = H.lift x (Complex.I • b) := by
  let k : verticalSpace B V P.f x :=
    ⟨Sections.inducedJ P D x (H.lift x b) - H.lift x (Complex.I • b), by
      change bundleD (B := B) (V := V) P.f x _ = 0
      rw [map_sub, inducedJ_projects, H.right, H.right, sub_self]⟩
  have hz : g.omegaRel.form x k (P.J x k) = 0 := by
    rw [← hW.restricts]
    change bilinear (Global.val ωX x)
      (Sections.inducedJ P D x (H.lift x b) - H.lift x (Complex.I • b)) (P.J x k).val = 0
    erw [map_sub, LinearMap.sub_apply, hW.orthogonal, sub_zero, ← inducedJ_vertical P D x k]
    exact (hJ x (H.lift x b) k.val).trans (hW.orthogonal x b k)
  have hk : k = 0 := by
    by_contra hn
    exact ((g.kahler (P.f x) ⟨x,rfl⟩).1 k hn).ne' hz
  exact sub_eq_zero.mp (congrArg Subtype.val hk)

theorem Induces.dbar (hW : Induces g H W)
    (hJ : Subfibrations.TypeEleven (quotientJ P D) ωX) : InducesDbar P H D := by
  intro x a
  obtain ⟨b,rfl⟩ := baseBar_surjective a
  obtain ⟨c,hc⟩ := (mem_antiPlane_iff P D x (H.lift x b)
    (H.lift x (Complex.I • b))).mpr (hW.lift_complex hJ x b).symm
  have he : cMap (bundleD (B := B) (V := V) P.f x)
      (vec (H.lift x b) (H.lift x (Complex.I • b))) = c.val := by
    rw [← dbarLift_right P D x c, hc]
    rfl
  have e : c = baseBar b := by
    apply Subtype.ext
    apply he.symm.trans
    apply vec_ext
    · exact H.right x b
    · exact H.right x _
  subst c
  exact hc.symm

end NonlinearBKNMorphism.Bochner
