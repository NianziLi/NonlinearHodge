import NonlinearBKNMorphism.Geometry.ClassicalBundles.PrincipalComparison
import NonlinearBKNMorphism.Geometry.HiggsBundles.PseudocurvatureCorrespondence

/-!
# The adjoint orbit quotient of the principal pseudo-curvature

The adjoint bundle constructed from linear frames has the same fiber
as the orbit quotient used for the associated-bundle formula.
-/

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.AssociatedHiggs
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle


namespace NonlinearBKNMorphism.ClassicalBundles.Principal

universe u

variable {G S : ComplexManifold.{u}} [Group G.carrier]
  {P E : Type u} [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
  (D : NzLean.ComplexGeometry.AssociatedBundle.Principal S G P E)

open NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Subfibrations.Associated

local notation "B" => 𝓘(ℝ,S.model)
local notation "J" => 𝓘(ℝ,E)
local notation "K" => 𝓘(ℝ,G.model)
local notation "L" => ModelWithCorners.prod B K
local notation "C" => 𝓘(ℂ,G.model)

open NonlinearBKNMorphism.Dolbeault
open NzLean.NonlinearHarmonicMetrics.Lemma54
open ComplexFiberBundle.Geometry.HarmonicMetrics

theorem adClass_relation {s : S.carrier} (p q : FiberPoint D s) (a b : G.model) :
    adClass D p a = adClass D q b ↔ adjointRelation D s (p,a) (q,b) := by
  let _ := principalLieGroup D
  rw [adClass_eq_iff]
  constructor
  · rintro ⟨g,rfl,rfl⟩
    refine ⟨g,rfl,?_⟩
    change a = adjointD G g (localAd G g⁻¹ a)
    rw [localAd_eq_adjointD,← ContinuousLinearMap.comp_apply,← adjointD_mul,
      mul_inv_cancel,adjointD_one]
    rfl
  · rintro ⟨g,hg,h⟩
    refine ⟨g,Subtype.ext hg.symm,?_⟩
    change a = adjointD G g b at h
    rw [h,localAd_eq_adjointD,← ContinuousLinearMap.comp_apply,← adjointD_mul,
      inv_mul_cancel,adjointD_one]
    rfl

/-- The comparison respects the representative at every principal point. -/
def quotientAd (s : S.carrier) : AdjointFiber D s ≃ adFiber D s where
  toFun := Quot.lift (fun x => adClass D x.1 x.2)
    (by rintro ⟨p,a⟩ ⟨q,b⟩ h; exact (adClass_relation D p q a b).mpr h)
  invFun x := Quot.mk (adjointRelation D s)
    (based D s (D.charts s).some,adCoordinates D s x)
  left_inv := by
    intro x
    induction x using Quot.inductionOn with
    | _ r =>
      obtain ⟨q,b⟩ := r
      let p := based D s (D.charts s).some
      apply Quot.sound
      exact (adClass_relation D p q (adEval D p (adClass D q b)) b).mp
        ((adEval D p).symm_apply_apply _)
  right_inv := fun x => (adCoordinates D s).symm_apply_apply x

theorem quotientAd_class {s : S.carrier} (p : FiberPoint D s) (a : G.model) :
    quotientAd D s (Quot.mk (adjointRelation D s) (p,a)) = adClass D p a := rfl

theorem qP_quotient {s : S.carrier} (p : FiberPoint D s) (v : verticalSpace D p.val) :
    qP D p v = quotientAd D s (Quot.mk (adjointRelation D s)
      (p,(fundamentalEquiv D p.val).symm v)) := rfl

end NonlinearBKNMorphism.ClassicalBundles.Principal
