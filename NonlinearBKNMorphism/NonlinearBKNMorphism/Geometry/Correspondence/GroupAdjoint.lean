import NonlinearBKNMorphism.Geometry.HarmonicMetrics.LocalReductionCoefficients
import NonlinearBKNMorphism.Geometry.HiggsBundles.PrincipalHiggsAction

/-!
# The adjoint action in centered and uncentered coordinates

Changing the origin in the unit chart leaves the differential of
conjugation unchanged.
-/

noncomputable section
namespace NonlinearBKNMorphism.Dolbeault

open NonlinearHodge.PaperGeometry
open NzLean.Algebra.RealFormDifferentialExtension
open NzLean.NonlinearHarmonicMetrics.Lemma54
open ComplexFiberBundle.Geometry.HarmonicMetrics

universe u

theorem localAd_eq_adjointD (G : ComplexManifold.{u}) [Group G.carrier] (c : G.carrier) :
    localAd G c = adjointD G c := by
  let a := unitCoord G.model G.carrier
  let f := coordMap G.model G.model (conjugateBy c)
  change fderiv ℂ f a = fderiv ℂ (fun z => f (z + a) - a) 0
  rw [fderiv_sub_const,fderiv_comp_add_right,zero_add]

end NonlinearBKNMorphism.Dolbeault
