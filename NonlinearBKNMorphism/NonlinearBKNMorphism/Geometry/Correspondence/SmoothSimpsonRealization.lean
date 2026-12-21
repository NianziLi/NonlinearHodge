import NonlinearBKNMorphism.Geometry.Correspondence.SimpsonDisplacement
import NonlinearBKNMorphism.Geometry.Correspondence.SimpsonSmoothAtlas
import NonlinearBKNMorphism.Geometry.Correspondence.SuspensionFunctor

/-!
# The geometric realization of the Cartan splitting

The identity on path classes is a real diffeomorphism. Its differential
maps the complex structure and the Higgs tensor used by the degree
criterion to the tensors of the holomorphic Simpson object.
-/

noncomputable section
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open Filter Set

namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000

variable {K : KahlerBase.{0}} {L : ReductiveOfKahlerType K}

local notation "S" => ComplexManifold.carrier (KahlerBase.S K)
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "X" => CoverAtlas.Space (atlas K) L

open ComplexFiberBundle.Geometry.HarmonicMetrics HiggsGerms
open NonlinearBKNMorphism.Dolbeault
open MatrixMetric NzLean.ComplexGeometry.AssociatedBundle
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
attribute [local instance] structureAction tensorAction realModel realTower realManifold
attribute [local instance] ReductiveGroup.MatrixModel.topology ReductiveGroup.MatrixModel.atlas
set_option maxSynthPendingDepth 6

variable {R : HiggsGerms.Reduction L} {A : Sheets K}
    [Nonempty L.Y.carrier]
    {m : MatrixMetric L} {r : m.SmoothReduction}

namespace SimpsonGauges
variable (P : SimpsonGauges R A)
local notation "o₀" => HiggsGerms.center K
local notation "Γ₀" => HiggsGerms.Operator.fields (R.bundle R.regular) (R.form A)
local notation "Φ₀" => HiggsGerms.Operator.theta (R.bundle R.regular) (R.form A)

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IZ" => 𝓘(ℝ,P.gauged.total.model)

theorem param_velocity (s : S) (y : Y) (z : B × V) :
    mfderiv IX IX (P.flatParam s y) (o₀ s,chartAt V y y) z =
      flatVelocity L ((P.patch s).path (o₀ s)) y z :=
  P.flatParam_derivative s y z.1 z.2

theorem velocity_surjective (s : S) (y : Y) :
    Function.Surjective (flatVelocity L ((P.patch s).path (o₀ s)) y) := by
  intro v
  obtain ⟨z,hz⟩ := ((P.flatParam_localDiffeomorph s y).mfderivToContinuousLinearEquiv
    (by simp)).surjective v
  exact ⟨z,(P.param_velocity s y z).symm.trans hz⟩

theorem complex_velocity (s : S) (y : Y) (z : B × V) :
    mfderiv IX IZ P.toComplex (P.flatPoint s y) (flatVelocity L ((P.patch s).path (o₀ s)) y z) =
      (P.frameAt s y).D z := by
  let _ := L.analyticAction R.p
  rw [← P.param_velocity]
  exact P.toComplex_derivative s y z

theorem complex_structure (h : r.Aligned R) (x : X) (u : B × V) :
    mfderiv IX IZ P.toComplex x ((inducedJ (monodromyBundle L) r.connection).J x u) =
      Complex.I • (show P.gauged.total.model from mfderiv IX IZ P.toComplex x u) := by
  obtain ⟨s,y,rfl⟩ := P.flatPoint_surjective x
  obtain ⟨z,rfl⟩ := P.velocity_surjective s y u
  let α := displacement R A s y
  have hd : (inducedJ (monodromyBundle L) r.connection).J (P.flatPoint s y)
      (flatVelocity L ((P.patch s).path (o₀ s)) y z) =
        flatVelocity L ((P.patch s).path (o₀ s)) y (dolbeaultGraphComplexStructure (fun v => Γ₀ s v y) z) := by
    have hΓ : (fun v => -coeff01 (α v) (α (Complex.I • v))) = fun v => Γ₀ s v y :=
      funext (bar_displacement (R := R) (A := A) s y)
    rw [← hΓ]
    exact r.inducedJ_flat ((P.patch s).path (o₀ s)) y α (P.flat_lift h s y) z
  rw [hd,P.complex_velocity,P.complex_velocity]
  let F := P.frameAt s y
  exact maps_dolbeaultGraphComplexStructure F.D.toContinuousLinearMap
    (fun v => Γ₀ s v y) F.vertical F.graph z

theorem complex_field (hr : r.Harmonic) (h : r.Aligned R) (x : X) (v : B) :
    mfderiv IX IZ P.toComplex x
        ((realHiggs (monodromyBundle L) (r.splitting hr).θ).theta x v).val =
      P.object.theta (P.toComplex x) v := by
  obtain ⟨s,y,rfl⟩ := P.flatPoint_surjective x
  have hd : ((realHiggs (monodromyBundle L) (r.splitting hr).θ).theta (P.flatPoint s y) v).val =
      flatVelocity L ((P.patch s).path (o₀ s)) y (0,Φ₀ s v y) := by
    rw [← higgs_displacement (R := R) (A := A) s y v]
    exact r.realHiggs_flat hr ((P.patch s).path (o₀ s)) y (displacement R A s y) (P.flat_lift h s y) v
  rw [hd,P.complex_velocity,P.toComplex_flatPoint]
  exact ((P.frameAt s y).theta v).symm

def smoothRealization (hr : r.Harmonic) (h : r.Aligned R) :
    Realization (r.splitting hr).reduction where
  obj := P.object
  e := P.toComplex
  projects _ := rfl
  regular := P.toComplex_smooth.mdifferentiable (by simp)
  inverse := P.fromComplex_smooth.mdifferentiable (by simp)
  complex := P.complex_structure h
  field := P.complex_field hr h

end SimpsonGauges
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
