import NonlinearBKNMorphism.Geometry.Correspondence.AlignedReductions
import NonlinearBKNMorphism.Geometry.Correspondence.SheetCoefficientLift
import NonlinearBKNMorphism.Geometry.Correspondence.FlatSplittingCoordinates
import NonlinearBKNMorphism.Geometry.Correspondence.SimpsonRealized

/-!
# The two parts of the displacement on a flat sheet

The connection is the flat lift minus the action of the self-adjoint form.
Its antilinear part gives the Dolbeault graph with the opposite sign.
Its complex-linear part is the Higgs tensor.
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
open MatrixMetric ReductiveGroup NzLean.ComplexGeometry.AssociatedBundle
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

variable (R A) in
def displacement (s : S) (y : Y) : B →L[ℝ] V :=
  ((fieldMap (L := L) R.p y).restrictScalars ℝ).comp (R.form A s (o₀ s))

omit [Nonempty L.Y.carrier] in
theorem bar_displacement (s : S) (y : Y) (v : B) :
    let α := displacement R A s y
    (-coeff01 (α v) (α (Complex.I • v))) = Γ₀ s v y := by
  let _ := L.analyticAction R.p
  let f := fieldMap (L := L) R.p y
  let a := R.form A s
  change -coeff01 (f (a (o₀ s) v)) (f (a (o₀ s) (Complex.I • v))) =
    f (-form01 a (o₀ s + 0) v)
  rw [add_zero,form01,coeff01,coeff01,map_neg f,map_smul f,map_add f,map_smul f]

omit [Nonempty L.Y.carrier] in
theorem higgs_displacement (s : S) (y : Y) (v : B) :
    let α := displacement R A s y
    coeff10 (α v) (α (Complex.I • v)) = Φ₀ s v y := by
  let _ := L.analyticAction R.p
  let f := fieldMap (L := L) R.p y
  let a := R.form A s
  change coeff10 (f (a (o₀ s) v)) (f (a (o₀ s) (Complex.I • v))) =
    f (form10 a (o₀ s + 0) v)
  rw [add_zero,form10,coeff10,coeff10,map_smul f,map_sub f,map_smul f]

theorem flat_lift (h : r.Aligned R) (s : S) (y : Y) (v : B) :
    let p := (P.patch s).path (o₀ s)
    r.connection.lift ((atlas K).point L p y) v =
      ((v,0) : B × V) - fiberVelocity L p y (displacement R A s y v) := by
  let _ := L.analyticAction R.p
  let τ := (P.patch s).path
  have hc : ContinuousAt τ (o₀ s) :=
    (continuous_fromPaths K).continuousAt.comp (f := A.lift s) (A.germ s).self_of_nhds.1
  have ht : ∀ᶠ z in 𝓝 (o₀ s), endpoint (τ z) = (chartAt B s).symm z :=
    (A.germ s).mono fun _ hz => hz.2
  obtain ⟨g,hg,he,hd⟩ := h s _ _ _ (P.equations s _ (P.mem s)).1
  refine (r.lift_coefficient s τ hc ht g hg he v y).trans ?_
  let p := τ (o₀ s)
  let f := fieldMap (L := L) R.p y
  change ((v,0) : B × V) + fiberVelocity L p y
    (fundamental L.G.Points (ambient L) V y (m.coefficient g (o₀ s) v)) = _
  rw [sub_eq_add_neg,← map_neg]
  refine congrArg (fun a => ((v,0) : B × V) + fiberVelocity L p y a) ?_
  exact (fundamental_actionField (L := L) R.p y _).trans
    ((congrArg f (hd v)).trans (map_neg f _))

end SimpsonGauges
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
