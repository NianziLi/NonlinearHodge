import NonlinearBKNMorphism.Geometry.Correspondence.SimpsonCoordinates

/-!
# Realization on the path-class quotient

Here the graph and tensor are compared to the operators of the
first paper at every point of every chosen flat section.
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
open NzLean.DifferentialGeometry.Lemma232 (algebraBracket)
open NzLean.NonlinearHarmonicMetrics.Lemma54 (unitProduct)
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (transition)
set_option maxSynthPendingDepth 6

variable {R : Reduction L} {A : Sheets K}

local notation "M" => R.p.G.model
local notation "H" => R.p.G.carrier
local notation "IG" => 𝓘(ℂ,R.p.G.model)
local notation "IB" => 𝓘(ℂ,B)
local notation "IY" => 𝓘(ℂ,V)

namespace SimpsonGauges

open SimpsonRealization.GaugeFrame
variable (P : SimpsonGauges R A)
local notation "Z" => P.gauged.total
local notation "IZ" => 𝓘(ℂ,P.gauged.total.model)
local notation "o₀" => HiggsGerms.center K

variable [Nonempty L.Y.carrier]

local notation "A₀" => HiggsGerms.Realized.atlas A
local notation "Γ₀" => HiggsGerms.Operator.fields (R.bundle R.regular) (R.form A)
local notation "Φ₀" => HiggsGerms.Operator.theta (R.bundle R.regular) (R.form A)

theorem theta_pointAt (s : S) (y : Y) (v : B) :
    P.object.theta (P.pointAt s y) v = (0,Φ₀ s v y) := by
  let x := P.pointAt s y
  change (0,P.tensor.field (P.gauged.project x) (o₀ (P.gauged.project x))
    (P.gauged.label x) v) = _
  rw [show P.gauged.project x = _ from P.project_pointAt s y,
    show P.gauged.label x = _ from P.label_pointAt s y,P.tensor_center]
  rfl

def frameAt (s : S) (y : Y) :
    SimpsonRealization.Frame A₀ L P.object P.gauged.identify Γ₀ Φ₀ s y (P.pointAt s y) := by
  let _ := L.analyticAction R.p
  let _ : LieGroup IG ∞ H := LieGroup.of_le le_top
  have hy := holomorphic_action_charts R.p.G L.Y (L.analyticHolomorphic R.p)
  have h₀ := P.normalized s
  have hg := (P.equations s _ (P.mem s)).2.1
  refine {
    inv := backward R.p.G L.Y (P.g s) y
    D := derivative R.p.G L.Y (P.g s) y (o₀ s)
    centered := ?_
    dinv := ?_
    continuous := P.flat_continuous s y
    direct := ?_
    inverse := ?_
    vertical := ?_
    graph := ?_
    theta := ?_ }
  · change backward R.p.G L.Y (P.g s) y
      (chartAt (Z).model (P.pointAt s y) (P.pointAt s y)) = _
    rw [P.center_pointAt]
    exact backward_center R.p.G L.Y (P.g s) y h₀
  · change HasFDerivAt (backward R.p.G L.Y (P.g s) y)
      (derivative R.p.G L.Y (P.g s) y (o₀ s)).symm.toContinuousLinearMap
      (chartAt (Z).model (P.pointAt s y) (P.pointAt s y))
    rw [P.center_pointAt]
    exact dinv R.p.G L.Y (P.g s) y h₀ hy hg
  · exact (hasDeriv R.p.G L.Y (P.g s) y h₀ hy hg).congr_of_eventuallyEq (P.in_gauge s y)
  · change ∀ᶠ z in 𝓝 (chartAt (Z).model (P.pointAt s y) (P.pointAt s y)),
      P.flat s y (backward R.p.G L.Y (P.g s) y z) =
        (chartAt (Z).model (P.pointAt s y)).symm z
    rw [P.center_pointAt]
    exact P.out_of_gauge s y
  · intro u
    change derivative R.p.G L.Y (P.g s) y (o₀ s) (0,Complex.I • u) =
      Complex.I • derivative R.p.G L.Y (P.g s) y (o₀ s) (0,u)
    rw [vertical,vertical]
    exact Prod.ext (smul_zero _).symm rfl
  · intro v
    have he := graph R.p.G L.Y (P.g s) y h₀ v
    dsimp only at he
    rw [(P.equations s _ (P.mem s)).2.2.1 v] at he
    have hΓ : Γ₀ s v y =
        actionField R.p.G L.Y (-form01 (R.form A s) (o₀ s) v) y := by
      change actionField R.p.G L.Y (-form01 (R.form A s) (o₀ s + 0) v) y = _
      rw [add_zero]
    rw [hΓ]
    exact he
  · intro v
    exact (P.theta_pointAt s y v).trans (vertical R.p.G L.Y (P.g s) y (o₀ s) _).symm

def realization : SimpsonRealization.Realization A₀ L Γ₀ Φ₀ where
  obj := P.object
  e := P.gauged.identify
  «over» _ := rfl
  cover t := ⟨_,_,(R.bundle R.regular).fiber_eq A t⟩
  frame s y x hx := by
    have he : x = P.pointAt s y := hx.trans (P.pointAt_eq s y).symm
    clear hx
    subst x
    exact P.frameAt s y

theorem realizable (A : Sheets K) (R : Reduction L) :
    Nonempty (SimpsonRealization.Realization (HiggsGerms.Realized.atlas A) L
      ((R.bundle R.regular).fields (R.form A)) ((R.bundle R.regular).theta (R.form A))) :=
  ⟨(solution R A).realization⟩

end SimpsonGauges
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
