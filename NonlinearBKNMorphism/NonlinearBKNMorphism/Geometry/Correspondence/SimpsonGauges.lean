import NonlinearBKNMorphism.Geometry.Correspondence.SimpsonFrame
import NonlinearBKNMorphism.Geometry.Correspondence.GroupOverlap
import NonlinearBKNMorphism.Geometry.Correspondence.GaugePatch

/-!
# Normalized holomorphic frames for a harmonic family

Use exactly the lifts and the harmonic coefficients chosen by the
operator functor. The frames are normalized in the original flat
trivializations at each base point.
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
local notation "D" => atlas K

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

structure SimpsonGauges (R : Reduction L) (A : Sheets K) where
  g : S → B → R.p.G.carrier
  domain : S → Set B
  isOpen : ∀ s, IsOpen (domain s)
  mem : ∀ s, HiggsGerms.center K s ∈ domain s
  normalized : ∀ s, g s (HiggsGerms.center K s) = 1
  equations : ∀ s z, z ∈ domain s →
    R.represents s z (A.lift s) (R.form A s) ∧
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,R.p.G.model) ∞ (g s) z ∧
    (∀ v, barD (fun w => chartAt R.p.G.model 1 (g s w * (g s z)⁻¹)) z v =
      form01 (R.form A s) z v) ∧
    (∀ v, DifferentiableAt ℂ (fun w => localAd R.p.G (g s w)⁻¹ (form10 (R.form A s) w v)) z) ∧
    ∀ u v, algebraBracket (unitProduct R.p.G)
      (localAd R.p.G (g s z)⁻¹ (form10 (R.form A s) z u))
      (localAd R.p.G (g s z)⁻¹ (form10 (R.form A s) z v)) = 0

namespace SimpsonGauges

theorem exists_gauges (R : Reduction L) (A : Sheets K) : Nonempty (SimpsonGauges R A) := by
  have h (s : S) : R.represents s (HiggsGerms.center K s) (A.lift s) (R.form A s) :=
    ⟨in_chart K s,A.germ s,R.localFrame A s,R.is_frame A s,rfl⟩
  choose g U ho hc hn he using fun s => R.solved_of_represents (h s)
  exact ⟨g,U,ho,hc,hn,he⟩

def solution (R : Reduction L) (A : Sheets K) : SimpsonGauges R A :=
  Classical.choice (exists_gauges R A)

variable (P : SimpsonGauges R A)

def higgs (s : S) (v z : B) : M :=
  localAd R.p.G (P.g s z)⁻¹ (form10 (R.form A s) z v)

theorem center_higgs (s : S) (v : B) :
    P.higgs s v (HiggsGerms.center K s) = form10 (R.form A s) (HiggsGerms.center K s) v := by
  rw [higgs,P.normalized,inv_one,localAd_eq_adjointD,adjointD_one]
  rfl

theorem holomorphic (s : S) (v : B) :
    DifferentiableAt ℂ (P.higgs s v) (HiggsGerms.center K s) :=
  (P.equations s _ (P.mem s)).2.2.2.1 v

theorem commute (s : S) (u v : B) :
    algebraBracket (unitProduct R.p.G) (P.higgs s u (HiggsGerms.center K s))
      (P.higgs s v (HiggsGerms.center K s)) = 0 :=
  (P.equations s _ (P.mem s)).2.2.2.2 u v

theorem action_holomorphic (r : Reduction L) :
    let _ := L.analyticAction r.p
    MDifferentiable (ModelWithCorners.prod 𝓘(ℂ,r.p.G.model) IY) IY
      (fun z : r.p.G.carrier × Y => z.1 • z.2) := by
  let _ := L.analyticAction r.p
  exact mdifferentiable_action r.p.G L.Y (L.analyticHolomorphic r.p)

def patch (s : S) : GaugePatch L s := by
  let _ := L.analyticAction R.p
  have hc := (action_holomorphic R).continuous
  refine {
    domain := P.domain s
    isOpen := P.isOpen s
    center := P.mem s
    target := fun z hz => (P.equations s z hz).1.1
    path := fun z => K.toPaths.symm (A.lift s z)
    lift := fun z hz => (P.equations s z hz).1.2.1.self_of_nhds.2
    regular := ?_
    gauge := fun z => {
      toFun := fun y => P.g s z • y
      invFun := fun y => (P.g s z)⁻¹ • y
      left_inv := fun y => inv_smul_smul _ y
      right_inv := fun y => smul_inv_smul _ y }
    forward := ?_
    backward := ?_ }
  · intro z hz
    exact ((continuous_fromPaths K).continuousAt.comp (f := A.lift s)
      (P.equations s z hz).1.2.1.self_of_nhds.1).continuousWithinAt
  · intro t ht
    have hg : ContinuousAt (fun w : B × Y => P.g s w.1) t :=
      (P.equations s _ ht).2.1.continuousAt.comp continuousAt_fst
    exact hc.continuousAt.comp (f := fun w : B × Y => (P.g s w.1,w.2))
      (hg.prodMk continuousAt_snd)
  · intro t ht
    have hg : ContinuousAt (fun w : B × Y => P.g s w.1) t :=
      (P.equations s _ ht).2.1.continuousAt.comp continuousAt_fst
    exact hc.continuousAt.comp (f := fun w : B × Y => ((P.g s w.1)⁻¹,w.2))
      (hg.inv.prodMk continuousAt_snd)

theorem place (s : S) (z : B) (y : Y) :
    let _ := L.analyticAction R.p
    (P.patch s).place z y =
      (D).identity L (L.bracket (K.toPaths.symm (A.lift s z)) (P.g s z • y)) := by
  intro _
  rfl

theorem place_center (s : S) (y : Y) :
    (P.patch s).place (HiggsGerms.center K s) y =
      (D).identity L (L.bracket (K.toPaths.symm (A.lift s (HiggsGerms.center K s))) y) := by
  let _ := L.analyticAction R.p
  rw [P.place,P.normalized,one_smul]

end SimpsonGauges
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
