import NonlinearBKNMorphism.Geometry.Correspondence.SimpsonOverlap
import NonlinearBKNMorphism.Geometry.Correspondence.GaugedTensor
import NonlinearBKNMorphism.Geometry.AssociatedBundles.ActionChartTransport
import NonlinearBKNMorphism.Geometry.AssociatedBundles.ActionChartField

/-!
# The holomorphic tensor of the harmonic path suspension

On every product chart, the coefficient is the signed action of the
conjugated (1,0)-part. Its change of gauge gives a global tensor. The
mixed and pure Simpson equations give holomorphicity and commutation.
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

namespace SimpsonGauges

variable (P : SimpsonGauges R A)

theorem inverse_input (s : S) (z : B) (hz : z ∈ (chartAt B s).target) (b : B) :
    fderiv ℂ (transition (E := B) s ((chartAt B s).symm z)) z b =
      mfderiv IB IB (chartAt B s).symm z b := by
  let t := (chartAt B s).symm z
  have hs := (mdifferentiable_chart (I := IB) s).mdifferentiableAt_symm hz
  have ht := (mdifferentiable_chart (I := IB) t).mdifferentiableAt (mem_chart_source _ _)
  have he := mfderiv_comp_apply z ht hs b
  rw [mfderiv_eq_fderiv] at he
  exact he.trans (DFunLike.congr_fun (mfderiv_extChartAt_self (I := IB) (x := t)) _)

theorem centered_change (s : S) (z : B) (hz : z ∈ (P.patch s).domain) :
    let _ := L.analyticAction R.p
    let t := (chartAt B s).symm z
    ∃ k : H, P.gauged.change s t z = (fun y : Y => k⁻¹ • y) ∧
      ∀ v, P.higgs s v z = localAd R.p.G k
        (P.higgs t (mfderiv IB IB (chartAt B s).symm z v) (HiggsGerms.center K t)) := by
  let _ := L.analyticAction R.p
  let t := (chartAt B s).symm z
  obtain ⟨k,_,hk,hθ⟩ := P.overlap hz (P.patch t).baseCenter
  refine ⟨k z,funext hk.self_of_nhds,fun v => ?_⟩
  rw [← inverse_input s z ((P.patch s).target hz)]
  exact hθ v

def tensor : P.gauged.Tensor := by
  let _ := L.analyticAction R.p
  let _ : LieGroup IG ∞ H := LieGroup.of_le le_top
  refine {
    field := fun s z y => ActionChartField.linearField R.p.G L.Y
      (P.g s z)⁻¹ (R.form A s z) y
    regular := ?_
    glue := ?_ }
  · intro s z hz y
    obtain ⟨k,hk,_⟩ := P.centered_change s z hz
    rw [hk]
    exact ActionChartField.left_diff R.p.G L.Y (action_holomorphic R) k⁻¹ y
  · intro s z hz y b t k
    obtain ⟨u,he,h⟩ := P.centered_change s z hz
    change mfderiv IY IY k y (actionField R.p.G L.Y (P.higgs s b z) y) =
      actionField R.p.G L.Y (P.higgs t (mfderiv IB IB (chartAt B s).symm z b)
        (HiggsGerms.center K t)) (k y)
    rw [h b,show k = _ from he]
    exact ActionChartField.pushforward_inv R.p.G L.Y (action_holomorphic R) u _ y

theorem tensor_holomorphic : P.tensor.Holomorphic := by
  let _ := L.analyticAction R.p
  intro s y b
  exact ActionChartField.differentiable R.p.G L.Y y (P.higgs s b)
    (action_holomorphic R) (q := (HiggsGerms.center K s, chartAt V y y))
    ((chartAt V y).map_source (mem_chart_source _ _)) (P.holomorphic s b)

theorem tensor_commutes : P.tensor.Commuting := by
  let _ := L.analyticAction R.p
  let _ : LieGroup IG ∞ H := LieGroup.of_le le_top
  intro s y b c
  exact ActionChartField.bracket_zero R.p.G L.Y y (P.higgs s b) (P.higgs s c)
    (action_holomorphic R) (q := (HiggsGerms.center K s,chartAt V y y))
    ((chartAt V y).map_source (mem_chart_source _ _))
    (P.holomorphic s b) (P.holomorphic s c) (P.commute s b c)

def object [Nonempty L.Y.carrier] : HiggsMorphisms.Object K.S :=
  P.tensor.object P.tensor_holomorphic P.tensor_commutes

theorem tensor_center (s : S) (y : Y) (v : B) :
    P.tensor.field s (HiggsGerms.center K s) y v =
      (R.bundle R.regular).theta (R.form A) s v y := by
  let _ := L.analyticAction R.p
  change actionField R.p.G L.Y (P.higgs s v (HiggsGerms.center K s)) y =
    actionField R.p.G L.Y (form10 (R.form A s) (HiggsGerms.center K s + 0) v) y
  rw [P.center_higgs,add_zero]

end SimpsonGauges
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
