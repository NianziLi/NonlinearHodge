import NonlinearBKNMorphism.Geometry.Correspondence.SimpsonGauges
import NonlinearBKNMorphism.Geometry.Correspondence.GaugeCompatibility

/-!
# Holomorphic changes of Simpson coordinates

The deck element comparing the two sections is the same one that
transports the harmonic forms. The right logarithmic equation in both
frames then yields a holomorphic transition and the Higgs change law.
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

theorem base_change {s t : S} {z : B}
    (hz : z ∈ (chartAt B s).target) (ht : (chartAt B s).symm z ∈ (chartAt B t).source) :
    ContDiffAt ℂ ∞ (transition (E := B) s t) z := by
  have ha : ContMDiffAt IB IB ∞ (chartAt B s).symm z :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt B s).open_target.mem_nhds hz)
  have hb : ContMDiffAt IB IB ∞ (chartAt B t) ((chartAt B s).symm z) :=
    contMDiffOn_chart.contMDiffAt ((chartAt B t).open_source.mem_nhds ht)
  exact contMDiffAt_iff_contDiffAt.mp (hb.comp _ ha)

theorem overlap {s t : S} {z : B} (hz : z ∈ (P.patch s).domain)
    (ht : (chartAt B s).symm z ∈ (P.patch t).baseDomain) :
    let _ := L.analyticAction R.p
    let f := transition (E := B) s t
    ∃ k : B → H, MDifferentiableAt IB IG k z ∧
      (∀ᶠ w in 𝓝 z, ∀ y, (P.patch t).fiber ((P.patch s).place w y) = (k w)⁻¹ • y) ∧
      ∀ v, P.higgs s v z = localAd R.p.G (k z) (P.higgs t (fderiv ℂ f z v) (f z)) := by
  let _ := L.analyticAction R.p
  let _ := K.pathAction
  let _ : LieGroup IG ∞ H := LieGroup.of_le le_top
  let f := transition (E := B) s t
  have hf : ContDiffAt ℂ ∞ f z := base_change ((P.patch s).target hz) ht.1
  obtain ⟨hs,hg,he,_⟩ := P.equations s z hz
  obtain ⟨hu,hb,hd,_⟩ := P.equations t (f z) ht.2
  obtain ⟨γ,hγ,hα⟩ := (R.bundle R.regular).overlap s z (A.lift s) (R.form A s)
    hs t ht.1 (A.lift t) (R.form A t) hu
  let c := L.analyticMonodromy R.p γ
  let k (w : B) := (P.g s w)⁻¹ * c * P.g t (f w)
  have hm := group_overlap R.p.G c (α := R.form A s) (β := R.form A t) hg hb hf hα he hd
  refine ⟨k,hm.1,?_,hm.2⟩
  filter_upwards [hγ,hf.continuousAt.eventually ((P.patch t).isOpen.eventually_mem
    (show f z ∈ (P.patch t).domain from ht.2))] with w hw hwt y
  have heq : (P.patch s).place w y = (P.patch t).place (f w) ((k w)⁻¹ • y) := by
    rw [P.place,P.place]
    have hec : P.g s w • y = c • (P.g t (f w) • ((k w)⁻¹ • y)) := by
      have h : P.g s w * k w = c * P.g t (f w) := by
        dsimp only [k]
        rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
      rw [← mul_smul,← h,mul_smul,smul_inv_smul]
    rw [hec,show A.lift s w = γ • A.lift t (f w) from hw]
    exact congrArg ((D).identity L) (L.bracket_deck R.p γ _ _)
  rw [heq,(P.patch t).fiber_place hwt]

def gauged : GaugedAtlas L where
  patch := P.patch
  compatible s t := by
    let _ := L.analyticAction R.p
    let _ : LieGroup IG ∞ H := LieGroup.of_le le_top
    apply GaugePatch.compatible_of_action (P.patch s) (P.patch t) R.p.G
      (action_holomorphic R)
    intro z hz ht
    obtain ⟨k,hk,he,_⟩ := P.overlap hz ht
    exact ⟨k,hk,he⟩

end SimpsonGauges
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
