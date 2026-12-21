import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledLineFactors
import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledProjectiveHolomorphic

/-!
# Holomorphicity of the hyperplane line changes

A fixed lattice shift works near each lifted vector. With this fixed
shift the denominator is one component of a holomorphic matrix-vector
product. This controls both covering coordinates and ordinary charts.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled

open Filter Set Topology Examples
open scoped Manifold ContDiff NonlinearBKNMorphism.Examples.Square

local notation "F" => (ℂ × ℂ)
local notation "M" => ((ℂ × ℂ) × ℂ)
local notation "J" => 𝓘(ℂ,ℂ)
local notation "B" => (ModelWithCorners.prod J J)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

namespace Atlas
variable (A : Atlas S)

local notation "K" => (ModelWithCorners.prod B 𝓘(ℂ,F))
set_option maxHeartbeats 850000

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
private theorem lineShift_local {p : LineIndex S} {z : ℂ}
    (hz : Square.π z ∈ (Square.chart p.1.2).source) :
    ∀ᶠ w in 𝓝 z, lineShift p w = lineShift p z := by
  obtain ⟨c,hc⟩ := Square.chart_translation p.1.2 z hz
  filter_upwards [hc] with w hw
  change Square.chart p.1.2 (Square.π w) = w + c at hw
  have he : Square.chart p.1.2 (Square.π z) = z + c := hc.self_of_nhds
  rw [lineShift,lineShift,hw,he,add_sub_cancel_left,add_sub_cancel_left]

private theorem change_apply_hol {i j s : S} (hi : s ∈ A.U i) (hj : s ∈ A.U j)
    {c : ℂ} (hc : c ∈ Square.lattice) (z : ℂ) (v : F) :
    ContMDiffAt K 𝓘(ℂ,F) ∞
      (fun a : (S × ℂ) × F => A.change i j c a.1.1 a.1.2 a.2) ((s,z),v) := by
  let p := ((s,z),v)
  have h₁ : ContMDiffAt K B ∞ Prod.fst p := contMDiffAt_fst
  have h₂ : ContMDiffAt K 𝓘(ℂ,F) ∞ Prod.snd p := contMDiffAt_snd
  have he (w : F) : ContMDiffAt K 𝓘(ℂ,F) ∞
      (fun a : (S × ℂ) × F => A.change i j c a.1.1 a.1.2 w) p :=
    (A.hol i j s hi hj c hc z w).comp p h₁
  have ha := ((ContinuousLinearMap.fst ℂ ℂ ℂ).contDiff.contDiffAt.comp_contMDiffAt h₂)
  have hb := ((ContinuousLinearMap.snd ℂ ℂ ℂ).contDiff.contDiffAt.comp_contMDiffAt h₂)
  apply ((ha.smul (he (1,0))).add (hb.smul (he (0,1)))).congr_of_eventuallyEq
  refine Filter.Eventually.of_forall fun a => ?_
  change _ = a.2.1 • A.change i j c a.1.1 a.1.2 (1,0) +
    a.2.2 • A.change i j c a.1.1 a.1.2 (0,1)
  rw [← map_smul,← map_smul,← map_add]
  simp

theorem lineCoeff_hol {i s : S} (hi : s ∈ A.U i) {z : ℂ} {v : F} (hv : v ≠ 0)
    {p : LineIndex S} (hp : A.project i s z v ∈ A.lineDomain p) :
    ContMDiffAt K J ∞ (fun a : (S × ℂ) × F => A.lineCoeff p i a.1.1 a.1.2 a.2) ((s,z),v) := by
  let c := lineShift p z
  have hc := A.lineShift_mem hp
  have ht : Square.π z ∈ (Square.chart p.1.2).source := hp.1.2
  have hj : s ∈ A.U p.1.1 := hp.1.1
  have hd : den p.2 (A.change i p.1.1 c s z v) ≠ 0 := by
    intro h
    exact A.lineCoeff_ne hi hv hp (by rw [lineCoeff,h,div_zero])
  have hZ : ContMDiffAt K J ∞ (fun a : (S × ℂ) × F => a.1.2) ((s,z),v) :=
    (show ContMDiffAt K B ∞ Prod.fst ((s,z),v) from contMDiffAt_fst).snd
  have hN := (Factors.theta_hol c).contDiffAt.comp_contMDiffAt hZ
  have hD : ContDiff ℂ ∞ (den p.2) := by cases p.2 <;> unfold den <;> fun_prop
  have h₁ := hD.contDiffAt.comp_contMDiffAt (A.change_apply_hol hi hj hc z v)
  apply (hN.div₀ h₁ hd).congr_of_eventuallyEq
  filter_upwards [hZ.continuousAt.eventually (lineShift_local (p := p) ht)] with a ha
  simp only [lineCoeff,ha,Pi.div_apply,Function.comp_apply]
  rfl

variable [IsManifold J ∞ S]

theorem lineSection_hol {p : LineIndex S} {y : A.Projective}
    (hp : y ∈ A.lineDomain p) :
    ContMDiffAt 𝓘(ℂ,M) K ∞
      (fun t => (((A.proj t).1, A.lineBase p t), A.lineColumn p t)) y := by
  let s := (A.proj y).1
  let e := A.localChart p.1.1 s p.1.2 p.2
  have hy : y ∈ e.source := ⟨hp.1,⟨mem_chart_source _ _,hp.1.2⟩,hp.2⟩
  have hd : ContMDiffAt 𝓘(ℂ,M) 𝓘(ℂ,M) ∞ e y :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (A.chart_mem p.1.1 s p.1.2 p.2)) hy
  have hf : ContDiffAt ℂ ∞ (fun t : M => t.1.1) (e y) := contDiffAt_fst.comp _ contDiffAt_fst
  have hg : ContDiffAt ℂ ∞ (fun t : M => t.1.2) (e y) := contDiffAt_snd.comp _ contDiffAt_fst
  have hc : ContDiffAt ℂ ∞ (fun t : M => col p.2 t.2) (e y) := by
    cases p.2 <;> unfold col <;> fun_prop
  have hs : ContMDiffAt J J ∞ (chartAt ℂ s).symm ((e y).1.1) :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt ℂ s).open_target.mem_nhds
      ((chartAt ℂ s).map_source (mem_chart_source _ _)))
  have h := hs.comp y (hf.comp_contMDiffAt hd)
  apply ((h.prodMk (hg.comp_contMDiffAt hd)).prodMk
    (hc.comp_contMDiffAt hd)).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem hy] with t ht
  exact congrArg (fun r => ((r,A.lineBase p t),A.lineColumn p t))
    ((chartAt ℂ s).left_inv ht.2.1.1).symm

theorem lineFactor_hol (p q : LineIndex S) {y : A.Projective}
    (hp : y ∈ A.lineDomain p) (hq : y ∈ A.lineDomain q) :
    ContMDiffAt 𝓘(ℂ,M) J ∞ (A.lineFactor p q) y := by
  have h : A.project p.1.1 (A.proj y).1 (A.lineBase p y) (A.lineColumn p y) ∈ A.lineDomain q :=
    by rwa [A.project_lineColumn p hp]
  exact (A.lineCoeff_hol hp.1.1 (A.lineColumn_ne p y) h).comp y (A.lineSection_hol hp)

end Atlas
end NonlinearBKNMorphism.Polarized.Jumping.Ruled

