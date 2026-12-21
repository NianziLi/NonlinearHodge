import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardLine
import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardArc
import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardEmbedding

/-!
# Holomorphic change between the ambient and unitary line frames

The quotient of the two homogeneous coordinates does not depend on
the homogeneous representative. The normalized representative of a
unitary chart gives a holomorphic formula for that quotient.
-/

noncomputable section
open Filter Topology Set
open scoped Manifold ContDiff
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled.Branch
open Twisted.Dual
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback (Coord)
local notation "J" => 𝓘(ℂ,ℂ)
local notation "J₂" => 𝓘(ℂ,Coord 2)
local notation "V" => ℂ × ℂ

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S]
  (B : Branch S) (s : S)

local notation "uₛ" => B.twist s
local notation "iₛ" => B.index s
local notation "Uₛ" => B.unitary (B.index s) s (B.in_chart s) (B.twist s)

private def frameLift (q : Bool × ℂ) (x : Twisted uₛ) : ℂ × V :=
  let t := Twisted.localFrame uₛ q x
  (t 0,(Uₛ (t 0)).symm (Twisted.Dual.rep q.1 (t 1)))

/-- Ambient coordinate divided by unitary coordinate. -/
def frameRatio (p : Atlas.LineIndex S) (q : Bool × ℂ) (x : Twisted uₛ) : ℂ :=
  B.ratio iₛ s (B.in_chart s) uₛ p q (B.frameLift s q x)

private theorem frameLift_spec {q : Bool × ℂ} {x : Twisted uₛ}
    (hq : x ∈ (Twisted.polarization uₛ).U q) :
    let a := B.frameLift s q x
    a.2 ≠ 0 ∧ Twisted.Dual.point uₛ a.1 (Uₛ a.1 a.2) = x ∧ B.atlas.project iₛ s a.1 a.2 = B.insert s x := by
  let a := B.frameLift s q x
  have hn : a.2 ≠ 0 :=
    (Uₛ a.1).symm.map_ne_zero_iff.mpr (Twisted.Dual.rep_ne _ _)
  have he : Twisted.Dual.point uₛ a.1 (Uₛ a.1 a.2) = x := by
    simp only [a,frameLift,LinearEquiv.apply_symm_apply]
    exact point_frame uₛ q hq
  exact ⟨hn,he,((B.fiber_point iₛ s (B.in_chart s) uₛ rfl a.1 hn).symm.trans
    (congrArg (B.insert s) he))⟩

private theorem smooth_rep (b : Bool) : ContDiff ℂ ∞ (Twisted.Dual.rep b) := by
  cases b
  · exact contDiff_id.prodMk contDiff_const
  · exact contDiff_const.prodMk contDiff_id

private theorem smooth_pair (b : Bool) (G : ℂ × V → V) (hg : ContDiff ℂ ∞ G) :
    ContDiff ℂ ∞ (fun t : Coord 2 => (t 0,G (t 0,Twisted.Dual.rep b (t 1)))) := by
  have hh : ∀ j : Fin 2, ContDiff ℂ ∞ (fun t : Coord 2 => t j) :=
    contDiff_pi.mp contDiff_id
  let g : Coord 2 → ℂ × V := fun t => (t 0,Twisted.Dual.rep b (t 1))
  have hg' : ContDiff ℂ ∞ g := (hh 0).prodMk ((smooth_rep b).comp (hh 1))
  exact (hh 0).prodMk (hg.comp hg')

omit [T2Space S] in
private theorem frameLift_hol {q : Bool × ℂ} {x : Twisted uₛ}
    (hq : x ∈ (Twisted.polarization uₛ).U q) :
    ContMDiffAt J₂ 𝓘(ℂ,ℂ × V) ∞ (B.frameLift s q) x := by
  let F : Coord 2 → ℂ × V := fun t => (t 0,(Uₛ (t 0)).symm (Twisted.Dual.rep q.1 (t 1)))
  have hF : ContDiff ℂ ∞ F :=
    smooth_pair q.1 (fun a => (Uₛ a.1).symm a.2) (B.hol_frame_inv iₛ s (B.in_chart s) uₛ)
  have hl : ContMDiffAt J₂ J₂ ∞ (Twisted.localFrame uₛ q) x :=
    Twisted.chart_smooth uₛ q.1 q.2 hq
  have hm : ContMDiffAt J₂ 𝓘(ℂ,ℂ × V) ∞ F (Twisted.localFrame uₛ q x) :=
    contMDiffAt_iff_contDiffAt.mpr hF.contDiffAt
  change ContMDiffAt J₂ 𝓘(ℂ,ℂ × V) ∞ (F ∘ Twisted.localFrame uₛ q) x
  exact hm.comp x hl

theorem frameRatio_hol {p : Atlas.LineIndex S} {q : Bool × ℂ} {x : Twisted uₛ}
    (hp : B.insert s x ∈ B.atlas.lineDomain p) (hq : x ∈ (Twisted.polarization uₛ).U q) :
    B.frameRatio s p q x ≠ 0 ∧ ContMDiffAt J₂ J ∞ (B.frameRatio s p q) x := by
  obtain ⟨hn,he,ha⟩ := B.frameLift_spec s hq
  have h := B.ratio_hol iₛ s (B.in_chart s) uₛ (p := p) (q := q) hn
    (ha.symm ▸ hp) (he.symm ▸ hq)
  exact ⟨h.1,h.2.contMDiffAt.comp x (B.frameLift_hol s hq)⟩

/-- The frame ratio may be computed on any common lift. -/
theorem frameRatio_eq {p : Atlas.LineIndex S} {q : Bool × ℂ} {x : Twisted uₛ}
    (hp : B.insert s x ∈ B.atlas.lineDomain p) (hq : x ∈ (Twisted.polarization uₛ).U q)
    {z : ℂ} {v : V} (hv : v ≠ 0) (hx : Twisted.Dual.point uₛ z (Uₛ z v) = x) :
    B.frameRatio s p q x = B.ratio iₛ s (B.in_chart s) uₛ p q (z,v) := by
  let a := B.frameLift s q x
  obtain ⟨hn,he,ha⟩ := B.frameLift_spec s hq
  have hy : B.atlas.project iₛ s z v = B.insert s x :=
    ((B.fiber_point iₛ s (B.in_chart s) uₛ rfl z hv).symm.trans
      (congrArg (B.insert s) hx))
  have hn' : coeff uₛ q a.1 (Uₛ a.1 a.2) ≠ 0 :=
    coeff_ne uₛ q _ _ ((Uₛ a.1).map_ne_zero_iff.mpr hn) (he.symm ▸ hq)
  have hv' : coeff uₛ q z (Uₛ z v) ≠ 0 :=
    coeff_ne uₛ q _ _ ((Uₛ z).map_ne_zero_iff.mpr hv) (hx.symm ▸ hq)
  apply (div_eq_div_iff hn' hv').mpr
  have rel := (B.polarizing_coefficients iₛ s (B.in_chart s) uₛ rfl a.1 z hn hv
    (coeff uₛ q z (Uₛ z v)) (coeff uₛ q a.1 (Uₛ a.1 a.2)) (p := q) (he.symm ▸ hq)).mpr
    ⟨ha.trans hy.symm, mul_comm _ _⟩
  exact ((B.atlas.lineRelated_iff (B.in_chart s) (B.in_chart s) hn hv
    (p := p) (ha.symm ▸ hp) _ _).mp rel).2

/-- The two systems of transition functions act on opposite sides. -/
theorem frameRatio_change {p p' : Atlas.LineIndex S} {q q' : Bool × ℂ} {x : Twisted uₛ}
    (hp : B.insert s x ∈ B.atlas.lineDomain p) (hp' : B.insert s x ∈ B.atlas.lineDomain p')
    (hq : x ∈ (Twisted.polarization uₛ).U q) (hq' : x ∈ (Twisted.polarization uₛ).U q') :
    B.frameRatio s p' q' x * (Twisted.polarization uₛ).τ q q' x =
      B.atlas.lineFactor p p' (B.insert s x) * B.frameRatio s p q x := by
  let a := B.frameLift s q x
  obtain ⟨hn,he,ha⟩ := B.frameLift_spec s hq
  have h₁ := B.atlas.lineCoeff_change (B.in_chart s) hn (p := p) (q := p')
    (z := a.1) (ha.symm ▸ hp) (ha.symm ▸ hp')
  have h₂ := coeff_change uₛ q q' a.1 (Uₛ a.1 a.2)
    ((Uₛ a.1).map_ne_zero_iff.mpr hn) (he.symm ▸ hq) (he.symm ▸ hq')
  have hne := (Twisted.polarization uₛ).nonzero q q' x hq hq'
  change Twisted.Dual.point uₛ a.1 (Uₛ a.1 a.2) = x at he
  change B.atlas.project iₛ s a.1 a.2 = B.insert s x at ha
  rw [ha] at h₁
  rw [he] at h₂
  rw [B.frameRatio_eq s hp' hq' hn he,B.frameRatio_eq s hp hq hn he]
  change (B.atlas.lineCoeff p' iₛ s a.1 a.2 / coeff uₛ q' a.1 (Uₛ a.1 a.2)) * _ =
    _ * (B.atlas.lineCoeff p iₛ s a.1 a.2 / coeff uₛ q a.1 (Uₛ a.1 a.2))
  rw [h₁,h₂,mul_comm ((Twisted.polarization uₛ).τ q q' x),div_mul_eq_mul_div,
    mul_div_mul_right _ _ hne,mul_div_assoc]

end NonlinearBKNMorphism.Polarized.Jumping.Ruled.Branch
