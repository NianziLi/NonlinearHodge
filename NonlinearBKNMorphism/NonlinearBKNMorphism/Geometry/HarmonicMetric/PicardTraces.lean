import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardArc
import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledProjectiveParams

/-!
# The two holomorphic charts in the modified family

In the flat frames, the basis degenerates on approaching the branch.
In the atlas of the total space these parametrizations are regular.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Classical

namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled.Branch
open Twisted (traceP traceQ)
local notation "J" => 𝓘(ℂ,ℂ)
local notation "M" => ((ℂ × ℂ) × ℂ)
local notation "K" => 𝓘(ℂ,(ℂ × ℂ) × ℂ)
local notation "W" => (ModelWithCorners.prod (ModelWithCorners.prod J J) J)

set_option maxHeartbeats 1150000

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S]
    [IsManifold 𝓘(ℂ,ℂ) ∞ S] (B : Branch S)

def cross (q : M) : (S × ℂ) × ℂ := ((B.arc q.1.1,q.1.2),q.2)

omit [T2Space S] [IsManifold 𝓘(ℂ,ℂ) ∞ S] in
theorem cross_hol (h : B.Regular) :
    ∀ᶠ q : M in 𝓝 0, B.arc q.1.1 ∈ B.U B.o ∧ ContMDiffAt K W ∞ B.cross q := by
  have h₀ : ContDiff ℂ ∞ (fun q : M => q.1.1) := by fun_prop
  have ht : Tendsto (fun q : M => q.1.1) (𝓝 0) (𝓝 0) := h₀.continuous.continuousAt
  filter_upwards [ht.eventually h, ht.eventually B.arc_inv] with q hq hq'
  have h₁ : ContDiff ℂ ∞ (fun q : M => q.1.2) := by fun_prop
  exact ⟨hq'.1,((hq.comp q (h₀.contMDiff _)).prodMk (h₁.contMDiff _)).prodMk
    contDiffAt_snd.contMDiffAt⟩

theorem hol_traces (h : B.Regular) :
    ∀ᶠ q : M in 𝓝 0, MDifferentiableAt K K (traceP B.along) q ∧
      MDifferentiableAt K K (traceQ B.along) q := by
  have ht : Tendsto (fun q : M => q.1.1) (𝓝 0) (𝓝 0) :=
    (show Continuous (fun q : M => q.1.1) by fun_prop).continuousAt
  filter_upwards [B.cross_hol h, (ht.eventually B.along_modified).eventually_nhds] with q hq he
  constructor
  · have H := (B.atlas.affine_hol B.o _ hq.1 q.1.2 q.2).comp q hq.2
    apply (H.mdifferentiableAt (by simp)).congr_of_eventuallyEq
    filter_upwards [he] with x hx
    exact hx x.1.2 (x.2,1) (fun h₀ => one_ne_zero (congrArg Prod.snd h₀))
  · have H := (B.atlas.infty_hol B.o _ hq.1 q.1.2 q.2).comp q hq.2
    apply (H.mdifferentiableAt (by simp)).congr_of_eventuallyEq
    filter_upwards [he] with x hx
    exact hx x.1.2 (1,x.2) (fun h₀ => one_ne_zero (congrArg Prod.fst h₀))

end NonlinearBKNMorphism.Polarized.Jumping.Ruled.Branch
