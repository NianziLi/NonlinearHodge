import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveDistributionalLimit
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKRealCoordinates
import NonlinearBKNMorphism.Geometry.Subfibrations.HolomorphicRegularity

/-!
# Pullback of a potential by a smooth path of biholomorphisms

A reference form invariant under the path can be held fixed.
The metric and its potential both vary smoothly, jointly in the time
parameter and the complex chart coordinates.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

namespace NonlinearBKNMorphism.Polarized.Jumping

set_option maxHeartbeats 900000
set_option synthInstance.maxSize 256
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {η Ω : Forms n Y} {φ : Y → ℝ}

theorem pull_potential (f : Bihol n Y) (hinv : pull f Ω = Ω)
    (he : ∀ (c : Patch n Y) x, x ∈ c.dom → ∀ v w,
      η c x v w = Ω c x v w + 2 * ddc φ c x v w) :
    ∀ (c : Patch n Y) x, x ∈ c.dom → ∀ v w,
      pull f η c x v w = Ω c x v w + 2 * ddc (φ ∘ f.e) c x v w := by
  intro c x hx v w
  have h := he (move f c) x hx v w
  rw [show Ω (move f c) x = Ω c x from congrFun (congrFun hinv c) x] at h
  exact h

open private pull_kahler from NonlinearBKNMorphism.Geometry.Mabuchi.NormalizedMabuchiPullback

alias pull_kahler := pull_kahler

theorem pull_scalar (f : Bihol n Y) {a : ℝ}
    (hsc : ∀ (c : Patch n Y) x, x ∈ c.dom → scalar (η c) x = a) :
    ∀ (c : Patch n Y) x, x ∈ c.dom → scalar (pull f η c) x = a :=
  fun c x hx => hsc (move f c) x hx

variable [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
    (r : ℝ → Bihol n Y)
    (hr : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Coord n)) 𝓘(ℝ,Coord n) ∞
      (fun p : ℝ × Y => (r p.1).e p.2))

local notation "Z" => Coord n
open Subfibrations (smoothAt_of_complex)

private def pathEval (c : Patch n Y) (q : ℝ × Z) : Y := (r q.1).e (c.param q.2)

include hr in
private theorem pathEval_smooth (c : Patch n Y) {q : ℝ × Z} (hx : q.2 ∈ c.dom) :
    ContMDiffAt 𝓘(ℝ,ℝ × Z) 𝓘(ℝ,Z) ∞ (pathEval r c) q := by
  have hp := smoothAt_of_complex ((allPatchesSmooth c).1.contMDiffAt (c.openDom.mem_nhds hx))
  have h : ContMDiffAt 𝓘(ℝ,ℝ × Z) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Z)) ∞
      (fun t : ℝ × Z => (t.1,c.param t.2)) q :=
    contDiffAt_fst.contMDiffAt.prodMk (hp.comp q contDiffAt_snd.contMDiffAt)
  exact (hr _).comp q h

include hr in
private theorem path_reader (c d : Patch n Y) {q : ℝ × Z} (hx : q.2 ∈ c.dom)
    (hy : pathEval r c q ∈ chartSet d) :
    ContDiffAt ℝ ∞ (reader d ∘ pathEval r c) q := by
  have hd := smoothAt_of_complex ((allPatchesSmooth d).2.contMDiffAt
    (d.openImage.mem_nhds hy))
  exact contMDiffAt_iff_contDiffAt.mp (hd.comp q (pathEval_smooth r hr c hx))

include hr in
theorem path_potential_smooth (hφ : SmoothPotential (n := n) φ) (c : Patch n Y) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Z => φ ((r q.1).e (c.param q.2))) (univ ×ˢ c.dom) := by
  intro q hq
  let d := move (r q.1) c
  have hy : pathEval r c q ∈ chartSet d := ⟨q.2,hq.2,rfl⟩
  have he := (hφ.2 d).contDiffAt (d.openDom.mem_nhds (readSpec d hy).1)
  apply ContDiffAt.contDiffWithinAt
  apply (he.comp q (path_reader r hr c d hq.2 hy)).congr_of_eventuallyEq
  filter_upwards [(pathEval_smooth r hr c hq.2).continuousAt.eventually
    (d.openImage.eventually_mem hy)] with t ht
  exact congrArg φ (readSpec d ht).2.1.symm

include hr in
theorem path_pull_smooth (hη : Kahler η) (c : Patch n Y) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Z => pull (r q.1) η c q.2) (univ ×ˢ c.dom) := by
  intro q hq
  let d := move (r q.1) c
  have hy : pathEval r c q ∈ chartSet d := ⟨q.2,hq.2,rfl⟩
  let F := reader d ∘ pathEval r c
  let R := fun p => (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ Z)
  have hf : ContDiffAt ℝ ∞ F q := path_reader r hr c d hq.2 hy
  have hm : ContDiffAt ℝ ∞ R q :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const
  have he : ContDiffAt ℝ ∞ (η d) (F q) :=
    (hη.1 d).1.contDiffAt (d.openDom.mem_nhds (readSpec d hy).1)
  have hB : ContDiff ℝ ∞ (ContinuousLinearMap.compL ℝ Z Z ℝ).flip :=
    ContinuousLinearMap.contDiff _
  have hb : ContDiffAt ℝ ∞
      (fun p => (ContinuousLinearMap.compL ℝ Z Z ℝ).flip (R p)) q :=
    hB.contDiffAt.comp q hm
  have h := hb.clm_comp ((he.comp q hf).clm_comp hm)
  have hd : ∀ᶠ p in 𝓝 q, DifferentiableAt ℝ F p :=
    ((hf.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ h => h.differentiableAt_one
  apply ContDiffAt.contDiffWithinAt
  apply h.congr_of_eventuallyEq
  filter_upwards [hd,continuousAt_snd.eventually (c.openDom.eventually_mem hq.2),
    (pathEval_smooth r hr c hq.2).continuousAt.eventually
      (d.openImage.eventually_mem hy)] with p hdiff hp him
  let e := move (r p.1) c
  have ha := transition_data e d (z := p.2) hp him
  have hj : HasFDerivAt (fun y : Z => (p.1,y)) (ContinuousLinearMap.inr ℝ ℝ Z) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have eq : fderiv ℝ (changeParam e d) p.2 = R p :=
    (hdiff.hasFDerivAt.comp (f := fun y => (p.1,y)) p.2 hj).fderiv
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have hv := hη.2 e d p.2 (changeParam e d) hp ha.1 ha.2.1 ha.2.2 u v
  rw [eq] at hv
  exact hv

end NonlinearBKNMorphism.Polarized.Jumping

