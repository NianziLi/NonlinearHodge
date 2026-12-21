import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedJump
import NonlinearBKNMorphism.Geometry.Coupling.GlobalPlots
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-!
# Restriction of a smooth form to the elementary modification

The total space can have any real model. Only the two local parametrizations
near the marked points are needed. The parameter direction is omitted by
composing each pullback with the second coordinate inclusion.
-/

noncomputable section
open Set Filter Topology Complex
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

namespace NonlinearBKNMorphism.Polarized.Jumping.Twisted

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 220000

open Coupling.Global

abbrev Space := ℝ × Coord 2

def readPair (Q : Coupling.TwoForm (Coord 2)) : Bilinear 2 :=
  (continuousMultilinearCurryFin1 ℝ (Coord 2) ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Coord 2) ℝ
      Q.toContinuousMultilinearMap)

theorem readPair_apply (Q : Coupling.TwoForm (Coord 2)) (v w : Coord 2) :
    readPair Q v w = Q ![v,w] := by
  change Q (Fin.cons v (Fin.snoc 0 w)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem readPair_continuous : Continuous readPair := by
  let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Coord 2) ℝ
  let a := (continuousMultilinearCurryFin1 ℝ (Coord 2) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have h : Continuous (fun Q : Coupling.TwoForm (Coord 2) => e Q.toContinuousMultilinearMap) :=
    e.continuous.comp (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ).continuous
  exact (continuous_const (y := a)).clm_comp h

def fiberBlock (Q : Coupling.TwoForm Space) : Bilinear 2 :=
  readPair (Q.compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ (Coord 2)))

theorem fiberBlock_continuous : Continuous fiberBlock :=
  readPair_continuous.comp
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 2) (F := ℝ)
      (ContinuousLinearMap.inr ℝ ℝ (Coord 2))).continuous

variable {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace X] [ChartedSpace A X]

/-- Coordinates of the restriction of the total form. -/
def restriction (Ω : Subfibrations.TwoForm A X) (j : ∀ t, (family t).Y → X)
    (t : ℝ) : Forms 2 (family t).Y := by
  classical
  exact fun c x => if x ∈ c.dom then readPair (plot Ω (j t ∘ c.param) x) else 0

theorem restriction_apply (Ω : Subfibrations.TwoForm A X) (j : ∀ t, (family t).Y → X)
    (t : ℝ) (c : Patch 2 (family t).Y) (x : Coord 2) (hx : x ∈ c.dom) (v w : Coord 2) :
    restriction Ω j t c x v w = Ω (j t (c.param x))
      ![D (Coord 2) A (j t ∘ c.param) x v,D (Coord 2) A (j t ∘ c.param) x w] := by
  simp only [restriction,hx,↓reduceIte,readPair_apply]
  exact Subfibrations.pullTwo_apply Ω (j t ∘ c.param) x v w

def parametrization (j : ∀ t, (family t).Y → X)
    (c : ∀ t, Patch 2 (family t).Y) (z : Space) := j z.1 ((c z.1).param z.2)

def SmoothNear (p : Space → X) : Prop :=
  ∀ᶠ z in 𝓝 (0:Space), ContMDiffAt 𝓘(ℝ,Space) 𝓘(ℝ,A) ∞ p z

theorem read_fiber {Ω : Subfibrations.TwoForm A X} {j : ∀ t, (family t).Y → X}
    {c : ∀ t, Patch 2 (family t).Y} {z : Space}
    (hp : MDifferentiableAt 𝓘(ℝ,Space) 𝓘(ℝ,A) (parametrization j c) z)
    (hx : z.2 ∈ (c z.1).dom) :
    restriction Ω j z.1 (c z.1) z.2 = fiberBlock (plot Ω (parametrization j c) z) := by
  let f := fun x : Coord 2 => (z.1,x)
  have hf : HasFDerivAt f (ContinuousLinearMap.inr ℝ ℝ (Coord 2)) z.2 :=
    (hasFDerivAt_const z.1 z.2 (𝕜 := ℝ)).prodMk (hasFDerivAt_id _)
  have he := plot_comp (p := parametrization j c) (f := f) Ω hp hf.differentiableAt
  rw [hf.fderiv] at he
  simp only [restriction,hx,↓reduceIte]
  exact congrArg readPair he

theorem continuous_restriction {Ω : Subfibrations.TwoForm A X} (hΩ : Subfibrations.SmoothTwo Ω)
    {j : ∀ t, (family t).Y → X} {c : ∀ t, Patch 2 (family t).Y}
    (hp : SmoothNear (A := A) (parametrization j c))
    (hd : ∀ᶠ z in 𝓝 (0:Space), z.2 ∈ (c z.1).dom) :
    ContinuousAt (fun z : Space => restriction Ω j z.1 (c z.1) z.2) 0 := by
  obtain ⟨U,hU,ho,h₀⟩ := mem_nhds_iff.mp hp
  have hs : ContMDiffOn 𝓘(ℝ,Space) 𝓘(ℝ,A) ∞ (parametrization j c) U := by
    intro z hz
    exact (show ContMDiffAt 𝓘(ℝ,Space) 𝓘(ℝ,A) ∞ (parametrization j c) z
      from hU hz).contMDiffWithinAt
  have h := ((regularity_plot hΩ ho hs).1.contDiffAt (ho.mem_nhds h₀)).continuousAt
  apply (fiberBlock_continuous.continuousAt.comp h).congr_of_eventuallyEq
  filter_upwards [show ∀ᶠ z in 𝓝 (0:Space),
      ContMDiffAt 𝓘(ℝ,Space) 𝓘(ℝ,A) ∞ (parametrization j c) z from hp,hd] with z hz hx
  exact read_fiber (hz.mdifferentiableAt (by simp)) hx

theorem uniform_domains (t : ℝ) :
    (family t).p.dom = (family 0).q.dom ∧ (family t).q.dom = (family 0).q.dom := by
  have e : (family 0).q = patch (realTwist 0) true 0 := by simp [family]
  by_cases ht : t = 0
  · subst t
    have ep : (family 0).p = patch (realTwist 0) false 0 := by simp [family]
    rw [ep,e]
    exact ⟨rfl,rfl⟩
  rw [family_p ht,family_q ht,e]
  exact same_domain _ _ ht

theorem no_total_form {Ω : Subfibrations.TwoForm A X} (hΩ : Subfibrations.SmoothTwo Ω)
    (j : ∀ t, (family t).Y → X)
    (hp : SmoothNear (A := A) (parametrization j (fun t => (family t).p)))
    (hq : SmoothNear (A := A) (parametrization j (fun t => (family t).q)))
    (hc : ∀ᶠ t in 𝓝 (0:ℝ), (family t).Csc (restriction Ω j t)) : False := by
  have h : ∀ᶠ z in 𝓝 (0:Space), z.2 ∈ (family 0).q.dom :=
    continuous_snd.continuousAt.eventually ((family 0).q.openDom.eventually_mem central_q)
  refine obstruction (restriction Ω j) hc (continuous_restriction hΩ hp ?_)
    (continuous_restriction hΩ hq ?_)
  · filter_upwards [h] with z hz
    rwa [(uniform_domains z.1).1]
  · filter_upwards [h] with z hz
    rwa [(uniform_domains z.1).2]

end NonlinearBKNMorphism.Polarized.Jumping.Twisted

