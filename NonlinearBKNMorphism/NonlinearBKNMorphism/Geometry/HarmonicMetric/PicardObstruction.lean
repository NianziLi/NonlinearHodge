import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardTraces

/-!
# Failure of relative cscK existence on the compact family

The obstruction applies to every smooth real two-form on the total space.
No integrality, type or closedness assumption on that form is needed.
Each fiber separately has a cscK representative of the polarizing class.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Classical
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled.Branch
open Twisted (inClass complexTwist)
open Coupling.Global

local notation "J" => 𝓘(ℂ,ℂ)
local notation "M" => ((ℂ × ℂ) × ℂ)
local notation "K" => 𝓘(ℂ,(ℂ × ℂ) × ℂ)
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] (B : Branch S)

omit [T2Space S] in
theorem each_fiber (s : S) : ∃ om : Forms 2 (Twisted (B.twist s)), inClass (B.twist s) om := by
  obtain ⟨om,h,hL,_,hc⟩ := Twisted.polarized_product (B.twist s)
  exact ⟨om,h,hL,4*Real.pi,hc⟩

def readFiber (Ω : Subfibrations.TwoForm M B.atlas.Projective) (s : S) (u : ℂ) :
    Forms 2 (Twisted u) :=
  fun c x => if x ∈ c.dom then
    Twisted.readPair (plot Ω (B.fiber (B.index s) s (B.in_chart s) u ∘ c.param) x)
    else 0

def restrictForm (Ω : Subfibrations.TwoForm M B.atlas.Projective) (s : S) :
    Forms 2 (Twisted (B.twist s)) := B.readFiber Ω s (B.twist s)

theorem restrictForm_apply (Ω : Subfibrations.TwoForm M B.atlas.Projective)
    (s : S) (c : Patch 2 (Twisted (B.twist s))) (x : Coord 2) (hx : x ∈ c.dom) (v w : Coord 2) :
    B.restrictForm Ω s c x v w = Ω (B.insert s (c.param x))
      ![D (Coord 2) M (B.insert s ∘ c.param) x v,D (Coord 2) M (B.insert s ∘ c.param) x w] := by
  simp only [restrictForm,readFiber,hx,↓reduceIte,Twisted.readPair_apply]
  exact Subfibrations.pullTwo_apply Ω (B.insert s ∘ c.param) x v w

variable [IsManifold 𝓘(ℂ,ℂ) ∞ S]

theorem no_extension_near (h : B.Regular)
    {Ω : Subfibrations.TwoForm M B.atlas.Projective} (hΩ : Subfibrations.SmoothTwo Ω)
    (hc : ∀ᶠ s in 𝓝 B.o, inClass (B.twist s) (B.restrictForm Ω s)) : False := by
  have ht : Tendsto B.arc (𝓝 0) (𝓝 B.o) := by
    rw [← B.arc_zero]
    exact B.arc_hol.continuousAt
  apply Twisted.no_local_family hΩ B.along ((B.hol_traces h).mono fun _ hq => hq.1)
    ((B.hol_traces h).mono fun _ hq => hq.2)
  filter_upwards [ht.eventually hc,B.near_twist] with r hr he
  unfold restrictForm at hr
  rw [he] at hr
  exact hr

theorem no_relative_cscK (h : B.Regular) :
    ¬ ∃ Ω : Subfibrations.TwoForm M B.atlas.Projective,
      Subfibrations.SmoothTwo Ω ∧ ∀ s, inClass (B.twist s) (B.restrictForm Ω s) := by
  rintro ⟨Ω,hΩ,hc⟩
  exact B.no_extension_near h hΩ (Eventually.of_forall hc)

theorem compact_example :
    ∃ B : Branch Branched.Curve,
      (∀ s, ∃ om : Forms 2 (Twisted (B.twist s)), inClass (B.twist s) om) ∧
      ¬ ∃ Ω : Subfibrations.TwoForm M B.atlas.Projective,
        Subfibrations.SmoothTwo Ω ∧ ∀ s, inClass (B.twist s) (B.restrictForm Ω s) := by
  obtain ⟨B,h⟩ := regular_exists
  exact ⟨B,B.each_fiber,B.no_relative_cscK h⟩

end NonlinearBKNMorphism.Polarized.Jumping.Ruled.Branch
