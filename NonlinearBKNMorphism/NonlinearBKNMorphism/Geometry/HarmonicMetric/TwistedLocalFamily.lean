import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedRestriction
import NonlinearBKNMorphism.Geometry.Subfibrations.HolomorphicRegularity

/-!
# Local complex families and the real obstruction

The holomorphic lattice presentation is related to its unitary presentation
by the gauge in the first homogeneous component. On the real path that
gauge is identically one. Restricting both local charts and the ambient
two-form to this path gives the obstruction for the elementary modification.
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

abbrev LocalModel := (ℂ × ℂ) × ℂ

def complexTwist (s : ℂ) := Lattice.a s / Lattice.b s

/-- Convert modified homogeneous coordinates to the unitary model. -/
def modifiedPoint (s z c d : ℂ) : Twisted (complexTwist s) :=
  if s = 0 then raw (complexTwist s) z c d
  else raw (complexTwist s) z (Lattice.gauge (complexTwist s) z * (c + s*d)) c

theorem modified_real (t : ℝ) (z c d : ℂ) :
    modifiedPoint t z c d =
      if t = 0 then raw (realTwist t) z c d else raw (realTwist t) z (c + t*d) c := by
  have h : ‖complexTwist t‖ = 1 := unit_realTwist t
  simp [modifiedPoint,Lattice.gauge,h]
  rfl

def inClass (u : ℂ) (om : Forms 2 (Twisted u)) : Prop :=
  Kahler om ∧ InChernClass (polarization u) om ∧
    ∃ r : ℝ, ∀ c : Patch 2 (Twisted u), ∀ x ∈ c.dom, scalar (om c) x = r

theorem complex_fiberwise (s : ℂ) :
    ∃ om : Forms 2 (Twisted (complexTwist s)), inClass (complexTwist s) om := by
  obtain ⟨om,h,hL,_,hc⟩ := polarized_product (complexTwist s)
  exact ⟨om,h,hL,4*Real.pi,hc⟩

variable {A B X : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace X] [ChartedSpace A X]

def traceP (j : ∀ s : ℂ, Twisted (complexTwist s) → X) (q : LocalModel) :=
  j q.1.1 (modifiedPoint q.1.1 q.1.2 q.2 1)

def traceQ (j : ∀ s : ℂ, Twisted (complexTwist s) → X) (q : LocalModel) :=
  j q.1.1 (modifiedPoint q.1.1 q.1.2 1 q.2)

def complexRestriction (Ω : Subfibrations.TwoForm A X)
    (j : ∀ s : ℂ, Twisted (complexTwist s) → X)
    (s : ℂ) : Forms 2 (Twisted (complexTwist s)) := by
  classical
  exact fun c x => if x ∈ c.dom then readPair (plot Ω (j s ∘ c.param) x) else 0

theorem complexRestriction_apply (Ω : Subfibrations.TwoForm A X)
    (j : ∀ s : ℂ, Twisted (complexTwist s) → X)
    (s : ℂ) (c : Patch 2 (Twisted (complexTwist s))) (x : Coord 2) (hx : x ∈ c.dom)
    (v w : Coord 2) :
    complexRestriction Ω j s c x v w = Ω (j s (c.param x))
      ![D (Coord 2) A (j s ∘ c.param) x v,D (Coord 2) A (j s ∘ c.param) x w] := by
  simp only [complexRestriction,hx,↓reduceIte,readPair_apply]
  exact Subfibrations.pullTwo_apply Ω (j s ∘ c.param) x v w

def realSlice (q : Space) : LocalModel := (((q.1:ℂ),q.2 0),q.2 1)

theorem slice_smooth : ContDiff ℝ ∞ realSlice := by
  change ContDiff ℝ ∞ (fun q : Space => ((Complex.ofRealCLM q.1,q.2 0),q.2 1))
  fun_prop

theorem real_slice_zero : realSlice 0 = 0 := by simp [realSlice]

omit [TopologicalSpace X] in
theorem match_traces (j : ∀ s : ℂ, Twisted (complexTwist s) → X) :
    (parametrization (fun t => j t) (fun t => (family t).p) =ᶠ[𝓝 (0:Space)]
      (traceP j ∘ realSlice)) ∧
    (parametrization (fun t => j t) (fun t => (family t).q) =ᶠ[𝓝 (0:Space)]
      (traceQ j ∘ realSlice)) := by
  have h : ∀ᶠ z in 𝓝 (0:Space), z.2 ∈ (family 0).q.dom :=
    continuous_snd.continuousAt.eventually ((family 0).q.openDom.eventually_mem central_q)
  apply Filter.eventually_and.mp
  filter_upwards [h] with p hx
  rcases p with ⟨t,x⟩
  change x ∈ (family 0).q.dom at hx
  change j t ((family t).p.param x) = j t (modifiedPoint t (x 0) (x 1) 1) ∧
    j t ((family t).q.param x) = j t (modifiedPoint t (x 0) 1 (x 1))
  rw [modified_real,modified_real]
  by_cases ht : t = 0
  · subst t
    have hP : (family 0).p = patch (realTwist 0) false 0 := by simp [family]
    have hQ : (family 0).q = patch (realTwist 0) true 0 := by simp [family]
    rw [hP,hQ,patch_param,patch_param]
    simp
  have hp : x ∈ (modifiedP (realTwist t) t ht).dom := by
    rw [← family_p ht,(uniform_domains t).1]
    exact hx
  have hq : x ∈ (modifiedQ (realTwist t) t ht).dom := by
    rw [← family_q ht,(uniform_domains t).2]
    exact hx
  rw [family_p ht,family_q ht,source _ _ _ _ hp,target _ _ _ _ hq]
  simp [ht]

variable [FiniteDimensional ℂ A] [IsManifold 𝓘(ℂ,A) 1 X]

theorem smooth_complex_germ [FiniteDimensional ℂ B] {p : B → X} {x : B}
    (h : ∀ᶠ q in 𝓝 x, MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,A) p q) :
    ∀ᶠ q in 𝓝 x, ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,A) ∞ p q := by
  obtain ⟨U,hU,ho,h₀⟩ := mem_nhds_iff.mp h
  have hp : MDifferentiableOn 𝓘(ℂ,B) 𝓘(ℂ,A) p U :=
    fun q hq => (show MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,A) p q from hU hq).mdifferentiableWithinAt
  have hs := Subfibrations.holomorphic_smoothOn ho hp
  filter_upwards [ho.eventually_mem h₀] with q hq
  exact Subfibrations.smoothAt_of_complex (hs.contMDiffAt (ho.mem_nhds hq))

theorem smooth_slice {f : Space → X} {p : LocalModel → X}
    (hp : ∀ᶠ q in 𝓝 (0:LocalModel), MDifferentiableAt 𝓘(ℂ,LocalModel) 𝓘(ℂ,A) p q)
    (he : f =ᶠ[𝓝 0] p ∘ realSlice) : SmoothNear (A := A) f := by
  have ht : Tendsto realSlice (𝓝 0) (𝓝 0) :=
    real_slice_zero ▸ slice_smooth.continuous.continuousAt (x := 0)
  filter_upwards [ht.eventually (smooth_complex_germ hp),he.eventuallyEq_nhds] with q h hq
  exact (h.comp q (slice_smooth.contMDiff q)).congr_of_eventuallyEq hq

theorem no_local_family {Ω : Subfibrations.TwoForm A X} (hΩ : Subfibrations.SmoothTwo Ω)
    (j : ∀ s : ℂ, Twisted (complexTwist s) → X)
    (hp : ∀ᶠ q in 𝓝 (0:LocalModel), MDifferentiableAt 𝓘(ℂ,LocalModel) 𝓘(ℂ,A) (traceP j) q)
    (hq : ∀ᶠ q in 𝓝 (0:LocalModel), MDifferentiableAt 𝓘(ℂ,LocalModel) 𝓘(ℂ,A) (traceQ j) q)
    (hc : ∀ᶠ s in 𝓝 (0:ℂ), inClass (complexTwist s) (complexRestriction Ω j s)) : False := by
  obtain ⟨he₁,he₂⟩ := match_traces j
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto (0:ℝ))
  exact no_total_form hΩ (fun t => j t) (smooth_slice hp he₁) (smooth_slice hq he₂)
    (ht.eventually hc)

end NonlinearBKNMorphism.Polarized.Jumping.Twisted

