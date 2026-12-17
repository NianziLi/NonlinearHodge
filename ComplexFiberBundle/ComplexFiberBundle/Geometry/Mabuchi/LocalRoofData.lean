import Mathlib

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff
namespace ComplexFiberBundle.Geometry.Mabuchi.LocalRoof

set_option maxHeartbeats 2400000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def Strict (A : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → ℝ) (z : E) : Prop :=
  ∀ a : E, a ≠ 0 → 0 < 2 * A z a (Complex.I • a) +
    fderiv ℝ (fderiv ℝ f) z a a +
    fderiv ℝ (fderiv ℝ f) z (Complex.I • a) (Complex.I • a)

structure Candidate (A : E → E →L[ℝ] E →L[ℝ] ℝ) (H : E → ℝ)
    (x : E) (r : ℝ) (f : E → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f (ball x (4*r))
  strict : ∀ z ∈ ball x (4*r), Strict A f z
  le : ∀ z ∈ ball x (4*r), f z ≤ H z

def envelope (A : E → E →L[ℝ] E →L[ℝ] ℝ) (H : E → ℝ) (x : E) (r : ℝ) (z : E) : ℝ :=
  sSup {a : ℝ | ∃ f, Candidate A H x r f ∧ f z = a}

variable {A : E → E →L[ℝ] E →L[ℝ] ℝ} {H f : E → ℝ} {x z : E} {r : ℝ}

theorem Candidate.le_envelope (hf : Candidate A H x r f) (hz : z ∈ ball x (4*r)) :
    f z ≤ envelope A H x r z :=
  le_csSup ⟨H z, by rintro _ ⟨g,hg,rfl⟩; exact hg.le z hz⟩ ⟨f,hf,rfl⟩

theorem envelope_le (hf : Candidate A H x r f) (hz : z ∈ ball x (4*r)) :
    envelope A H x r z ≤ H z :=
  csSup_le ⟨f z,f,hf,rfl⟩ (by rintro _ ⟨g,hg,rfl⟩; exact hg.le z hz)

theorem exists_candidate_gt (hf : Candidate A H x r f) {a : ℝ}
    (ha : a < envelope A H x r z) :
    ∃ g, Candidate A H x r g ∧ a < g z := by
  obtain ⟨b,⟨g,hg,rfl⟩,hb⟩ := exists_lt_of_lt_csSup
    (s := {b : ℝ | ∃ g, Candidate A H x r g ∧ g z = b}) ⟨f z,f,hf,rfl⟩ ha
  exact ⟨g,hg,hb⟩

end ComplexFiberBundle.Geometry.Mabuchi.LocalRoof
end
