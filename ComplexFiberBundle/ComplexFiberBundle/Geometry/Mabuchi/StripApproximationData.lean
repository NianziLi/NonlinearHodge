import ComplexFiberBundle.Geometry.Mabuchi.StripStrict

noncomputable section
open Filter Set Metric
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

abbrev StripPoint (n : ℕ) := ℝ × Coord n

variable {n : ℕ}

def stripD (f : StripPoint n → ℝ) (p : StripPoint n) :=
  fderivWithin ℝ f (Icc (0:ℝ) 1 ×ˢ (univ : Set (Coord n))) p

def sliceH (f : StripPoint n → ℝ) (p : StripPoint n) :=
  fderiv ℝ (fderiv ℝ (fun z => f (p.1,z))) p.2

def endTime (s : ℝ) : Prop := s = 0 ∨ s = 1

def mixedValue (A : Coord n → Bilinear n) (f : StripPoint n → ℝ) (p : StripPoint n)
    (r s : ℝ) (w : Coord n) :=
  2 * A p.2 w (Complex.I • w) +
    fderiv ℝ (fderiv ℝ f) p (r,w) (r,w) +
    fderiv ℝ (fderiv ℝ f) p (s,Complex.I • w) (s,Complex.I • w)

/-- Control in a fixed coordinate domain, including one-sided first
derivatives at the two ends of the strip. -/
structure LocalApproximation (A : Coord n → Bilinear n) (f : StripPoint n → ℝ)
    (D : Set (Coord n)) (F : ℕ → StripPoint n → ℝ) : Prop where
  smooth : ∀ j, ∀ p ∈ Icc (0:ℝ) 1 ×ˢ D, ContDiffAt ℝ ∞ (F j) p
  value : TendstoUniformlyOn F f atTop (Icc (0:ℝ) 1 ×ˢ D)
  first : TendstoUniformlyOn (fun j => fderiv ℝ (F j)) (stripD f) atTop (Icc (0:ℝ) 1 ×ˢ D)
  bound : ∃ C : ℝ, ∀ j, ∀ p ∈ Icc (0:ℝ) 1 ×ˢ D, ‖fderiv ℝ (fderiv ℝ (F j)) p‖ ≤ C
  ends : ∀ s, endTime s →
    TendstoUniformlyOn (fun j z => sliceH (F j) (s,z)) (fun z => sliceH f (s,z)) atTop D
  space : ∀ p ∈ Ioo (0:ℝ) 1 ×ˢ D, DifferentiableAt ℝ (fderiv ℝ f) p →
    ∀ a b : Coord n, Tendsto (fun j => sliceH (F j) p a b) atTop (𝓝 (sliceH f p a b))
  lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ p ∈ Icc (0:ℝ) 1 ×ˢ D,
    ∀ (r s : ℝ) (w : Coord n),
      -(ε * (r^2 + s^2 + ‖w‖^2)) ≤ mixedValue A (F j) p r s w

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]

/-- Smooth strictly positive approximants on the closed strip, with
uniform estimates on compact subsets of every spatial chart. -/
structure StripApproximation (Ω : Forms n Y) (U : ℝ → Y → ℝ)
    (V : ℕ → ℝ → Y → ℝ) : Prop where
  smooth : ∀ j (c : Patch n Y), ∀ p ∈ Icc (0:ℝ) 1 ×ˢ c.dom, ContDiffAt ℝ ∞ (localPath c (V j)) p
  strict : ∀ j (c : Patch n Y), ∀ p ∈ Icc (0:ℝ) 1 ×ˢ c.dom,
    StrictMixed Ω c (localPath c (V j)) p
  compact : ∀ (c : Patch n Y) (K : Set (Coord n)), IsCompact K → K ⊆ c.dom →
    LocalApproximation (Ω c) (localPath c U) K (fun j => localPath c (V j))

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
