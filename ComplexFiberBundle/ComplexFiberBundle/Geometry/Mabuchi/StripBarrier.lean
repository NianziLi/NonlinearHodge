import ComplexFiberBundle.Geometry.Mabuchi.StripMax
import ComplexFiberBundle.Geometry.Mabuchi.EnvelopeBounds

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}

variable {a b : ℝ → Y → ℝ} {ε M : ℝ}

theorem subgeodesic_smoothMax (ha : Subgeodesic Ω u v a) (hb : Subgeodesic Ω u v b)
    (he : 0 < ε) (h₀ : ∀ y, smoothMax ε (a 0 y) (b 0 y) ≤ u y)
    (h₁ : ∀ y, smoothMax ε (a 1 y) (b 1 y) ≤ v y) :
    Subgeodesic Ω u v (fun t y => smoothMax ε (a t y) (b t y)) := by
  refine ⟨h₀,h₁,fun y => convexOn_smoothMax (ha.convex y) (hb.convex y) he,?_,?_⟩
  · intro c p hp
    have ho := (isOpen_Ioo.prod c.openDom).mem_nhds hp
    exact (smoothMax_contDiffAt ε ((ha.smooth c).contDiffAt ho)
      ((hb.smooth c).contDiffAt ho)).contDiffWithinAt
  · intro c p hp
    have ho := (isOpen_Ioo.prod c.openDom).mem_nhds hp
    exact (ha.mixed c p hp).smoothMax (hb.mixed c p hp)
      ((ha.smooth c).contDiffAt ho) ((hb.smooth c).contDiffAt ho) he

/-- The affine barriers force the exact boundary values and control
the time slopes independently of the competitor. -/
structure Controlled (Ω : Forms n Y) (u v : Y → ℝ) (M : ℝ) (a : ℝ → Y → ℝ) : Prop where
  subgeodesic : Subgeodesic Ω u v a
  left (t : ℝ) (y : Y) : u y - M*t ≤ a t y
  right (t : ℝ) (y : Y) : v y - M*(1-t) ≤ a t y

theorem controlled_barrier (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (hM : ∀ y, |u y - v y| + 2 ≤ M) : ∃ a, Controlled Ω u v M a := by
  have h (y : Y) : |u y - v y| ≤ M := by linarith [hM y]
  let f := fun t y => u y + (-M*t+0)
  let g := fun t y => v y + (M*t + -M)
  have hf : Subgeodesic Ω u v f := left_barrier hu h
  have hg : Subgeodesic Ω u v g := right_barrier hv h
  refine ⟨fun t y => smoothMax 1 (f t y) (g t y),
    subgeodesic_smoothMax hf hg zero_lt_one ?_ ?_,?_,?_⟩
  · intro y
    rw [smoothMax_left zero_lt_one (by dsimp [f,g]; linarith [hM y,neg_le_abs (u y - v y)])]
    exact hf.start y
  · intro y
    rw [smoothMax_right zero_lt_one (by dsimp [f,g]; linarith [hM y,le_abs_self (u y - v y)])]
    exact hg.finish y
  · intro t y
    exact le_trans (by dsimp [f]; linarith : u y - M*t ≤ f t y)
      ((le_max_left _ _).trans (smoothMax_bound zero_lt_one (f t y) (g t y)).1)
  · intro t y
    exact le_trans (by dsimp [g]; linarith : v y - M*(1-t) ≤ g t y)
      ((le_max_right _ _).trans (smoothMax_bound zero_lt_one (f t y) (g t y)).1)

theorem Controlled.insert (hb : Controlled Ω u v M b) (ha : Subgeodesic Ω u v a)
    (he : 0 < ε) : Controlled Ω u v M (fun t y => smoothMax ε (a t y - ε) (b t y)) := by
  have h (t : ℝ) (y : Y) : b t y ≤ smoothMax ε (a t y - ε) (b t y) :=
    (le_max_right _ _).trans (smoothMax_bound he _ _).1
  exact ⟨subgeodesic_max ha hb.subgeodesic he,fun t y => (hb.left t y).trans (h t y),
    fun t y => (hb.right t y).trans (h t y)⟩

theorem controlled_of_subgeodesic (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (hM : ∀ y, |u y - v y| + 2 ≤ M) (ha : Subgeodesic Ω u v a) (he : 0 < ε) :
    ∃ b, Controlled Ω u v M b ∧ ∀ t y, a t y - ε ≤ b t y := by
  obtain ⟨b,hb⟩ := controlled_barrier hu hv hM
  exact ⟨_,hb.insert ha he,fun _ _ => (le_max_left _ _).trans (smoothMax_bound he _ _).1⟩

theorem controlled_approximation [CompactSpace Y] (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (hM : ∀ y, |u y - v y| + 2 ≤ M) (he : 0 < ε) (t : ℝ) (y : Y) :
    ∃ a, Controlled Ω u v M a ∧ envelope Ω u v t y - ε < a t y := by
  obtain ⟨_,⟨a,ha,rfl⟩,h⟩ := exists_lt_of_lt_csSup (values_nonempty hu hv t y)
    (sub_lt_self (envelope Ω u v t y) (half_pos he))
  obtain ⟨b,hb,hl⟩ := controlled_of_subgeodesic hu hv hM ha (half_pos he)
  exact ⟨b,hb,by linarith [hl t y]⟩

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
