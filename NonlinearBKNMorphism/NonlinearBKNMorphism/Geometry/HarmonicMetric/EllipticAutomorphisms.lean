import NonlinearBKNMorphism.Geometry.HarmonicMetric.EllipticMultipliers
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ModifiedLattice

/-!
# Projective automorphisms in elliptic ruling coordinates

In the split trivialization the monodromy is diagonal, with a nontrivial
ratio of eigenvalues. Any holomorphic projective matrix compatible with
this monodromy is diagonal or antidiagonal, so it commutes with the sign
projectively. The representative matrices need only be holomorphic after
local rescaling, and their periods are specified up to arbitrary scalars.
-/

noncomputable section
open Set Filter Topology Complex

namespace NonlinearBKNMorphism.Polarized.Jumping.Lattice

set_option maxHeartbeats 600000

/-- Matrix acting on homogeneous coordinates by (p x + q y, r x + s y). -/
structure Mat where
  p : ℂ
  q : ℂ
  r : ℂ
  s : ℂ

namespace Mat

def det (M : Mat) := M.p * M.s - M.q * M.r

def scale (d : ℂ) (M : Mat) : Mat := ⟨d*M.p,d*M.q,d*M.r,d*M.s⟩

def twist (u : ℂ) (M : Mat) : Mat := ⟨M.p,u*M.q,u⁻¹*M.r,M.s⟩

def first (M : Mat) := M.p * M.q / M.det

def last (M : Mat) := M.r * M.s / M.det

theorem det_scale (M : Mat) (d : ℂ) : (scale d M).det = d^2 * M.det := by
  simp only [scale,det]
  ring

theorem det_twist (M : Mat) {u : ℂ} (hu : u ≠ 0) : (twist u M).det = M.det := by
  simp only [twist,det]
  field_simp

theorem first_scale (M : Mat) {d : ℂ} (hd : d ≠ 0) : (scale d M).first = M.first := by
  rw [first,first,det_scale]
  simp only [scale]
  field_simp

theorem last_scale (M : Mat) {d : ℂ} (hd : d ≠ 0) : (scale d M).last = M.last := by
  rw [last,last,det_scale]
  simp only [scale]
  field_simp

theorem first_twist (M : Mat) {u : ℂ} (hu : u ≠ 0) : (twist u M).first = u*M.first := by
  rw [first,first,det_twist M hu]
  simp only [twist]
  ring

theorem last_twist (M : Mat) {u : ℂ} (hu : u ≠ 0) : (twist u M).last = u⁻¹*M.last := by
  rw [last,last,det_twist M hu]
  simp only [twist]
  ring

def LocalLift (M : ℂ → Mat) (z : ℂ) : Prop :=
  ∃ d : ℂ → ℂ, (∀ᶠ w in 𝓝 z, d w ≠ 0) ∧
    DifferentiableAt ℂ (fun w => (scale (d w) (M w)).p) z ∧
    DifferentiableAt ℂ (fun w => (scale (d w) (M w)).q) z ∧
    DifferentiableAt ℂ (fun w => (scale (d w) (M w)).r) z ∧
    DifferentiableAt ℂ (fun w => (scale (d w) (M w)).s) z

theorem regular {M : ℂ → Mat} {z : ℂ} (h : LocalLift M z) (h₀ : (M z).det ≠ 0) :
    DifferentiableAt ℂ (fun w => (M w).first) z ∧
    DifferentiableAt ℂ (fun w => (M w).last) z := by
  obtain ⟨d,hd,hp,hq,hr,hs⟩ := h
  have hD : DifferentiableAt ℂ (fun w => (scale (d w) (M w)).det) z :=
    (hp.mul hs).sub (hq.mul hr)
  have hne : (scale (d z) (M z)).det ≠ 0 := by
    rw [det_scale]
    exact mul_ne_zero (pow_ne_zero _ hd.self_of_nhds) h₀
  constructor
  · apply ((hp.mul hq).div hD hne).congr_of_eventuallyEq
    filter_upwards [hd] with w hw using (first_scale (M w) hw).symm
  · apply ((hr.mul hs).div hD hne).congr_of_eventuallyEq
    filter_upwards [hd] with w hw using (last_scale (M w) hw).symm

structure Compatible (M : ℂ → Mat) (u : ℂ) : Prop where
  nonsingular : ∀ z, (M z).det ≠ 0
  lift : ∀ z, LocalLift M z
  one : ∀ z, ∃ d : ℂ, d ≠ 0 ∧ M (z+1) = scale d (twist u (M z))
  imag : ∀ z, ∃ d : ℂ, d ≠ 0 ∧ M (z+I) = scale d (M z)

theorem Compatible.dichotomy {M : ℂ → Mat} {u : ℂ} (h : Compatible M u)
    (hu : ‖u‖ = 1) (hn : u ≠ 1) (z : ℂ) :
    ((M z).q = 0 ∧ (M z).r = 0) ∨ ((M z).p = 0 ∧ (M z).s = 0) := by
  have hne : u ≠ 0 := norm_ne_zero_iff.mp (by simp [hu])
  have hf : (M z).first = 0 := by
    apply vanishes (f := fun w => (M w).first)
      (fun w => (regular (h.lift w) (h.nonsingular w)).1) hu hn
    · intro w
      obtain ⟨d,hd,he⟩ := h.one w
      rw [he,first_scale _ hd,first_twist _ hne]
    · intro w
      obtain ⟨d,hd,he⟩ := h.imag w
      rw [he,first_scale _ hd]
  have hl : (M z).last = 0 := by
    apply vanishes (f := fun w => (M w).last)
      (fun w => (regular (h.lift w) (h.nonsingular w)).2)
      (show ‖u⁻¹‖ = 1 by simp [hu]) (by simpa using hn)
    · intro w
      obtain ⟨d,hd,he⟩ := h.one w
      rw [he,last_scale _ hd,last_twist _ hne]
    · intro w
      obtain ⟨d,hd,he⟩ := h.imag w
      rw [he,last_scale _ hd]
  have hD := h.nonsingular z
  simp only [first,last,div_eq_zero_iff,hD,or_false,mul_eq_zero] at hf hl
  rcases hf with hp|hq <;> rcases hl with hr|hs
  · exact (hD (by simp [det,hp,hr])).elim
  · exact Or.inr ⟨hp,hs⟩
  · exact Or.inl ⟨hq,hr⟩
  · exact (hD (by simp [det,hq,hs])).elim

theorem Compatible.sign {M : ℂ → Mat} {t : ℝ} (h : Compatible M (a t / b t))
    (ht : t ≠ 0) (z : ℂ) :
    ((M z).q = 0 ∧ (M z).r = 0) ∨ ((M z).p = 0 ∧ (M z).s = 0) := by
  obtain ⟨ha,hb⟩ := unitary t
  have h₀ : b t ≠ 0 := norm_ne_zero_iff.mp (by simp [hb])
  exact h.dichotomy (by simp [ha,hb])
    (mt (div_eq_one_iff_eq h₀).mp (distinct (real_mem t) (by exact_mod_cast ht))) z

end Mat

end NonlinearBKNMorphism.Polarized.Jumping.Lattice

