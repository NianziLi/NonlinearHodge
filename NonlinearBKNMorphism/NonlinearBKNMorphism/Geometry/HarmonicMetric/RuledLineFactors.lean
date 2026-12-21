import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledLineCoordinates

/-!
# Transition functions of the theta-twisted hyperplane line

On each standard chart the normalized column gives the local lift.
Evaluating it in a second chart yields the transition function.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled

open Filter Set Topology Examples
open scoped Manifold ContDiff NonlinearBKNMorphism.Examples.Square

local notation "F" => (ℂ × ℂ)
local notation "M" => ((ℂ × ℂ) × ℂ)
local notation "J" => 𝓘(ℂ,ℂ)
local notation "B" => (ModelWithCorners.prod J J)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

namespace Atlas
variable (A : Atlas S)

/-- The value of the normalized frame in another trivialization. -/
def lineFactor (p q : LineIndex S) (y : A.Projective) :=
  A.lineCoeff q p.1.1 (A.proj y).1 (A.lineBase p y) (A.lineColumn p y)

theorem lineFactor_ne (p q : LineIndex S) {y : A.Projective}
    (hp : y ∈ A.lineDomain p) (hq : y ∈ A.lineDomain q) : A.lineFactor p q y ≠ 0 := by
  unfold lineFactor
  apply A.lineCoeff_ne hp.1.1 (A.lineColumn_ne p y)
  rwa [A.project_lineColumn p hp]

theorem lineFactor_self (p : LineIndex S) {y : A.Projective}
    (hp : y ∈ A.lineDomain p) : A.lineFactor p p y = 1 := by
  have he : lineShift p (A.lineBase p y) = 0 := by
    rw [lineShift,lineBase,Square.chart_right _ hp.1.2,sub_self]
  have hd (b : Bool) (w : ℂ) : den b (col b w) = 1 := by cases b <;> rfl
  rw [lineFactor,lineCoeff,he,A.identity _ _ hp.1.1,lineColumn,hd]
  simp [Factors.theta]

theorem lineCoeff_change {i s : S} (hi : s ∈ A.U i) {z : ℂ} {v : F} (hv : v ≠ 0)
    {p q : LineIndex S} (hp : A.project i s z v ∈ A.lineDomain p)
    (hq : A.project i s z v ∈ A.lineDomain q) :
    A.lineCoeff q i s z v = A.lineFactor p q (A.project i s z v) * A.lineCoeff p i s z v := by
  let y := A.project i s z v
  have hj : s ∈ A.U p.1.1 := hp.1.1
  have h : A.project p.1.1 s (A.lineBase p y) (A.lineColumn p y) = y :=
    A.project_lineColumn p hp
  obtain ⟨c,hc,hz,t,ht,he⟩ :=
    (A.project_eq_iff i p.1.1 s hi hj z (A.lineBase p y) hv (A.lineColumn_ne p y)).mp h.symm
  have hs (a : LineIndex S) (ha : y ∈ A.lineDomain a) :
      A.lineCoeff a i s z v = A.lineFactor p a y * (t⁻¹ * Factors.theta c z) := by
    rw [← A.lineCoeff_shift hi hj (i := i) (z := z) (v := v) (p := a) ha hc (inv_ne_zero ht),
      he,inv_smul_smul₀ ht,← hz]
    rfl
  rw [hs q hq,hs p hp,A.lineFactor_self p hp,one_mul]

theorem lineFactor_comp (p q r : LineIndex S) {y : A.Projective}
    (hp : y ∈ A.lineDomain p) (hq : y ∈ A.lineDomain q) (hr : y ∈ A.lineDomain r) :
    A.lineFactor q r y * A.lineFactor p q y = A.lineFactor p r y := by
  have he := A.project_lineColumn p hp
  have h := A.lineCoeff_change (i := p.1.1) (s := (A.proj y).1) (z := A.lineBase p y)
    hp.1.1 (A.lineColumn_ne p y) (p := q) (q := r) (he.symm ▸ hq) (he.symm ▸ hr)
  rw [he] at h
  exact h.symm

end Atlas
end NonlinearBKNMorphism.Polarized.Jumping.Ruled
