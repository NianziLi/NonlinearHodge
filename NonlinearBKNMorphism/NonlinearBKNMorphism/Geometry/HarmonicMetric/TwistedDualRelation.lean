import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedDualCoordinates

/-!
# Descent relation for the dual tautological line with the theta twist

Equality of coordinates in any one common frame detects exactly the
relation on homogeneous data. In particular, the relation also describes
the zero section.
-/

noncomputable section
open Set Filter Topology Complex
open scoped Manifold ContDiff

namespace NonlinearBKNMorphism.Polarized.Jumping.Twisted.Dual
open Examples

set_option maxHeartbeats 750000

variable (u : ℂ)

/-- The value of a linear functional on a vector scales with the vector. -/
def Related (z : ℂ) (v : V₀) (l z' : ℂ) (v' : V₀) (l' : ℂ) : Prop :=
  ∃ c ∈ Square.lattice, ∃ t : ℂ, t ≠ 0 ∧ z' = z + c ∧ v' = t • D u c v ∧
    l' = t * Factors.theta c z * l

theorem related_iff {z : ℂ} {v : V₀} {l z' : ℂ} {v' : V₀} {l' : ℂ}
    (hv : v ≠ 0) (hv' : v' ≠ 0) {p : Bool × ℂ} (hp : point u z v ∈ (polarization u).U p) :
    Related u z v l z' v' l' ↔ point u z v = point u z' v' ∧
      coeff u p z v * l = coeff u p z' v' * l' := by
  constructor
  · rintro ⟨c,hc,t,ht,rfl,rfl,rfl⟩
    refine ⟨(point_eq_iff u hv hv').mpr ⟨c,hc,t,ht,rfl,rfl⟩,?_⟩
    rw [← mul_assoc,coeff_shift u hp hc ht]
  · rintro ⟨he,h⟩
    have hn := coeff_ne u p z' v' hv' (he ▸ hp)
    obtain ⟨c,hc,t,ht,rfl,rfl⟩ := (point_eq_iff u hv hv').mp he
    refine ⟨c,hc,t,ht,rfl,rfl,mul_left_cancel₀ hn ?_⟩
    rw [← mul_assoc,coeff_shift u hp hc ht,h]

/-- Local complex-linear coordinates on each space of covectors. -/
def coordEquiv (p : Bool × ℂ) (z : ℂ) (v : V₀) (hv : v ≠ 0)
    (hp : point u z v ∈ (polarization u).U p) : ℂ ≃ₗ[ℂ] ℂ where
  toFun l := coeff u p z v * l
  invFun b := b / coeff u p z v
  map_add' := mul_add _
  map_smul' c l := mul_left_comm (coeff u p z v) c l
  left_inv l := mul_div_cancel_left₀ l (coeff_ne u p z v hv hp)
  right_inv b := mul_div_cancel₀ b (coeff_ne u p z v hv hp)

theorem coordEquiv_apply (p : Bool × ℂ) (z : ℂ) (v : V₀) (hv : v ≠ 0)
    (hp : point u z v ∈ (polarization u).U p) (l : ℂ) :
    coordEquiv u p z v hv hp l = coeff u p z v * l := rfl

theorem coordEquiv_change (p q : Bool × ℂ) (z : ℂ) (v : V₀) (hv : v ≠ 0)
    (hp : point u z v ∈ (polarization u).U p) (hq : point u z v ∈ (polarization u).U q)
    (l : ℂ) :
    coordEquiv u q z v hv hq l =
      (polarization u).τ p q (point u z v) * coordEquiv u p z v hv hp l := by
  rw [coordEquiv_apply,coordEquiv_apply,coeff_change u p q z v hv hp hq,mul_assoc]

theorem coord_hol (p : Bool × ℂ) (z : ℂ) (v : V₀) (l : ℂ) (hv : v ≠ 0)
    (hp : point u z v ∈ (polarization u).U p) :
    ContDiffAt ℂ ∞ (fun a : (ℂ × V₀) × ℂ => coeff u p a.1.1 a.1.2 * a.2) ((z,v),l) :=
  ((coeff_hol u p z v hv hp).comp ((z,v),l) contDiffAt_fst).mul contDiffAt_snd

theorem coord_inverse_hol (p : Bool × ℂ) (z : ℂ) (v : V₀) (l : ℂ) (hv : v ≠ 0)
    (hp : point u z v ∈ (polarization u).U p) :
    ContDiffAt ℂ ∞ (fun a : (ℂ × V₀) × ℂ => a.2 / coeff u p a.1.1 a.1.2) ((z,v),l) :=
  contDiffAt_snd.div ((coeff_hol u p z v hv hp).comp ((z,v),l) contDiffAt_fst)
    (coeff_ne u p z v hv hp)

end NonlinearBKNMorphism.Polarized.Jumping.Twisted.Dual

