import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedLineAtlas

/-!
# Homogeneous representatives on the unitary ruling

Over a lattice translate, compare the two vectors by first applying
the diagonal change of frame, then multiplying by a nonzero scalar.
-/

noncomputable section
open Set Filter Topology Complex
open scoped Manifold ContDiff

namespace NonlinearBKNMorphism.Polarized.Jumping.Twisted.Dual
open Examples

set_option maxHeartbeats 750000

abbrev V₀ := ℂ × ℂ

def rep (i : Bool) (w : ℂ) : V₀ := if i then (1,w) else (w,1)

def slot (i : Bool) : V₀ →L[ℂ] ℂ :=
  if i then ContinuousLinearMap.fst ℂ ℂ ℂ else ContinuousLinearMap.snd ℂ ℂ ℂ

theorem slot_rep (i : Bool) (w : ℂ) : slot i (rep i w) = 1 := by cases i <;> rfl

theorem rep_ne (i : Bool) (w : ℂ) : rep i w ≠ 0 := by
  intro h
  exact one_ne_zero ((slot_rep i w).symm.trans ((congrArg (slot i) h).trans (map_zero _)))

variable (u : ℂ)

/-- The transition in the homogeneous rank-two bundle. -/
def D (c : ℂ) : V₀ →L[ℂ] V₀ :=
  ((ρ u c)⁻¹ • slot true).prod (slot false)

theorem D_apply (c : ℂ) (v : V₀) : D u c v = ((ρ u c)⁻¹ * v.1,v.2) := rfl

theorem D_add (c d : ℂ) (v : V₀) : D u d (D u c v) = D u (c+d) v := by
  simp only [D_apply,ρ_add,mul_inv_rev,mul_assoc]

theorem D_ne (c : ℂ) {v : V₀} (hv : v ≠ 0) : D u c v ≠ 0 := by
  intro h
  rw [D_apply] at h
  have h₁ : (ρ u c)⁻¹ * v.1 = 0 := congrArg Prod.fst h
  have h₂ : v.2 = 0 := congrArg Prod.snd h
  exact hv (Prod.ext ((mul_eq_zero.mp h₁).resolve_left (inv_ne_zero (ρ_ne u c)))
    h₂)

theorem slot_D_rep (i j : Bool) (c w : ℂ) :
    slot j (D u c (rep i w)) = Factors.line i j (ρ u c) w := by
  cases i <;> cases j <;> rfl

def point (z : ℂ) (v : V₀) : Twisted u := raw u z v.1 v.2

theorem point_base (z : ℂ) (v : V₀) : (product u (point u z v)).1 = Square.π z := rfl

theorem point_rep (i : Bool) (x : FlatFS.Z) :
    point u (x 0) (rep i (x 1)) = param u i x := by
  rw [param_raw]
  cases i <;> rfl

theorem point_frame (p : Bool × ℂ) {y : Twisted u} (hp : y ∈ (polarization u).U p) :
    let x := localFrame u p y
    point u (x 0) (rep p.1 (x 1)) = y :=
  (point_rep u p.1 _).trans ((localFrame u p).left_inv hp)

theorem point_scale (z : ℂ) (v : V₀) {t : ℂ} (ht : t ≠ 0) :
    point u z (t • v) = point u z v := scale u z v.1 v.2 t ht

theorem point_D {c : ℂ} (hc : c ∈ Square.lattice) (z : ℂ) (v : V₀) :
    point u (z+c) (D u c v) = point u z v := by
  have h₀ : Square.π c = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hc
  apply (product u).injective
  change product u (raw u (z+c) ((ρ u c)⁻¹ * v.1) v.2) = product u (raw u z v.1 v.2)
  by_cases h : v.2 = 0
  · rw [h,raw_zero,raw_zero,map_add,h₀,add_zero]
  rw [raw_finite _ _ _ _ h,raw_finite _ _ _ _ h,map_add,h₀,add_zero,ρ_add,
    mul_div_assoc,mul_assoc,mul_inv_cancel_left₀ (ρ_ne u c)]

private theorem point_fiber {z : ℂ} {v w : V₀} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : point u z v = point u z w) : ∃ t : ℂ, t ≠ 0 ∧ w = t • v := by
  have he := congrArg (product u) h
  unfold point at he
  by_cases h₂ : v.2 = 0
  · rw [h₂,raw_zero] at he
    have h₂' : w.2 = 0 := by
      by_contra h'
      rw [raw_finite _ _ _ _ h'] at he
      exact OnePoint.coe_ne_infty _ (congrArg Prod.snd he.symm)
    have h₁ : v.1 ≠ 0 := fun h' => hv (Prod.ext h' h₂)
    have h₁' : w.1 ≠ 0 := fun h' => hw (Prod.ext h' h₂')
    refine ⟨w.1 / v.1,div_ne_zero h₁' h₁,Prod.ext (div_mul_cancel₀ _ h₁).symm ?_⟩
    change w.2 = _ * v.2
    rw [h₂,h₂',mul_zero]
  rw [raw_finite _ _ _ _ h₂] at he
  have h₂' : w.2 ≠ 0 := by
    intro h'
    rw [h',raw_zero] at he
    exact OnePoint.coe_ne_infty _ (congrArg Prod.snd he)
  rw [raw_finite _ _ _ _ h₂'] at he
  have h₃ : ρ u z * (v.1 / v.2) = ρ u z * (w.1 / w.2) :=
    OnePoint.coe_injective (congrArg Prod.snd he)
  have h₄ := (div_eq_div_iff h₂ h₂').mp (mul_left_cancel₀ (ρ_ne u z) h₃)
  refine ⟨w.2 / v.2,div_ne_zero h₂' h₂,Prod.ext ?_ (div_mul_cancel₀ _ h₂).symm⟩
  change w.1 = (w.2 / v.2) * v.1
  field_simp
  linear_combination -h₄

theorem point_eq_iff {z z' : ℂ} {v v' : V₀} (hv : v ≠ 0) (hv' : v' ≠ 0) :
    point u z v = point u z' v' ↔
      ∃ c ∈ Square.lattice, ∃ t : ℂ, t ≠ 0 ∧ z' = z + c ∧ v' = t • D u c v := by
  constructor
  · intro he
    have hπ : Square.π z = Square.π z' := congrArg (fun y => (product u y).1) he
    have hc : z' - z ∈ Square.lattice := (QuotientAddGroup.eq_zero_iff _).mp
      (show Square.π (z'-z) = 0 by rw [map_sub,hπ,sub_self])
    have h := point_D u hc z v
    have hz : z' = z + (z'-z) := by abel
    rw [← hz] at h
    obtain ⟨t,ht,hv'⟩ := point_fiber u (D_ne u _ hv) hv' (h.trans he)
    exact ⟨z'-z,hc,t,ht,hz,hv'⟩
  · rintro ⟨c,hc,t,ht,rfl,rfl⟩
    rw [point_scale _ _ _ ht,point_D _ hc]

end NonlinearBKNMorphism.Polarized.Jumping.Twisted.Dual

