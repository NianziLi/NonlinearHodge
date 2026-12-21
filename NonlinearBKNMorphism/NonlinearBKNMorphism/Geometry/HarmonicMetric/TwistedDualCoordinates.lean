import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedDualPoints

/-!
# Coordinates of the dual tautological line tensored by the theta line

The scalar attached to a representative is the value of the covector
on that representative. It therefore scales by t under multiplication
of the representative by t. To read off a local coordinate we divide
by the distinguished component of the transported representative.
-/

noncomputable section
open Set Filter Topology Complex
open scoped Manifold ContDiff

namespace NonlinearBKNMorphism.Polarized.Jumping.Twisted.Dual
open Examples

set_option maxHeartbeats 750000

def offset (p : Bool × ℂ) (z : ℂ) := Square.chart p.2 (Square.π z) - z

variable (u : ℂ)

theorem offset_mem {p : Bool × ℂ} {z : ℂ} {v : V₀}
    (hp : point u z v ∈ (polarization u).U p) : offset p z ∈ Square.lattice := by
  have h : Square.π z ∈ (Square.chart p.2).source := hp.1
  exact (QuotientAddGroup.eq_zero_iff _).mp (show Square.π (offset p z) = 0 by
    rw [offset,map_sub,Square.chart_right _ h,sub_self])

theorem offset_local {p : Bool × ℂ} {z : ℂ} {v : V₀}
    (hp : point u z v ∈ (polarization u).U p) :
    ∀ᶠ w in 𝓝 z, offset p w = offset p z := by
  have h : Square.π z ∈ (Square.chart p.2).source := hp.1
  obtain ⟨c,hc⟩ := Square.chart_translation p.2 z h
  filter_upwards [hc] with w hw
  change Square.chart p.2 (Square.π w) = w + c at hw
  have hz : Square.chart p.2 (Square.π z) = z + c := hc.self_of_nhds
  rw [offset,offset,hw,hz,add_sub_cancel_left,add_sub_cancel_left]

def coeff (p : Bool × ℂ) (z : ℂ) (v : V₀) :=
  Factors.theta (offset p z) z / slot p.1 (D u (offset p z) v)

theorem coeff_shift {p : Bool × ℂ} {z : ℂ} {v : V₀} (hp : point u z v ∈ (polarization u).U p)
    {c t : ℂ} (hc : c ∈ Square.lattice) (ht : t ≠ 0) :
    coeff u p (z+c) (t • D u c v) * (t * Factors.theta c z) = coeff u p z v := by
  have hm : Square.π c = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hc
  have he : c + offset p (z+c) = offset p z := by
    rw [offset,offset,map_add,hm,add_zero]
    abel
  have hl : offset p (z+c) ∈ Square.lattice := by
    have ho := offset_mem u hp
    rw [← he] at ho
    exact (Square.lattice.add_mem_cancel_left hc).mp ho
  rw [coeff,coeff,map_smul,D_add,he,map_smul,smul_eq_mul]
  have hθ := Factors.theta_add hc hl z
  rw [he] at hθ
  by_cases hs : slot p.1 (D u (offset p z) v) = 0
  · simp [hs]
  rw [← hθ]
  field_simp

theorem coeff_frame (p q : Bool × ℂ) {y : Twisted u} (hp : y ∈ (polarization u).U p) :
    let x := localFrame u p y
    coeff u q (x 0) (rep p.1 (x 1)) = (polarization u).τ p q y := by
  let x := localFrame u p y
  have h : Square.π (x 0) = (product u y).1 := Square.chart_right _ hp.1
  have he : offset q (x 0) = localFrame u q y 0 - x 0 := by
    rw [offset,h]
    rfl
  change coeff u q (x 0) (rep p.1 (x 1)) = lineFactor u p q y
  rw [coeff,slot_D_rep,he]
  rfl

theorem coeff_self (p : Bool × ℂ) {y : Twisted u} (hp : y ∈ (polarization u).U p) :
    let x := localFrame u p y
    coeff u p (x 0) (rep p.1 (x 1)) = 1 := by
  dsimp only
  rw [coeff_frame u p p hp]
  have h := (polarization u).cocycle p p p y hp hp hp
  exact mul_right_cancel₀ ((polarization u).nonzero p p y hp hp) (h.trans (one_mul _).symm)

theorem coeff_ne (p : Bool × ℂ) (z : ℂ) (v : V₀) (hv : v ≠ 0)
    (hp : point u z v ∈ (polarization u).U p) : coeff u p z v ≠ 0 := by
  let x := localFrame u p (point u z v)
  obtain ⟨c,hc,t,ht,hz,he⟩ := (point_eq_iff u hv (rep_ne p.1 (x 1))).mp
    (point_frame u p hp).symm
  have h := coeff_shift u hp hc ht
  rw [← hz,← he,coeff_self u p hp,one_mul] at h
  exact h ▸ mul_ne_zero ht (Factors.theta_ne c z)

theorem coeff_change (p q : Bool × ℂ) (z : ℂ) (v : V₀) (hv : v ≠ 0)
    (hp : point u z v ∈ (polarization u).U p)
    (hq : point u z v ∈ (polarization u).U q) :
    coeff u q z v = (polarization u).τ p q (point u z v) * coeff u p z v := by
  let x := localFrame u p (point u z v)
  obtain ⟨c,hc,t,ht,hz,he⟩ := (point_eq_iff u hv (rep_ne p.1 (x 1))).mp
    (point_frame u p hp).symm
  rw [← coeff_shift u hq hc ht,← coeff_shift u hp hc ht,← hz,← he,
    coeff_frame u p q hp,coeff_self u p hp,one_mul]

theorem coeff_hol (p : Bool × ℂ) (z : ℂ) (v : V₀) (hv : v ≠ 0)
    (hp : point u z v ∈ (polarization u).U p) :
    ContDiffAt ℂ ∞ (fun a : ℂ × V₀ => coeff u p a.1 a.2) (z,v) := by
  have hn : slot p.1 (D u (offset p z) v) ≠ 0 := by
    intro h
    exact coeff_ne u p z v hv hp (by rw [coeff,h,div_zero])
  have h₁ : ContDiffAt ℂ ∞ (fun a : ℂ × V₀ => Factors.theta (offset p z) a.1) (z,v) :=
    (Factors.theta_hol _).contDiffAt.comp _ contDiffAt_fst
  have h₂ : ContDiffAt ℂ ∞ (fun a : ℂ × V₀ => slot p.1 (D u (offset p z) a.2)) (z,v) :=
    ((slot p.1).comp (D u _)).contDiff.contDiffAt.comp _ contDiffAt_snd
  apply (h₁.div h₂ hn).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (offset_local u hp)] with a ha
  simp only [coeff,ha,Pi.div_apply]

end NonlinearBKNMorphism.Polarized.Jumping.Twisted.Dual

