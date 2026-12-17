import ComplexFiberBundle.Topology.Surfaces.PolygonEdgePresentation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic

noncomputable section
open NzLean.HolomorphicConnections.PolygonEdgePresentation
namespace ComplexFiberBundle.Geometry.PeriodMaps.CupPairing

set_option maxHeartbeats 2400000

variable {Γ : Type*} [Group Γ] {g : ℕ}
  (P : (FreeGroup (Letter g) ⧸ normalRelator g) ≃* Γ) (p q : Γ → ℂ)

/-- The specified generators, with the false and true labels denoting
the first and second positive edges of a block. -/
def edgeGen (i : Letter g) := P (QuotientGroup.mk' (normalRelator g) (FreeGroup.of i))

/-- The alternating period sum, with the sign fixed by the positive
polygon word. -/
def S := ∑ i : Fin g, (p (edgeGen P (i,false)) * q (edgeGen P (i,true)) -
    p (edgeGen P (i,true)) * q (edgeGen P (i,false)))

/-- Coordinates of the upper unitriangular Heisenberg group. -/
@[ext] structure Heis where
  x : ℂ
  y : ℂ
  z : ℂ

namespace Heis

instance : Group Heis where
  mul a b := ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩
  one := ⟨0,0,0⟩
  inv a := ⟨-a.x,-a.y,-a.z + a.x * a.y⟩
  mul_assoc a b c := by
    apply Heis.ext
    · exact add_assoc a.x b.x c.x
    · exact add_assoc a.y b.y c.y
    · change a.z + b.z + a.x * b.y + c.z + (a.x + b.x) * c.y =
        a.z + (b.z + c.z + b.x * c.y) + a.x * (b.y + c.y)
      ring
  one_mul a := by
    apply Heis.ext
    · exact zero_add a.x
    · exact zero_add a.y
    · change 0 + a.z + 0 * a.y = a.z
      ring
  mul_one a := by
    apply Heis.ext
    · exact add_zero a.x
    · exact add_zero a.y
    · change a.z + 0 + a.x * 0 = a.z
      ring
  inv_mul_cancel a := by
    apply Heis.ext
    · exact neg_add_cancel a.x
    · exact neg_add_cancel a.y
    · change -a.z + a.x * a.y + a.z + (-a.x) * a.y = 0
      ring

theorem comm (a b : Heis) :
    commWord a b = ⟨0,0,a.x * b.y - b.x * a.y⟩ := by
  change ((a * b * a⁻¹) * b⁻¹) = _
  apply Heis.ext
  · change a.x + b.x + -a.x + -b.x = 0
    ring
  · change a.y + b.y + -a.y + -b.y = 0
    ring
  · change a.z + b.z + a.x*b.y + (-a.z + a.x*a.y) + (a.x+b.x)*(-a.y) +
      (-b.z + b.x*b.y) + (a.x+b.x + -a.x)*(-b.y) = _
    ring

theorem relator_value (r : FreeGroup (Letter g) →* Heis)
    (hx : ∀ i, (r (FreeGroup.of i)).x = p (edgeGen P i))
    (hy : ∀ i, (r (FreeGroup.of i)).y = q (edgeGen P i)) :
    r (relator g) = ⟨0,0,S P p q⟩ := by
  unfold relator S
  rw [Fin.sum_univ_def]
  generalize List.finRange g = l
  induction l with
  | nil => rw [relOn,map_one]; rfl
  | cons i is ih =>
    rw [relOn,map_mul,ih,List.map_cons,List.sum_cons]
    have h (a b : FreeGroup (Letter g)) :
        r (commWord a b) = commWord (r a) (r b) := by simp only [commWord,map_mul,map_inv]
    rw [h,comm,hx,hx,hy,hy]
    apply Heis.ext
    · exact add_zero _
    · exact add_zero _
    · exact (congrArg (fun z : ℂ => _ + z) (zero_mul (0:ℂ))).trans (add_zero _)

end Heis

private theorem additive_one (hp : ∀ a b, p (a*b) = p a + p b) : p 1 = 0 := by
  have h := hp 1 1
  rw [one_mul] at h
  exact add_left_cancel (show p 1 + p 1 = p 1 + 0 by rw [← h,add_zero])

private def χ (hp : ∀ a b, p (a*b) = p a + p b) : Γ →* Multiplicative ℂ where
  toFun x := Multiplicative.ofAdd (p x)
  map_one' := congrArg Multiplicative.ofAdd (additive_one p hp)
  map_mul' a b := congrArg Multiplicative.ofAdd (hp a b)

theorem additive_ext (hp : ∀ a b, p (a*b) = p a + p b)
    (hq : ∀ a b, q (a*b) = q a + q b) (he : ∀ i, p (edgeGen P i) = q (edgeGen P i)) :
    p = q := by
  let π := P.toMonoidHom.comp (QuotientGroup.mk' (normalRelator g))
  have h : (χ p hp).comp π = (χ q hq).comp π := by
    let e : (Letter g → Multiplicative ℂ) ≃
        (FreeGroup (Letter g) →* Multiplicative ℂ) := FreeGroup.lift
    exact e.symm.injective (funext fun i => congrArg Multiplicative.ofAdd (he i))
  funext a
  obtain ⟨w,hw⟩ := QuotientGroup.mk'_surjective (normalRelator g) (P.symm a)
  have ha : π w = a := (congrArg P hw).trans (P.apply_symm_apply a)
  rw [← ha]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h w)

/-- The central extension associated to two additive periods splits
exactly when their alternating period sum is zero. -/
theorem central_iff (hp : ∀ a b, p (a*b) = p a + p b)
    (hq : ∀ a b, q (a*b) = q a + q b) :
    (∃ b : Γ → ℂ, ∀ a c, b (a*c) = b a + b c + p a * q c) ↔ S P p q = 0 := by
  let π := QuotientGroup.mk' (normalRelator g)
  have hr : π (relator g) = 1 := by
    change relator g ∈ π.ker
    rw [show π.ker = normalRelator g from QuotientGroup.ker_mk' _]
    exact Subgroup.subset_normalClosure (Set.mem_singleton _)
  constructor
  · rintro ⟨b,hb⟩
    have hb₁ : b 1 = 0 := by
      have h := hb 1 1
      rw [one_mul,additive_one p hp,zero_mul,add_zero] at h
      exact add_left_cancel (show b 1 + b 1 = b 1 + 0 by rw [← h,add_zero])
    let r : Γ →* Heis := {
      toFun := fun a => ⟨p a,q a,b a⟩
      map_one' := Heis.ext (additive_one p hp) (additive_one q hq) hb₁
      map_mul' := fun a c => Heis.ext (hp a c) (hq a c) (hb a c) }
    have h := Heis.relator_value P p q ((r.comp P.toMonoidHom).comp π)
      (fun _ => rfl) (fun _ => rfl)
    rw [MonoidHom.comp_apply,hr,map_one] at h
    exact congrArg Heis.z h.symm
  · intro h
    let r := FreeGroup.lift (fun i : Letter g => Heis.mk (p (edgeGen P i)) (q (edgeGen P i)) 0)
    have hr' : r (relator g) = 1 := by
      rw [Heis.relator_value P p q r (by intro i; simp [r]) (by intro i; simp [r]),h]
      rfl
    have hk : normalRelator g ≤ r.ker := by
      apply Subgroup.normalClosure_le_normal
      intro x hx
      rw [show x = relator g from hx]
      exact hr'
    let d := (QuotientGroup.lift (normalRelator g) r hk).comp P.symm.toMonoidHom
    have hd (i : Letter g) : d (edgeGen P i) =
        ⟨p (edgeGen P i),q (edgeGen P i),0⟩ := by
      change QuotientGroup.lift _ r hk (P.symm (P (π (FreeGroup.of i)))) = _
      rw [P.symm_apply_apply]
      change r (FreeGroup.of i) = _
      simp [r]
    have hx : p = fun a => (d a).x := additive_ext P p _ hp
      (fun a b => congrArg Heis.x (map_mul d a b)) (fun i => (congrArg Heis.x (hd i)).symm)
    have hy : q = fun a => (d a).y := additive_ext P q _ hq
      (fun a b => congrArg Heis.y (map_mul d a b)) (fun i => (congrArg Heis.y (hd i)).symm)
    refine ⟨fun a => (d a).z,fun a c => ?_⟩
    rw [congrFun hx a,congrFun hy c]
    exact congrArg Heis.z (map_mul d a c)

end ComplexFiberBundle.Geometry.PeriodMaps.CupPairing
end
