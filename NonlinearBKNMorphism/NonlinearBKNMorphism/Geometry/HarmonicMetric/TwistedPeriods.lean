import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedSurface

/-!
# Equivalence relation of the split coordinates

The monodromy and ordinary projective scaling account for all
identifications on nonzero homogeneous vectors.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Twisted

open Set Filter Topology Complex Examples DegreeChange
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

variable (u : ℂ)

theorem raw_base (z a b : ℂ) : (product u (raw u z a b)).1 = Square.π z := rfl

theorem raw_cross {z a b c d : ℂ} (h : raw u z a b = raw u z c d) : a*d = c*b := by
  have he := congrArg (product u) h
  rcases eq_or_ne b 0 with rfl | hb <;> rcases eq_or_ne d 0 with rfl | hd
  · simp
  · rw [raw_zero,raw_finite u _ _ _ hd] at he
    exact (OnePoint.coe_ne_infty _ (congrArg Prod.snd he).symm).elim
  · rw [raw_zero,raw_finite u _ _ _ hb] at he
    exact (OnePoint.coe_ne_infty _ (congrArg Prod.snd he)).elim
  · rw [raw_finite u _ _ _ hb,raw_finite u _ _ _ hd] at he
    have h₀ : ρ u z * (a/b) = ρ u z * (c/d) :=
      OnePoint.coe_injective (congrArg Prod.snd he)
    exact (div_eq_div_iff hb hd).mp (mul_left_cancel₀ (ρ_ne u z) h₀)

theorem raw_same {z a b c d : ℂ} (ha : a ≠ 0 ∨ b ≠ 0) (hc : c ≠ 0 ∨ d ≠ 0) :
    raw u z a b = raw u z c d ↔ ∃ t : ℂ, t ≠ 0 ∧ a = t*c ∧ b = t*d := by
  constructor
  · intro h
    have he := raw_cross u h
    rcases eq_or_ne d 0 with rfl | hd
    · have hc' := hc.resolve_right (not_not.mpr rfl)
      have hb : b = 0 := (mul_eq_zero.mp (he.symm.trans (mul_zero _))).resolve_left hc'
      refine ⟨a/c,div_ne_zero (ha.resolve_right (not_not.mpr hb)) hc',?_,?_⟩
      · exact (div_mul_cancel₀ _ hc').symm
      · rw [hb,mul_zero]
    · have hb : b ≠ 0 := by
        rintro rfl
        exact mul_ne_zero (ha.resolve_right (not_not.mpr rfl)) hd (he.trans (mul_zero _))
      refine ⟨b/d,div_ne_zero hb hd,?_,(div_mul_cancel₀ _ hd).symm⟩
      rw [div_mul_eq_mul_div,eq_div_iff hd,he,mul_comm]
  · rintro ⟨t,ht,rfl,rfl⟩
    exact scale u _ _ _ _ ht

theorem lattice_period (m n : ℤ) : (m : ℂ) + n * I ∈ Square.lattice := by
  exact (Square.lattice_iff _).mpr ⟨⟨m,by simp⟩,⟨n,by simp⟩⟩

theorem period (hu : ‖u‖ = 1) (z a b : ℂ) (m n : ℤ) :
    raw u (z+m+n*I) (u^m*a) b = raw u z a b := by
  have h₀ : Square.π (m+n*I) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (lattice_period m n)
  have hm : ρ u (m+n*I) = (u^m)⁻¹ := by
    have h := norm_mul_exp_arg_mul_I u
    rw [hu,ofReal_one,one_mul] at h
    have he : ((m:ℂ) + n*I).re = (m:ℝ) := by simp
    rw [ρ_of_unitary u hu,he,ofReal_intCast,mul_comm,exp_int_mul,neg_mul,mul_comm I,exp_neg,h,inv_zpow]
  have hne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  unfold raw
  rw [add_assoc,map_add,h₀,add_zero,ρ_add,hm,mul_div_assoc,mul_assoc,
    inv_mul_cancel_left₀ (zpow_ne_zero m hne)]

theorem raw_eq_iff (hu : ‖u‖ = 1) {z a b w c d : ℂ}
    (ha : a ≠ 0 ∨ b ≠ 0) (hc : c ≠ 0 ∨ d ≠ 0) :
    raw u z a b = raw u w c d ↔
      ∃ m n : ℤ, w = z + m + n * I ∧ ∃ t : ℂ, t ≠ 0 ∧ u^m * a = t*c ∧ b = t*d := by
  have hne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  constructor
  · intro h
    have hp : Square.π z = Square.π w := congrArg (fun y => (product u y).1) h
    have hl : w-z ∈ Square.lattice := (QuotientAddGroup.eq_zero_iff _).mp
      (show Square.π (w-z) = 0 by rw [map_sub,hp,sub_self])
    obtain ⟨⟨m,hm⟩,⟨n,hn⟩⟩ := (Square.lattice_iff _).mp hl
    have hw : w = z + m + n*I := by
      rw [add_assoc,add_comm,← sub_eq_iff_eq_add]
      apply Complex.ext
      · simpa only [add_re,intCast_re,mul_I_re,intCast_im,neg_zero,add_zero] using hm.symm
      · simpa only [add_im,intCast_im,mul_I_im,intCast_re,zero_add] using hn.symm
    subst w
    refine ⟨m,n,rfl,?_⟩
    exact (raw_same u (ha.imp_left (mul_ne_zero (zpow_ne_zero m hne))) hc).mp
      ((period u hu z a b m n).trans h)
  · rintro ⟨m,n,rfl,ht⟩
    exact (period u hu z a b m n).symm.trans
      ((raw_same u (ha.imp_left (mul_ne_zero (zpow_ne_zero m hne))) hc).mpr ht)

end NonlinearBKNMorphism.Polarized.Jumping.Twisted

