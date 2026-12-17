import ComplexFiberBundle.Geometry.PeriodMaps.ReesHorizontal

/-!
The normalized Čech data are the flat numerator c and the line logarithm b.
The relation p(c) = t b does not discard the line class at t = 0. It yields
an everywhere invertible chart, without dividing by the parameter.
-/
noncomputable section
open Set Filter Topology
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
namespace ComplexFiberBundle.Geometry.PeriodMaps.Rees
variable {k : ℕ}


variable (a : HodgeFiber k)

abbrev Incidence (t : ℂ) := {u : H k × D k // a.p u.1 = t • u.2}

def numerator (t : ℂ) (z : Pair k) : H k := -a.j z.1 + t • a.t z.2

theorem numerator_p (t : ℂ) (z : Pair k) : a.p (numerator a t z) = t • z.2 := by
  rw [numerator,map_add,map_neg,a.pj,neg_zero,zero_add,map_smul,a.pt]

theorem numerator_r (t : ℂ) (z : Pair k) : a.r (numerator a t z) = -z.1 := by
  rw [numerator,map_add,map_neg,a.rj,map_smul,rt,smul_zero,add_zero]

def chart (t : ℂ) : Pair k ≃ Incidence a t where
  toFun z := ⟨(numerator a t z,z.2),numerator_p a t z⟩
  invFun v := (-(a.r v.val.1),v.val.2)
  left_inv z := by
    change (-a.r (numerator a t z),z.2) = z
    rw [numerator_r,neg_neg]
  right_inv v := by
    apply Subtype.ext
    change (numerator a t (-(a.r v.val.1),v.val.2),v.val.2) = v.val
    have e := a.decompose v.val.1
    rw [v.property,map_smul] at e
    simp only [numerator,map_neg,neg_neg,← e]

theorem numerator_decode {t : ℂ} (ht : t ≠ 0) (z : Pair k) :
    t⁻¹ • numerator a t z = decode a t (signed z) := by
  rw [numerator,decode_apply,smul_add,smul_smul,inv_mul_cancel₀ ht,one_smul]
  simp only [signed,map_neg]

theorem numerator_zero (z : Pair k) : numerator a 0 z = -a.j z.1 := by
  simp [numerator]

/-- The underlying change of logarithm translates b by p(n) and the
numerator by t n. This is equivalent to the full Rees lattice relation. -/
theorem incidence_eq (t : ℂ) (v w : Incidence a t) :
    orbit a t (signed ((chart a t).symm v)) = orbit a t (signed ((chart a t).symm w)) ↔
      ∃ n : ZVec k, w.val.1 = v.val.1 + t • integerIn k n ∧
        w.val.2 = v.val.2 + a.p (integerIn k n) := by
  rw [orbit_eq]
  change (∃ n : ZVec k, (- -a.r w.val.1,w.val.2) =
    (- -a.r v.val.1,v.val.2) + translation a t n) ↔ _
  simp only [neg_neg,translation_apply,Prod.ext_iff,Prod.fst_add,Prod.snd_add]
  refine exists_congr fun n => and_congr_left fun hb => ?_
  constructor
  · intro h
    have e : a.p w.val.1 = a.p (v.val.1 + t • integerIn k n) := by
      rw [w.property,hb,smul_add,map_add,map_smul,v.property]
    have e' : a.r w.val.1 = a.r (v.val.1 + t • integerIn k n) := by
      rw [map_add,map_smul,h]
    exact (a.decompose _).trans (by rw [e,e',← a.decompose])
  · intro h
    rw [h,map_add,map_smul]

theorem incidence_zero (v : Incidence a 0) :
    v.val.1 = -a.j ((chart a 0).symm v).1 := by
  have h := congrArg (fun w : Incidence a 0 => w.val.1) ((chart a 0).apply_symm_apply v)
  exact h.symm.trans (numerator_zero a _)

theorem incidence_punctured {t : ℂ} (ht : t ≠ 0) (v : Incidence a t) :
    decode a t (signed ((chart a t).symm v)) = t⁻¹ • v.val.1 := by
  have h := congrArg (fun w : Incidence a t => w.val.1) ((chart a t).apply_symm_apply v)
  rw [← numerator_decode a ht]
  exact congrArg (t⁻¹ • ·) h

end ComplexFiberBundle.Geometry.PeriodMaps.Rees
end
