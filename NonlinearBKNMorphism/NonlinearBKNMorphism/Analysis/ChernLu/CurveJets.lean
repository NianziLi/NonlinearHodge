import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Finite jets at a zero of a differential

The Taylor remainder is obtained by successive division by the
coordinate. Uniqueness of the coefficients only needs a continuous
remainder, which is important for the smooth Dolbeault quotient.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.Curve.Jets

open Filter Topology
variable {n : ℕ} {p : ℂ}

def poly (p : ℂ) (a : Fin n → ℂ) (z : ℂ) := ∑ i, a i * (z - p) ^ i.val

theorem split (a : Fin (n+1) → ℂ) (p z : ℂ) :
    poly p a z = a 0 + (z-p) * poly p (fun i : Fin n => a i.succ) z := by
  rw [poly,Fin.sum_univ_succ,poly,Finset.mul_sum]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring

theorem exists_poly (n : ℕ) {f : ℂ → ℂ} (h : AnalyticAt ℂ f p) :
    ∃ (a : Fin n → ℂ) (u : ℂ → ℂ), AnalyticAt ℂ u p ∧
      ∀ᶠ z in 𝓝 p, f z = poly p a z + (z-p)^n * u z := by
  induction n generalizing f with
  | zero => exact ⟨Fin.elim0,f,h,Eventually.of_forall fun _ => by simp [poly]⟩
  | succ n ih =>
    obtain ⟨a,u,hu,he⟩ := ih (h.dslope p)
    refine ⟨Fin.cons (f p) a,u,hu,?_⟩
    filter_upwards [he] with z hz
    have hr := sub_smul_dslope f p z
    rw [smul_eq_mul,hz] at hr
    rw [split]
    simp only [Fin.cons_zero,Fin.cons_succ]
    rw [pow_succ]
    linear_combination -hr

theorem unique {a : Fin n → ℂ} {u : ℂ → ℂ} (hu : ContinuousAt u p)
    (he : ∀ᶠ z in 𝓝[≠] p, poly p a z = (z-p)^n * u z) :
    ∀ i, a i = 0 := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    have ht : Tendsto (poly p a) (𝓝[≠] p) (𝓝 (poly p a p)) :=
      (show ContinuousAt (poly p a) p by unfold poly; fun_prop).continuousWithinAt
    have hr : ContinuousAt (fun z => (z-p)^(n+1) * u z) p :=
      (((continuousAt_id.sub continuousAt_const).pow _).mul hu)
    have hz := tendsto_nhds_unique_of_eventuallyEq ht hr.continuousWithinAt.tendsto he
    have h0 : a 0 = 0 := by simpa [split] using hz
    have hh : ∀ᶠ z in 𝓝[≠] p, poly p (fun i : Fin n => a i.succ) z = (z-p)^n * u z := by
      filter_upwards [he,self_mem_nhdsWithin] with z h hzp
      rw [split,h0,zero_add,pow_succ',mul_assoc] at h
      exact mul_left_cancel₀ (sub_ne_zero.mpr hzp) h
    exact Fin.cases h0 (ih hh)

end NonlinearBKNMorphism.ChernLu.Normal.Curve.Jets
