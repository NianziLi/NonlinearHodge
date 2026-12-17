import Mathlib
import ComplexFiberBundle.Geometry.HodgeVariation.WeakBarData
import ComplexFiberBundle.Geometry.Mabuchi.SmoothOfBoundedDiff

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open ComplexFiberBundle.Analysis.Elliptic.Bessel

variable {U : Set ℂ} {u f g : ℂ → ℂ}

variable {k : ℕ}

/-- Ordered independent real difference quotients along the two coordinate directions. -/
def barDiff : List (Fin 2 × ℝ) → (ℂ → ℂ) → ℂ → ℂ
  | [], u => u
  | p::l, u => diffC (basisOneI p.1) p.2 (barDiff l u)

theorem barDiff_add (l : List (Fin 2 × ℝ)) : barDiff l (u+f) = barDiff l u + barDiff l f := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    funext z
    simp only [barDiff,ih,diffC,Pi.add_apply,smul_sub,smul_add]
    abel

theorem barDiff_conj (l : List (Fin 2 × ℝ)) :
    barDiff l (fun z => conj (u z)) = fun z => conj (barDiff l u z) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    funext z
    simp [barDiff,ih,diffC]

theorem barDiff_component (l : List (Fin 2 × ℝ)) (L : ℂ →L[ℝ] ℝ) :
    diff basisOneI l (fun z => L (u z)) = fun z => L (barDiff l u z) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    funext z
    simp only [diff,ih,D,barDiff,diffC,map_smul,map_sub,smul_eq_mul]

/-- Uniform bounds on all lists of differences up to a fixed order. -/
structure BarEstimate (k : ℕ) (u : ℂ → ℂ) : Prop where
  compact : HasCompactSupport u
  bounds : ∃ B : ℝ, ∀ l : List (Fin 2 × ℝ), l.length ≤ k →
    MemLp (barDiff l u) 2 volume ∧ lpNorm (barDiff l u) 2 volume ≤ B

theorem BarEstimate.memLp (hu : BarEstimate k u) : MemLp u 2 volume := by
  obtain ⟨_,hb⟩ := hu.bounds
  exact (hb [] (Nat.zero_le _)).1

theorem BarEstimate.start (hc : HasCompactSupport u) (hu : MemLp u 2 volume) :
    BarEstimate 0 u := by
  refine ⟨hc,lpNorm u 2 volume,fun l hl => ?_⟩
  have : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
  subst l
  exact ⟨hu,le_rfl⟩

theorem BarEstimate.add (hu : BarEstimate k u) (hf : BarEstimate k f) :
    BarEstimate k (u+f) := by
  obtain ⟨A,hA⟩ := hu.bounds
  obtain ⟨B,hB⟩ := hf.bounds
  refine ⟨hu.compact.add hf.compact,A+B,fun l hl => ?_⟩
  rw [barDiff_add]
  exact ⟨(hA l hl).1.add (hB l hl).1,(lpNorm_add_le (hA l hl).1 (by norm_num)).trans
    (add_le_add (hA l hl).2 (hB l hl).2)⟩

theorem BarEstimate.sum {ι : Type} {F : ι → ℂ → ℂ}
    (hf : ∀ i, BarEstimate k (F i)) (s : Finset ι) : BarEstimate k (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine ⟨HasCompactSupport.zero,0,fun l hl => ?_⟩
    clear hl
    have hz : barDiff l 0 = 0 := by
      induction l with
      | nil => rfl
      | cons p l ih => funext z; simp [barDiff,ih,diffC]
    rw [hz]
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a).add ih

theorem BarEstimate.conjugate (hu : BarEstimate k u) :
    BarEstimate k (fun z => conj (u z)) := by
  obtain ⟨A,hA⟩ := hu.bounds
  have hc : HasCompactSupport (fun z => conj (u z)) := by
    apply IsCompact.of_isClosed_subset hu.compact (isClosed_tsupport _)
    exact tsupport_comp_subset (g := fun z : ℂ => conj z) (by simp) _
  refine ⟨hc,A,fun l hl => ?_⟩
  rw [barDiff_conj]
  obtain ⟨hm,ha⟩ := hA l hl
  have hm' : MemLp (fun z => conj (barDiff l u z)) 2 volume :=
    hm.of_le (Complex.conjCLE.continuous.comp_aestronglyMeasurable hm.aestronglyMeasurable)
      (Eventually.of_forall fun _ => by simp)
  refine ⟨hm',?_⟩
  rw [← lpNorm_norm hm'.aestronglyMeasurable]
  simpa only [norm_conj,lpNorm_norm hm.aestronglyMeasurable] using ha

theorem smooth_component_of_barEstimate (H : ∀ k, BarEstimate k u)
    (L : ℂ →L[ℝ] ℝ) (hl : ∀ z, ‖L z‖ ≤ ‖z‖) :
    ∃ v : ℂ → ℝ, ContDiff ℝ ∞ v ∧ (fun z => L (u z)) =ᵐ[volume] v := by
  have hc : HasCompactSupport (fun z => L (u z)) := by
    apply IsCompact.of_isClosed_subset (H 0).compact (isClosed_tsupport _)
    exact tsupport_comp_subset (g := L) (map_zero L) _
  have hm := (H 0).memLp
  have hm' : MemLp (fun z => L (u z)) 2 volume := hm.of_le
    (L.continuous.comp_aestronglyMeasurable hm.aestronglyMeasurable) (Eventually.of_forall fun _ => hl _)
  apply smooth_of_boundedDiff basisOneI volume _ hc hm'
  intro k
  obtain ⟨B,hB⟩ := (H k).bounds
  refine ⟨B,fun l h _ => ?_⟩
  rw [barDiff_component]
  obtain ⟨hm'',hb⟩ := hB l h
  exact (lpNorm_mono_real hm''.norm (fun _ => hl _)).trans
    (by rw [lpNorm_norm hm''.aestronglyMeasurable]; exact hb)

theorem smooth_of_barEstimate (H : ∀ k, BarEstimate k u) :
    ∃ v : ℂ → ℂ, ContDiff ℝ ∞ v ∧ u =ᵐ[volume] v := by
  obtain ⟨a,ha,ea⟩ := smooth_component_of_barEstimate H reCLM
    (fun z => by simpa only [Real.norm_eq_abs,reCLM_apply] using abs_re_le_norm z)
  obtain ⟨b,hb,eb⟩ := smooth_component_of_barEstimate H imCLM
    (fun z => by simpa only [Real.norm_eq_abs,imCLM_apply] using abs_im_le_norm z)
  refine ⟨fun z => (a z : ℂ) + (b z : ℂ)*I,
    (ofRealCLM.contDiff.comp ha).add ((ofRealCLM.contDiff.comp hb).mul contDiff_const),?_⟩
  filter_upwards [ea,eb] with z hz hz'
  rw [← hz, ← hz']
  exact (re_add_im _).symm

end ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
end
