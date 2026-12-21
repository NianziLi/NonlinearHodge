import NonlinearBKNMorphism.Examples.Subfibrations.HiggsComparisonLocal
import NonlinearBKNMorphism.Examples.Subfibrations.HiggsPositive

/-!
# Uniqueness and orthogonality in the nilpotent rank-two example

The local comparison trace is independent of the holomorphic frame.
The compact Hermitian maximum principle makes it constant, hence both
comparison squares vanish. A nonzero nilpotent arrow then forces the
metrics to be proportional. The result extends across the zeros of the
arrow by continuity.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle

open Filter Set Matrix Complex Vanishing
open scoped Matrix ComplexOrder Topology ComplexConjugate ContDiff

variable {S ι : Type*} [TopologicalSpace S]
    {E : Bundle S ι} {H K A B P Q θ : Field ι}

namespace Comparison

def globalTrace (E : Bundle S ι) (H K : Field ι) (x : S) : ℝ :=
  let i := (E.cover x).choose
  comparisonTrace H K i (E.e i x)

theorem globalTrace_eq (hm : E.Metric H) (km : E.Metric K)
    {i : ι} {x : S} (hi : x ∈ (E.e i).source) :
    globalTrace E H K x = comparisonTrace H K i (E.e i x) := by
  let j := (E.cover x).choose
  have hj : x ∈ (E.e j).source := (E.cover x).choose_spec
  have hg : E.g j i x * E.g i j x = 1 :=
    (E.cocycle i j i x hi hj hi).trans (E.identity i x hi)
  exact congrArg Complex.re (rel_change (definite hm ((E.e i).map_source hi))
    (definite hm ((E.e j).map_source hj)) (hm.change j i x hj hi) (km.change j i x hj hi) hg)

theorem smooth_trace (hm : E.Metric H) (km : E.Metric K)
    {i : ι} {z : ℂ} (hz : z ∈ (E.e i).target) :
    ContDiffAt ℝ 2 (comparisonTrace H K i) z :=
  reCLM.contDiff.contDiffAt.comp z ((smooth_comparison hm km hz).trace.of_le (by simp))

theorem globalTrace_continuous (hm : E.Metric H) (km : E.Metric K) :
    Continuous (globalTrace E H K) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨i,hx⟩ := E.cover x
  apply ((smooth_trace hm km ((E.e i).map_source hx)).continuousAt.comp
    ((E.e i).continuousAt hx)).congr_of_eventuallyEq
  exact ((E.e i).open_source.eventually_mem hx).mono fun _ h => globalTrace_eq hm km h

variable [CompactSpace S] [ConnectedSpace S]

theorem constant_trace (hm : E.Metric H) (km : E.Metric K)
    (he : E.Equations θ H A P) (ke : E.Equations θ K B Q) :
    ∃ r : ℝ, 0 < r ∧ ∀ i z, z ∈ (E.e i).target → comparisonTrace H K i z = r := by
  have h : ∃ r, ∀ x, globalTrace E H K x = r := by
    refine compact_hermitian_maximum (E := ℂ) (n := 1)
      (globalTrace_continuous hm km) ?_
    intro p
    obtain ⟨i,hi⟩ := E.cover p
    let b : Module.Basis (Fin 1) ℂ ℂ := Module.Basis.singleton (Fin 1) ℂ
    refine ⟨E.e i,fun _ => b,hi,fun z hz => ?_⟩
    have eg : globalTrace E H K ∘ (E.e i).symm =ᶠ[𝓝 z] comparisonTrace H K i := by
      filter_upwards [(E.e i).open_target.mem_nhds hz] with w hw
      rw [Function.comp_apply,globalTrace_eq hm km ((E.e i).map_target hw),
        (E.e i).right_inv hw]
    refine ⟨(smooth_trace hm km hz).congr_of_eventuallyEq eg,
      fun _ => continuousAt_const,?_⟩
    rw [laplacian,Fintype.sum_unique,levi_congr eg,show b default = 1 by simp [b],
      comparison_levi hm km he ke hz]
    exact mul_nonneg (by norm_num) (add_nonneg
      (square_control (definite hm hz) (definite km hz) _).1
      (square_control (definite hm hz) (definite km hz) _).1)
  obtain ⟨r,hr⟩ := h
  have hloc (i : ι) (z : ℂ) (hz : z ∈ (E.e i).target) : comparisonTrace H K i z = r := by
    have t := hr ((E.e i).symm z)
    rwa [globalTrace_eq hm km ((E.e i).map_target hz), (E.e i).right_inv hz] at t
  refine ⟨r,?_,hloc⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨i,hx⟩ := E.cover x
  have hz := (E.e i).map_source hx
  rw [← hloc i _ hz]
  exact trace_pos (definite hm hz) (definite km hz)

theorem commute (hm : E.Metric H) (km : E.Metric K)
    (he : E.Equations θ H A P) (ke : E.Equations θ K B Q)
    {i : ι} {z : ℂ} (hz : z ∈ (E.e i).target) :
    θ i z * rel (H i z) (K i z) = rel (H i z) (K i z) * θ i z := by
  obtain ⟨r,_,hr⟩ := constant_trace hm km he ke
  have hs := levi_of_constant (((E.e i).open_target.eventually_mem hz).mono
    (fun w hw => hr i w hw) : comparisonTrace H K i =ᶠ[𝓝 z] fun _ => r) 1
  rw [comparison_levi hm km he ke hz] at hs
  have hp := definite hm hz
  have hq := definite km hz
  have h₁ := (square_control hp hq (B i z - A i z)).1
  have h₂ := square_control hp hq (P i z - Q i z)
  have hzero := h₂.2.mp (by linarith [h₂.1])
  rw [← sub_eq_zero, ← adjoints hp hq (he.adjoint i z hz) (ke.adjoint i z hz), hzero]
  simp

end Comparison

namespace Arrow
open Comparison
variable [CompactSpace S] [ConnectedSpace S] (u : E.Arrow)

/-- The uniqueness assertion in Example 4.22, independent of any
existence or correspondence theorem. -/
theorem proportional (h : E.Split) (hu : u.Nonzero) (hh : E.Harmonic u.θ H)
    (hk : E.Harmonic u.θ K) : E.Proportional H K := by
  obtain ⟨hm,A,P,he⟩ := hh
  obtain ⟨km,B,Q,ke⟩ := hk
  obtain ⟨r,hr,ht⟩ := constant_trace hm km he ke
  refine ⟨r/2,half_pos hr, ?_⟩
  intro i z hz
  have equal (w : ℂ) (hw : w ∈ (E.e i).target) (hφ : u.φ i w ≠ 0) :
      K i w = ((r/2 : ℝ) : ℂ) • H i w := by
    have eq := scalar_of_commute hφ (definite hm hw) (definite km hw)
      (commute hm km he ke hw)
    rw [← ht i w hw,Complex.coe_smul]
    exact eq
  ext a b
  by_contra hn
  have h₁ := (km.smooth i z hz a b).continuousAt
  have h₂ := (continuousAt_const (y := ((r / 2 : ℝ) : ℂ))).mul
    (hm.smooth i z hz a b).continuousAt
  have hn' : K i z a b ≠ ((r / 2 : ℝ) : ℂ) * H i z a b := hn
  have hne := (h₁.sub h₂).eventually_ne (sub_ne_zero.mpr hn')
  let x := (E.e i).symm z
  have hx : x ∈ (E.e i).source := (E.e i).map_target hz
  have hxz : E.e i x = z := (E.e i).right_inv hz
  have hx' : x ∈ interior u.zeros := by
    rw [mem_interior_iff_mem_nhds]
    have ht' : Tendsto (E.e i) (𝓝 x) (𝓝 z) := by
      rw [← hxz]
      exact (E.e i).continuousAt hx
    filter_upwards [(E.e i).open_source.mem_nhds hx,ht'.eventually hne] with y hy hny
    apply (u.zero_iff h hy).mpr
    by_contra hφ
    exact hny (sub_eq_zero.mpr (congrFun (congrFun (equal _ ((E.e i).map_source hy) hφ) a) b))
  rw [u.empty_interior h hu] at hx'
  exact hx'

theorem diagonal_of_harmonic (h : E.Split) (hu : u.Nonzero) (hh : E.Harmonic u.θ H) :
    Diagonal E H := u.diagonal h hh fun _ => u.proportional h hu hh

end Arrow
end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle
