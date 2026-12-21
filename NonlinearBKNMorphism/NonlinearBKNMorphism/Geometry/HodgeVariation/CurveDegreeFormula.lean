import NonlinearBKNMorphism.Geometry.HodgeVariation.CutLogPotential
import NonlinearBKNMorphism.Geometry.HodgeVariation.CurvaturePositivity
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

namespace ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature

open SurfaceMarking

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (h : ComplexAtlas X)

local notation "c" => chartAt ℂ


open private atlasIntegral_add atlasIntegral_smul finitePartition from
  NonlinearBKNMorphism.Geometry.HodgeVariation.HiggsHamiltonianDescent

variable [T2Space X] [CompactSpace X]


/-- Integral of the smooth part of a logarithmic potential on a compact complex curve.
The sum includes all logarithmic orders, with zeros and poles counted with opposite signs. -/
theorem degree_formula {A : Type*} (U : AtlasPartition (charts h) A)
    (B : Finset X) {n : X → ℤ}
    (hn : ∀ x, n x ≠ 0 → x ∈ B) (φ : X → ℝ) (ψ : X → ℂ → ℝ)
    (hs : ∀ x, ∀ᶠ z in 𝓝 (c x x), ContDiffAt ℝ ∞ (ψ x) z)
    (he : ∀ x, ∀ᶠ z in 𝓝 (c x x), z ≠ c x x ∨ n x = 0 →
      φ ((c x).symm z) = ψ x z + (n x : ℝ) * Real.log (‖z - c x x‖ ^ 2)) :
    ∃ D, Density h D ∧ (∀ x, D x (c x x) = lap (ψ x) (c x x)) ∧
      atlasIntegral U D = -(Real.pi : ℂ) * ((∑ x ∈ B, n x : ℤ) : ℂ) := by
  classical
  induction B using Finset.induction_on generalizing n φ ψ with
  | empty =>
    have hn0 (x : X) : n x = 0 := by
      by_contra hx
      exact Finset.notMem_empty x (hn x hx)
    have hφ (x : X) : φ ∘ (c x).symm =ᶠ[𝓝 (c x x)] ψ x := by
      filter_upwards [he x] with z hz
      simpa only [Function.comp_apply,hn0,Int.cast_zero,zero_mul,add_zero] using hz (Or.inr (hn0 x))
    have hu (x : X) : SmoothPotential φ x := by
      filter_upwards [hs x,(hφ x).eventuallyEq_nhds] with z hz he'
      exact hz.congr_of_eventuallyEq he'
    obtain ⟨hD,hi⟩ := global_lap_stokes h U hu
    refine ⟨_,hD,fun x => lap_congr (hφ x),?_⟩
    simpa only [Finset.sum_empty,Int.cast_zero,mul_zero] using hi
  | @insert y B hy ih =>
    obtain ⟨u,E,hu,hE⟩ := log_cut h U y
    let r : ℝ := -(n y : ℝ)
    let n' := fun x => if x = y then (0 : ℤ) else n x
    let φ' := fun x => if x = y then ψ y (c y y) else φ x + r * u x
    let ψ' := fun x => if x = y then ψ y else fun z => ψ x z + r * u ((c x).symm z)
    have hn' (x : X) (hx : n' x ≠ 0) : x ∈ B := by
      by_cases hxy : x = y
      · exact False.elim (hx (ite_eq_left hxy))
      · have h' : n' x = n x := ite_eq_right hxy
        exact (Finset.mem_insert.mp (hn x (h'.symm.trans_ne hx))).resolve_left hxy
    have hs' (x : X) : ∀ᶠ z in 𝓝 (c x x), ContDiffAt ℝ ∞ (ψ' x) z := by
      by_cases hx : x = y
      · subst x
        simpa only [ψ',ite_true] using hs y
      · simp only [ψ',ite_eq_right hx]
        filter_upwards [hs x,hu.smooth x hx] with z hz hw
        exact hz.add (contDiffAt_const.mul hw)
    have he' (x : X) : ∀ᶠ z in 𝓝 (c x x), z ≠ c x x ∨ n' x = 0 →
        φ' ((c x).symm z) = ψ' x z + (n' x : ℝ) * Real.log (‖z - c x x‖ ^ 2) := by
      have hx := mem_chart_source ℂ x
      by_cases hxy : x = y
      · subst x
        filter_upwards [he y,hu.germ,(c y).open_target.mem_nhds ((c y).map_source hx)]
          with z hz hg ht
        intro _
        simp only [n',ψ',ite_true,Int.cast_zero,zero_mul,add_zero]
        by_cases hz' : z = c y y
        · subst z
          simp only [φ',(c y).left_inv hx,ite_true]
        · have hnz : (c y).symm z ≠ y :=
            fun ha => hz' (((c y).right_inv ht).symm.trans (congrArg (c y) ha))
          change u ((c y).symm z) = _ at hg
          simp only [φ',ite_eq_right hnz,hz (Or.inl hz'),hg,r]
          ring
      · have hnz := ((c x).left_inv hx).trans_ne hxy
        filter_upwards [he x,((c x).symm.continuousAt ((c x).map_source hx)).eventually_ne hnz]
          with z hz hz'
        simp only [n',ψ',φ',ite_eq_right hxy,ite_eq_right hz']
        intro hx'
        rw [hz hx']
        ring
    obtain ⟨D,hD,hval,hint⟩ := ih hn' φ' ψ' hs' he'
    have hme (i : X) (z : ℂ) (hz : z ∈ (c i).target) :
        ContDiffAt ℝ ∞ (((n y : ℂ) • E) i) z :=
      contDiffAt_const.mul (hu.density.2 i z hz)
    refine ⟨D + (n y : ℂ) • E,⟨?_,?_⟩,?_,?_⟩
    · intro i k x hi hk
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hD.1 i k x hi hk,
        hu.density.1 i k x hi hk]
      ring
    · exact fun i z hz => (hD.2 i z hz).add (hme i z hz)
    · intro x
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hval]
      by_cases hx : x = y
      · subst x
        simp only [ψ',ite_true,hu.center,mul_zero,add_zero]
      · have hw := hu.smooth x hx
        have hru : ∀ᶠ z in 𝓝 (c x x), ContDiffAt ℝ ∞ (fun w => r * (u ∘ (c x).symm) w) z :=
          hw.mono fun _ hz => contDiffAt_const.mul hz
        simp only [ψ',ite_eq_right hx,hu.away x hx]
        change lap (fun w => ψ x w + r * (u ∘ (c x).symm) w) (c x x) +
          (n y : ℂ) * lap (u ∘ (c x).symm) (c x x) = _
        rw [lap_add (hs x) hru,lap_const_mul r hw]
        simp only [r,ofReal_neg,ofReal_intCast]
        ring
    · have heq : ∑ x ∈ B, n' x = ∑ x ∈ B, n x := by
        refine Finset.sum_congr rfl fun x hx => ite_eq_right ?_
        exact fun h' => hy (h' ▸ hx)
      rw [atlasIntegral_add U _ _ hD.2 hme,atlasIntegral_smul,hint,hE,heq,
        Finset.sum_insert hy,Int.cast_add]
      ring

include h in
/-- Subharmonicity of every smooth local part forces nonpositive total order.
At degree zero the smooth mixed derivative has zero real part everywhere. -/
theorem degree_nonpos (B : Finset X) {n : X → ℤ}
    (hn : ∀ x, n x ≠ 0 → x ∈ B) (φ : X → ℝ) (ψ : X → ℂ → ℝ)
    (hs : ∀ x, ∀ᶠ z in 𝓝 (c x x), ContDiffAt ℝ ∞ (ψ x) z)
    (he : ∀ x, ∀ᶠ z in 𝓝 (c x x), z ≠ c x x ∨ n x = 0 →
      φ ((c x).symm z) = ψ x z + (n x : ℝ) * Real.log (‖z - c x x‖ ^ 2))
    (hp : ∀ x, 0 ≤ (lap (ψ x) (c x x)).re) :
    (∑ x ∈ B, n x) ≤ 0 ∧
      ((∑ x ∈ B, n x) = 0 → ∀ x, (lap (ψ x) (c x x)).re = 0) := by
  obtain ⟨⟨s,U⟩⟩ := finitePartition (charts h)
  obtain ⟨D,hd,hval,hint⟩ := degree_formula h U B hn φ ψ hs he
  obtain ⟨hi,hzero⟩ := atlasIntegral_nonneg_zero h U hd (fun x => by rw [hval]; exact hp x)
  constructor
  · rw [hint,neg_mul,neg_re,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
      Complex.intCast_re] at hi
    have hn0 : ((∑ x ∈ B, n x : ℤ) : ℝ) ≤ 0 := by
      by_contra! ha
      exact not_lt_of_ge hi (neg_neg_of_pos (mul_pos Real.pi_pos ha))
    exact_mod_cast hn0
  · intro hn0 x
    rw [← hval]
    apply hzero _ x
    rw [hint,hn0,Int.cast_zero,mul_zero,zero_re]

end ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature
end
