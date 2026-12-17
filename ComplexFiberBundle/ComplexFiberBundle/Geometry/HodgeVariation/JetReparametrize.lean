import ComplexFiberBundle.Geometry.HodgeVariation.GaugeSobolevInverse
import ComplexFiberBundle.Geometry.HodgeVariation.LocalLpOverlap
import ComplexFiberBundle.Geometry.HodgeVariation.FlatSectionLimits
import Batteries.Tactic.OpenPrivate

noncomputable section
open Complex LieAlgebra Filter Set MeasureTheory
open scoped Topology ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation
open OrbitDefect.CompactJet SmoothKernel CurveStokes
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open private scalar_l2_change from ComplexFiberBundle.Geometry.HodgeVariation.LocalLpOverlap

namespace OrbitDefect.CompactJet.JetBound

variable {U V : Set ℂ} {k : ℕ} {f : ℕ → ℂ → ℂ}

private theorem real_parts (d : ℂ →L[ℝ] ℂ) (a : ℂ) :
    (a.re : ℂ) * d 1 + (a.im : ℂ) * d I = d a := by
  have ha : a.re • (1 : ℂ) + a.im • I = a := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  conv_rhs => rw [← ha,map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul]

private theorem vary_direction (hU : IsOpen U) (f : ℕ → ℂ → ℂ)
    (T a : ℂ → ℂ)
    (h₁' : JetBound U k (fun n z => fderiv ℝ (f n) (T z) 1))
    (h₂' : JetBound U k (fun n z => fderiv ℝ (f n) (T z) I))
    (ha : ∀ z ∈ U, ContDiffAt ℝ ∞ a z) :
    JetBound U k (fun n z => fderiv ℝ (f n) (T z) (a z)) := by
  have A : ∀ z ∈ U, ContDiffAt ℝ ∞ (fun w => ((a w).re : ℂ)) z :=
    fun z hz => ofRealCLM.contDiff.contDiffAt.comp z
      (reCLM.contDiff.contDiffAt.comp z (ha z hz))
  have B : ∀ z ∈ U, ContDiffAt ℝ ∞ (fun w => ((a w).im : ℂ)) z :=
    fun z hz => ofRealCLM.contDiff.contDiffAt.comp z
      (imCLM.contDiff.contDiffAt.comp z (ha z hz))
  exact ((h₁'.mul hU A).add (h₂'.mul hU B) hU).congr hU
    (fun _ _ _ => real_parts _ _)

private theorem read_order_zero (T : OpenPartialHomeomorph ℂ ℂ)
    (hs : U ⊆ T.source) (hi : MapsTo T U V)
    (hd : ∀ z ∈ U, ContDiffAt ℝ ∞ T z)
    (hd' : ∀ z ∈ T.target, ContDiffAt ℝ 1 T.symm z)
    (hf : JetBound V k f) :
    JetBound U 0 (fun n => f n ∘ T) := by
  apply of_order_zero fun n z hz => (hf.1 n _ (hi hz)).comp z (hd z hz)
  intro K hK hKU
  have hKT := hKU.trans hs
  have hTV := image_subset_iff.mpr (hi.mono_left hKU)
  have hK' := hK.image_of_continuousOn (T.continuousOn.mono hKT)
  obtain ⟨C,hC,h⟩ := scalar_l2_change T hK hKT hd'
    (continuousOn_const (c := (1 : ℂ)))
  obtain ⟨D,hD⟩ := hf.order_zero _ hK' hTV
  refine ⟨C * D,fun n => ?_⟩
  have he := h (f n) (fun z hz =>
    (hf.1 n z (hTV hz)).continuousAt.continuousWithinAt)
  simp only [mul_one] at he
  exact he.trans (mul_le_mul_of_nonneg_left (hD n) hC)

/-- A smooth change of curve parameter preserves simultaneous bounds
for all real spatial derivatives up to a fixed order. -/
theorem reparametrize (T : OpenPartialHomeomorph ℂ ℂ)
    (hU : IsOpen U) (hs : U ⊆ T.source) (hi : MapsTo T U V)
    (hd : ∀ z ∈ U, ContDiffAt ℝ ∞ T z)
    (hd' : ∀ z ∈ T.target, ContDiffAt ℝ 1 T.symm z)
    (hf : JetBound V k f) :
    JetBound U k (fun n => f n ∘ T) := by
  induction k generalizing f with
  | zero => exact read_order_zero T hs hi hd hd' hf
  | succ k ih =>
    apply succ (read_order_zero T hs hi hd hd' hf)
    intro v
    let a (z : ℂ) := fderiv ℝ T z v
    have ha (z) (hz : z ∈ U) : ContDiffAt ℝ ∞ a z := spatial_smooth (hd z hz) [v]
    apply (vary_direction hU f T a (ih (hf.first 1)) (ih (hf.first I)) ha).congr hU
    intro n z hz
    rw [fderiv_comp z ((hf.1 n _ (hi hz)).differentiableAt (by simp))
      ((hd z hz).differentiableAt (by simp))]
    rfl


private def add_axis (r : Index k) (b : Bool) : Index (k+1) :=
  ⟨⟨r.1.val+1,Nat.succ_lt_succ r.1.isLt⟩,Fin.snoc r.2 b⟩

private theorem dirs_add_axis (r : Index k) (b : Bool) :
    dirs (add_axis r b) = dirs r ++ [if b then (1 : ℂ) else I] := by
  simp only [dirs,add_axis]
  rw [List.ofFn_succ']
  simp only [Fin.snoc_castSucc,Fin.snoc_last,List.concat_eq_append]

/-- The two real coordinate axes already suffice to control all iterated
directional derivatives. -/
theorem of_axes (hU : IsOpen U) (hs : ∀ n z, z ∈ U → ContDiffAt ℝ ∞ (f n) z)
    (h : ∀ r : Index k, ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ n,
      lpNorm (spatial (dirs r) (f n)) 2 (volume.restrict K) ≤ C) :
    JetBound U k f := by
  induction k generalizing f with
  | zero => exact of_order_zero hs (h ⟨0,fun _ => false⟩)
  | succ k ih =>
    have h₀ : JetBound U 0 f := of_order_zero hs (h ⟨0,fun _ => false⟩)
    apply succ h₀
    intro v
    have hb (b : Bool) :
        JetBound U k (fun n z => fderiv ℝ (f n) z (if b then (1 : ℂ) else I)) := by
      apply ih (fun n z hz => spatial_smooth (hs n z hz) [if b then (1 : ℂ) else I])
      intro r
      have h' := h (add_axis r b)
      simp only [dirs_add_axis, spatial_append] at h'
      exact h'
    exact vary_direction hU f id (fun _ => v) (hb true) (hb false)
      (fun _ _ => contDiffAt_const)

theorem of_neighborhoods
    (hs : ∀ n z, z ∈ U → ContDiffAt ℝ ∞ (f n) z)
    (h : ∀ z ∈ U, ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧ JetBound V k f) :
    JetBound U k f := by
  refine ⟨hs,?_⟩
  intro l hl D hD hDU
  refine lp_compact_bound (fun n => spatial l (f n))
    (fun n z hz => (spatial_smooth (hs n z hz) l).continuousAt.continuousWithinAt) hD ?_
  intro z hz
  obtain ⟨V,hV,hz',hVU,hb⟩ := h z (hDU hz)
  obtain ⟨K,hK,hzK,hKV⟩ := exists_compact_subset hV hz'
  exact ⟨K,mem_interior_iff_mem_nhds.mp hzK,hK,hKV.trans hVU,hb.2 l hl K hK hKV⟩

end OrbitDefect.CompactJet.JetBound

end ComplexFiberBundle.Geometry.HodgeVariation
end
