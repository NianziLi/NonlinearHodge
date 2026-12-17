import ComplexFiberBundle.Geometry.PeriodMaps.TConnectionLift
import ComplexFiberBundle.Geometry.PeriodMaps.IntegralGauge

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.TConnection

open LocalSheaf Flat RelativeDifferential ZeroHiggs
open ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurve

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)
  {V : Opens S}

open ScalarHiggs

variable {t : S → ℂ} {U : Opens S} {ι : U ≤ V} {L : Line hf V}
    {a a' : Logarithms hf U}

/-- Compare two logarithmic presentations using local logarithms of
the actual changes between their original line frames. -/
structure Comparison (R : RefinedLog hf ι L a) (R' : RefinedLog hf ι L a') where
  I : Type
  patch : I → Opens X
  cover : ∀ z, z ∈ preOpen hf.continuous U → ∃ i, z ∈ patch i
  p : I → a.I
  q : I → a'.I
  left : ∀ i, patch i ≤ a.patch (p i)
  right : ∀ i, patch i ≤ a'.patch (q i)
  g : I → X → ℂ
  hol : ∀ i z, z ∈ patch i → g i ∈ oxCoeff D X z
  exp : ∀ i z, expUnit (g i z) = L.val (R.r (p i)) (R'.r (q i)) z

theorem comparison_exists (R : RefinedLog hf ι L a) (R' : RefinedLog hf ι L a') :
    Nonempty (Comparison hf R R') := by
  classical
  let W := preOpen hf.continuous U
  let p (z : W) := pick a z.val z.property
  let q (z : W) := pick a' z.val z.property
  have hp (z : W) : z.val ∈ a.patch (p z) := pick_mem a z.val z.property
  have hq (z : W) : z.val ∈ a'.patch (q z) := pick_mem a' z.val z.property
  have loc (z : W) : ∃ (g : X → ℂ) (B : Opens X), z.val ∈ B ∧
      B ≤ a.patch (p z) ∧ B ≤ a'.patch (q z) ∧
      (∀ y ∈ B, g ∈ oxCoeff D X y) ∧
      ∀ y, expUnit (g y) = L.val (R.r (p z)) (R'.r (q z)) y := by
    obtain ⟨g,hg,eg⟩ := L.reg _ _ z.val (pre_le hf.continuous ι z.property)
      (R.sub _ (hp z)) (R'.sub _ (hq z))
    have h' : ∀ᶠ y in 𝓝 z.val, g ∈ oxCoeff D X y :=
      (show ∀ᶠ y in 𝓝 z.val, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ g y from hg).eventually_nhds
    obtain ⟨B,hB,ho,hm⟩ := mem_nhds_iff.mp (h'.and
      (((a.patch (p z)).isOpen.eventually_mem (hp z)).and
        ((a'.patch (q z)).isOpen.eventually_mem (hq z))))
    exact ⟨g,⟨B,ho⟩,hm,fun _ h => (hB h).2.1,fun _ h => (hB h).2.2,
      fun _ h => (hB h).1,fun y => congrFun eg y⟩
  choose g B hB hM hN hg eg using loc
  exact ⟨⟨W,B,fun z hz => ⟨⟨z,hz⟩,hB ⟨z,hz⟩⟩,p,q,hM,hN,g,hg,eg⟩⟩

namespace Comparison
variable {R : RefinedLog hf ι L a} {R' : RefinedLog hf ι L a'}
    (C : Comparison hf R R')

def diff (i j : C.I) : X → ℂ :=
  a'.val (C.q i) (C.q j) - a.val (C.p i) (C.p j) - (C.g j - C.g i)

theorem integral (i j : C.I) (z : X) (hz : z ∈ preOpen hf.continuous U)
    (hi : z ∈ C.patch i) (hj : z ∈ C.patch j) :
    ∃ n : ℤ, diff hf C i j z = n := by
  apply (expUnit_eq_zero_iff _).mp
  simp only [diff,Pi.sub_apply,map_sub,C.exp,
    R'.transition _ _ z hz (C.right _ hi) (C.right _ hj),
    R.transition _ _ z hz (C.left _ hi) (C.left _ hj)]
  have k := pre_le hf.continuous ι hz
  have e₁ := L.cycle _ _ _ z k (R.sub _ (C.left _ hi)) (R'.sub _ (C.right _ hi))
    (R'.sub _ (C.right _ hj))
  have e₂ := L.cycle _ _ _ z k (R.sub _ (C.left _ hi)) (R.sub _ (C.left _ hj))
    (R'.sub _ (C.right _ hj))
  rw [eq_sub_iff_add_eq'.mpr e₁,eq_sub_iff_add_eq.mpr e₂]
  abel

/-- The integer ambiguity is a single locally constant integral
one-cocycle, including on the central fiber. -/
def integer (C : Comparison hf R R') : IntegralCocycle hf U := by
  classical
  let n (i j : C.I) (z : X) := if h : ∃ m : ℤ, diff hf C i j z = m then h.choose else 0
  have hn (i j : C.I) (z : X) (hz : z ∈ preOpen hf.continuous U)
      (hi : z ∈ C.patch i) (hj : z ∈ C.patch j) : diff hf C i j z = (n i j z : ℂ) := by
    have k := integral hf C i j z hz hi hj
    unfold n
    rw [dite_eq_left k]
    exact k.choose_spec
  refine
    { I := C.I
      patch := C.patch
      cover := C.cover
      val := n
      reg := ?_
      cycle := ?_ }
  · intro i j z hz hi hj
    apply (invCoeff_integer_iff hf.continuous z _).mpr
    refine ⟨n i j z,int_ox_const D (n i j) ?_⟩
    have h : diff hf C i j ∈ oxCoeff D X z := (oxCoeff D X z).sub_mem
      ((oxCoeff D X z).sub_mem (a'.reg _ _ z hz (C.right _ hi) (C.right _ hj))
        (a.reg _ _ z hz (C.left _ hi) (C.left _ hj)))
      ((oxCoeff D X z).sub_mem (C.hol _ z hj) (C.hol _ z hi))
    apply ox_germ_congr D h
    filter_upwards [(preOpen hf.continuous U).isOpen.eventually_mem hz,
      (C.patch i).isOpen.eventually_mem hi,(C.patch j).isOpen.eventually_mem hj] with y hy yi yj
    exact (hn i j y hy yi yj).symm
  · intro i j k z hz hi hj hk
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_add,← hn i j z hz hi hj,← hn j k z hz hj hk,← hn i k z hz hi hk]
    have e := a.cycle _ _ _ z hz (C.left _ hi) (C.left _ hj) (C.left _ hk)
    have e' := a'.cycle _ _ _ z hz (C.right _ hi) (C.right _ hj) (C.right _ hk)
    simp only [diff,Pi.sub_apply,← e,← e']
    abel

theorem diff_integer (i j : C.I) (z : X) (hz : z ∈ preOpen hf.continuous U)
    (hi : z ∈ C.patch i) (hj : z ∈ C.patch j) :
    diff hf C i j z = ((integer hf C).val i j z : ℂ) := by
  classical
  have k := integral hf C i j z hz hi hj
  change _ = ((if h : ∃ m : ℤ, diff hf C i j z = m then h.choose else 0 : ℤ) : ℂ)
  rw [dite_eq_left k]
  exact k.choose_spec

end Comparison

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.TConnection
end
