import NonlinearBKNMorphism.Algebra.LieTheory.CartanCoordinatesReduction
import NonlinearBKNMorphism.Analysis.HarmonicMaps.CompactRealFormMetricDescent
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
noncomputable section
open Filter Set Topology ChartedSpace
open scoped Manifold ContDiff
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent
open NzLean.Algebra.RealFormDifferentialExtension (differential coordMap unitCoord)
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank (rightTangent compactLie)
namespace ComplexFiberBundle.Analysis.HarmonicMaps.CartanGeometry

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ,E) ∞ G] [IsTopologicalGroup G]

open ComplexFiberBundle.Algebra.LieGroups.ProperCentralImaginaryExponential

/-- Compactness of central velocities for an arbitrary compact subgroup.
The finite central presentation supplies this before maximality is known. -/
theorem boundedCentralVelocities (hG : IsComplexReductive E G) (L : Subgroup G)
    (hL : IsCompact (L : Set G)) (B : Set G) (hB : IsCompact B) :
    IsCompact {Z : E | Z ∈ subgroupLie E G L ∩ centralLie E G ∧
      ∃ y : G, ExpGraph E G (Complex.I • Z) y ∧ y ∈ B} := by
  obtain ⟨hm,hi,r,n,S,gs,ts,hS⟩ := hG
  let : Group S := gs
  let : TopologicalSpace S := ts
  obtain ⟨cs,hS'⟩ := hS
  let : ChartedSpace (Vec n) S := cs
  obtain ⟨_,_,_,hmS,_,hss,q,hq⟩ := hS'
  have hp := compactTorusVelocities (E := E) (F := Vec n) q hq L hL B hB
  rw [Set.Subset.antisymm ?_ hp.2]
  · exact hp.1
  · rintro Z ⟨⟨⟨c,hc,hreal⟩,hz⟩,y,⟨d,hd,hy⟩,hyB⟩
    obtain ⟨u,hu⟩ := centralVelocityInTorus hm hmS hss q hq hz
    have hgen := torusLine_generates q hq u
    rw [hu] at hgen
    have higen := torusLine_generates q hq (Complex.I • u)
    rw [map_smul,hu] at higen
    refine ⟨hz,u,⟨?_,?_⟩,hu⟩
    · intro t
      change evalLine (torusLine q u) (t : ℂ) ∈ L
      rw [generatingLinesUnique hm hi hgen hc (t : ℂ)]
      exact hreal t
    · have e := (generatingLinesUnique hm hi higen hd 1).trans hy
      change torusParam q ((1 : ℂ) • (Complex.I • u)) = y at e
      rw [one_smul] at e
      rw [e]
      exact hyB

lemma bounded_multiples {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v : V} {R : ℝ} (h : ∀ n : ℕ, ‖(n:ℝ) • v‖ ≤ R) : v = 0 := by
  by_contra hne
  obtain ⟨n,hn⟩ := exists_nat_gt (R / ‖v‖)
  have ht := (div_lt_iff₀ (norm_pos_iff.mpr hne)).mp hn
  have he := h n
  rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at he
  exact ht.not_ge he

/-- An imaginary exponential of a compact tangent cannot lie in any
compact subgroup unless its velocity vanishes. -/
theorem compact_imaginary_rigidity (hG : IsComplexReductive E G)
    (L H : Subgroup G) (hL : IsCompact (L : Set G)) (hH : IsCompact (H : Set G))
    {Y : E} (hY : Y ∈ subgroupLie E G L) {y : G}
    (hy : ExpGraph E G (Complex.I • Y) y) (hmem : y ∈ H) : Y = 0 := by
  obtain ⟨c,graph,tan,hol⟩ := cartanExpChart hG
  have hLie := cartanCompactLieCoe hG c graph L hL
  have hmul (n : ℕ) : (n:ℝ) • Y ∈ compactLie c L hL := by
    apply (compactLie c L hL).smul_mem
    rwa [← hLie] at hY
  have hp (n : ℕ) : c.exp (Complex.I • ((n:ℝ) • Y)) ∈ H := by
    rw [smul_comm]
    induction n with
    | zero => rw [Nat.cast_zero,zero_smul,c.exp_zero]; exact H.one_mem
    | succ n ih =>
      rw [Nat.cast_succ,c.exp_add,one_smul,(graph _ _).mp hy]
      exact H.mul_mem ih hmem
  obtain ⟨B,hB⟩ := CartanProperness.bound c graph hol L hL H hH
  have ker : c.infinitesimal Y = 0 := by
    apply bounded_multiples (R := B)
    intro n
    have hb := hB _ (hmul n) (hp n)
    change ‖(c.infinitesimal.restrictScalars ℝ) ((n:ℝ) • Y)‖ ≤ B at hb
    rw [map_smul] at hb
    exact hb
  obtain ⟨R,hR⟩ := (boundedCentralVelocities hG L hL H hH).isBounded.exists_norm_le
  apply bounded_multiples (R := R)
  intro n
  apply hR
  have hD : (n:ℝ) • Y ∈ subgroupLie E G L := by rw [← hLie]; exact hmul n
  have hker : c.infinitesimal ((n:ℝ) • Y) = 0 := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul,ker,smul_zero]
  exact ⟨⟨hD,(CartanProperness.central_ker c hG graph tan hol hker).1⟩,
    _,(graph _ _).mpr rfl,hp n⟩

theorem maximalCompact_of_polar (hG : IsComplexReductive E G)
    (L : Subgroup G) (hL : IsCompact (L : Set G))
    (polar : ∀ z : G, ∃ Y ∈ subgroupLie E G L, ∃ y : G,
      ExpGraph E G (Complex.I • Y) y ∧ (QuotientGroup.mk y : G ⧸ L) = QuotientGroup.mk z) :
    IsMaximalCompact L := by
  refine ⟨hL,?_⟩
  intro H hH hle z hz
  obtain ⟨Y,hY,y,hy,he⟩ := polar z
  have hl : y⁻¹ * z ∈ L := QuotientGroup.eq.mp he
  have hm : y ∈ H := by
    have h := H.mul_mem (hle hl) (H.inv_mem hz)
    rw [mul_inv_cancel_right] at h
    exact H.inv_mem_iff.mp h
  have hzero := compact_imaginary_rigidity hG L H hL hH hY hy hm
  obtain ⟨c,graph,_,_⟩ := cartanExpChart hG
  have e := (graph _ _).mp hy
  rw [hzero,smul_zero,c.exp_zero] at e
  rwa [← e,inv_one,one_mul] at hl

end ComplexFiberBundle.Analysis.HarmonicMaps.CartanGeometry
end
