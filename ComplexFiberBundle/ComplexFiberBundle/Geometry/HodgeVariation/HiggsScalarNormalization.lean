import ComplexFiberBundle.Geometry.HodgeVariation.GaugeCartanAdjoint
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsScalarReadout
import ComplexFiberBundle.Geometry.Energy.HiggsTangentQuadraticDifferential

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ConnectedSpace G] [T2Space G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {L : ComplexLieChart e} {K : Subgroup G}

open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

theorem factor_nonzero : higgsFactor ≠ 0 := by
  unfold higgsFactor
  exact div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)

theorem factor_conj : conj higgsFactor = -higgsFactor := by
  simp only [higgsFactor,map_div₀,map_one,map_mul,map_ofNat,Complex.conj_I,mul_neg,div_neg]

namespace Cartan
variable (σ : Cartan L K)

/-- In compact coordinates the corrected vertical generator is
(Φ − Φ*)/(2i), with a global minus sign for the other comparison. -/
def generator (w : Coord d) : Coord d := higgsFactor • (w - σ.adjoint w)

theorem normalized (hs : SemisimpleGroup G) (w : Coord d) :
    higgsFactor • w + σ.adjoint (higgsFactor • w) = σ.generator w ∧
    (-higgsFactor) • w + σ.adjoint ((-higgsFactor) • w) = -σ.generator w ∧
    σ.adjoint (σ.generator w) = σ.generator w := by
  obtain ⟨hi,ha,hc⟩ := σ.adjoint_laws hs
  have h : higgsFactor • w + σ.adjoint (higgsFactor • w) = σ.generator w := by
    rw [hc,factor_conj,neg_smul,generator,smul_sub,sub_eq_add_neg]
  refine ⟨h,?_,?_⟩
  · rw [hc,map_neg,factor_conj,neg_neg,neg_smul,generator,smul_sub]
    abel
  · rw [← h,ha,hi,add_comm]

variable {P S E ι η : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Atlas P E S G ι) (u : FixedTensor ι E (Coord d)) (R : Set P)
    (H : Charts G (Coord d) η) (k : η)

/-- The actual horizontal distribution of the signed, normalized
flat comparison, expressed using the original unscaled form. -/
theorem horizontal_signed (hs : SemisimpleGroup G) (p : P) (γ : ℝ → P) :
    Horizontal A (rescale (-higgsFactor) u) R H k σ.adjoint p γ ↔
      ∃ i, p ∈ (A.c i).source ∧ ∃ w z, Velocity A i p γ w ∧
        Velocity A i p (orbit A H k p (-σ.generator (u.Φ i (A.c i p) w))) z ∧
        Chern A u R i p (w + z) := by
  simp only [Horizontal,Chern,rescale,smul_apply,(σ.normalized hs _).2.1]

theorem horizontal_positive (hs : SemisimpleGroup G) (p : P) (γ : ℝ → P) :
    Horizontal A (rescale higgsFactor u) R H k σ.adjoint p γ ↔
      ∃ i, p ∈ (A.c i).source ∧ ∃ w z, Velocity A i p γ w ∧
        Velocity A i p (orbit A H k p (σ.generator (u.Φ i (A.c i p) w))) z ∧
        Chern A u R i p (w + z) := by
  simp only [Horizontal,Chern,rescale,smul_apply,(σ.normalized hs _).1]

end Cartan

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
end
