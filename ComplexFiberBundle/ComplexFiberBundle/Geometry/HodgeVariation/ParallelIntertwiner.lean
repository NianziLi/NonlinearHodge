import ComplexFiberBundle.Geometry.HodgeVariation.HiggsCovariantDerivative
import ComplexFiberBundle.Geometry.HodgeVariation.IntertwinerStokes
import ComplexFiberBundle.Geometry.HodgeVariation.AdjointMetricTrace

noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge

namespace ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

/-- Squared Hilbert–Schmidt norm written as a trace in any frame. -/
def metricTrace (P : HiggsData J) (i : ι) (z : ℂ) (a : Module.End ℂ L) : ℂ :=
  LinearMap.trace ℂ L (fiberAdjoint P i z a * a)

/-- Commutator with the adjoint Higgs operator. -/
def adjointCommutator (P : HiggsData J) (i : ι) (z : ℂ) (a : Module.End ℂ L) :
    Module.End ℂ L :=
  let s := ad ℂ L (adjointPart P i z)
  s * a - a * s

theorem metricTrace_nonneg (P : HiggsData J) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) (a : Module.End ℂ L) :
    0 ≤ (metricTrace P i z a).re ∧ ((metricTrace P i z a).re = 0 → a = 0) :=
  adjoint_trace_pos P i z hz a _ (fiberAdjoint_spec P i z a)

variable {A : ι → ℂ → Module.End ℂ L}

/-- The trace pairing of the intertwiner with its Chern derivative. -/
def chernTrace (C : HitchinConnection P D) (A : ι → ℂ → Module.End ℂ L) (i : ι)
    (z : ℂ) : ℂ :=
  LinearMap.trace ℂ L (fiberAdjoint P i z (A i z) * endChern C A i z)

theorem HolIntertwiner.metric_bar (h : HolIntertwiner P A)
    (C : HitchinConnection P D) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ScalarBar (fun w => metricTrace P i w (A i w)) z (conj (chernTrace C A i z)) := by
  let E := fiberAdjoint P i z (A i z) * endChern C A i z
  have he := adjoint_trace_conj P i z hz E _ (fiberAdjoint_spec P i z E)
  unfold E at he
  rw [fiberAdjoint_mul,fiberAdjoint_involutive P i z hz] at he
  have ha := EndBar.ofHol (a := A i) (h.hol i z hz)
  have ht := ((h.adjoint_bar C i z hz).mul ha).trace
  rw [mul_zero,add_zero,he] at ht
  exact ht

/-- The Bochner identity for a holomorphic Higgs intertwiner in the
adjoint representation of a Hitchin solution. -/
theorem HolIntertwiner.bochner (h : HolIntertwiner P A)
    (C : HitchinConnection P D) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ScalarBar (chernTrace C A i) z
      (metricTrace P i z (endChern C A i z) +
        metricTrace P i z (adjointCommutator P i z (A i z))) := by
  have ht := ((h.adjoint_bar C i z hz).mul (h.chern_bar C i z hz)).trace
  have ha : A i z * ad ℂ L (higgsPart P i z) = ad ℂ L (higgsPart P i z) * A i z :=
    LinearMap.ext (h.higgs i z hz)
  rw [map_add,adjointPart,curvature_trace P i z hz (A i z) (higgsPart P i z) ha] at ht
  exact ht

variable [T2Space X] [CompactSpace X]

/-- Compactness forces both summands of the Bochner identity to vanish. -/
theorem HolIntertwiner.vanish (h : HolIntertwiner P A) (C : HitchinConnection P D)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    endChern C A i z = 0 ∧ adjointCommutator P i z (A i z) = 0 := by
  let e := fun i z => metricTrace P i z (A i z)
  let d := fun i z => metricTrace P i z (endChern C A i z) +
    metricTrace P i z (adjointCommutator P i z (A i z))
  have hs (k : ι) (w : ℂ) (hw : w ∈ (j.e k).target) :
      ContDiffAt ℝ ∞ (chernTrace C A k) w :=
    ((h.adjoint_smooth k w hw).mul (h.chern_smooth C k w hw)).trace
  have hn (k : ι) (w : ℂ) (hw : w ∈ (j.e k).target) : 0 ≤ (d k w).re :=
    add_nonneg (metricTrace_nonneg P k w hw _).1 (metricTrace_nonneg P k w hw _).1
  have hz' := laplacian_zero (j := j) e (chernTrace C A) d h.metric_trace_glue
    (h.metric_bar C) hs (h.bochner C) hn i z hz
  have h₁ := metricTrace_nonneg P i z hz (endChern C A i z)
  have h₂ := metricTrace_nonneg P i z hz (adjointCommutator P i z (A i z))
  have he := (add_eq_zero_iff_of_nonneg h₁.1 h₂.1).mp hz'
  exact ⟨h₁.2 he.1,h₂.2 he.2⟩

/-- In a holomorphic frame the ordinary derivative is the negative
commutator with the Chern connection matrix. -/
theorem HolIntertwiner.parallel (h : HolIntertwiner P A) (C : HitchinConnection P D)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (u : L) (l : L →ₗ[ℂ] ℂ) :
    HasDerivAt (fun w => l (A i w u)) (l (A i z ⁅C.A i z,u⁆ - ⁅C.A i z,A i z u⁆)) z := by
  have hd := endDz_spec (a := A i) (h.hol i z hz) u l
  have he := (h.vanish C i z hz).1
  unfold endChern at he
  rw [sub_eq_zero.mp he] at hd
  exact hd

theorem HolIntertwiner.adjoint (h : HolIntertwiner P A) (C : HitchinConnection P D) :
    HolIntertwiner P (fun i z => fiberAdjoint P i z (A i z)) := by
  refine ⟨?_, h.adjoint_glue, ?_⟩
  · intro i z hz u l
    have hd := h.adjoint_bar C i z hz u l
    rw [(h.vanish C i z hz).1,fiberAdjoint_zero,LinearMap.zero_apply,map_zero] at hd
    exact hd.hol
  · intro i z hz u
    have he := congrArg (fiberAdjoint P i z) (h.vanish C i z hz).2
    unfold adjointCommutator adjointPart at he
    dsimp only at he
    rw [fiberAdjoint_sub,fiberAdjoint_mul,fiberAdjoint_mul,fiberAdjoint_ad P i z hz,
      dag_square,fiberAdjoint_zero] at he
    exact LinearMap.congr_fun (sub_eq_zero.mp he) u

/-- Taking the metric adjoint preserves the holomorphic Higgs endomorphisms. -/
theorem HolIntertwiner.adjoint_exists (h : HolIntertwiner P A) (C : HitchinConnection P D) :
    ∃ B, HolIntertwiner P B ∧ ∀ i z, z ∈ (j.e i).target → ∀ u v,
      P.reduction.pair (A i z u) (P.dag i z v) =
        P.reduction.pair u (P.dag i z (B i z v)) := by
  refine ⟨_,h.adjoint C,?_⟩
  intro i z _ u v
  rw [P.reduction.symmetric (A i z u),P.reduction.symmetric u]
  exact fiberAdjoint_spec P i z (A i z) u v

end ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
end
