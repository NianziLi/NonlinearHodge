import ComplexFiberBundle.Geometry.GaugeTheory.SemisimpleMetricPrimitive
import ComplexFiberBundle.Geometry.Energy.HitchinWeightedIntegral

noncomputable section
open Complex LieAlgebra Filter
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

abbrev kill (a b : L) := LieModule.traceForm ℂ L L a b

theorem killing_expansion (a b : L) :
    kill a b = ∑ k, (Module.finBasis ℂ L).coord k a * kill ((Module.finBasis ℂ L) k) b := by
  let B := Module.finBasis ℂ L
  calc
    _ = kill (∑ k, B.coord k a • B k) b := congrArg (fun v => kill v b) (B.sum_repr a).symm
    _ = _ := by simp only [B,kill,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]

theorem metric_killing (C : HitchinConnection P D) (a b : L) :
    P.reduction.pair a b = kill a b := by
  rw [C.killing]
  change _ = LinearMap.trace ℂ L (ad ℂ L a * ad ℂ L b)
  rw [LinearMap.trace_eq_matrix_trace ℂ (Module.finBasis ℂ L)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  rfl

theorem real_killing (C : HitchinConnection P D) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) (a b : L) :
    kill (P.dag i z a) (P.dag i z b) = starRingEnd ℂ (kill a b) := by
  have h := fiberMetric_symm P i z hz a (P.dag i z b)
  rw [fiberMetric, fiberMetric, dag_square, P.reduction.symmetric b a, metric_killing C,
    metric_killing C] at h
  exact h

/-- The trace of q times an adjoint section is an honest scalar (1,0)-form. -/
def traceSection (P : HiggsData J) (u : Sec J) : ScalarOneForm j where
  coeff i z := kill (higgsPart P i z) (u.val i z)
  off i z hz := by
    simp only [(q_form P).1 i z hz,kill,map_zero,LinearMap.zero_apply]
  smooth i z hz := by
    rw [show (fun w => kill (higgsPart P i w) (u.val i w)) = _ from
      funext (fun w => killing_expansion (higgsPart P i w) (u.val i w))]
    apply ContDiffAt.sum
    intro k _
    exact (((q_form P).2.1 i z hz _).mul (u.property.2.1 i z hz _)).of_le (by simp)
  glue i k x hi hk := by
    rw [(q_form P).2.2 i k x hi hk, u.property.2.2 i k x hi hk, one_smul]
    change killingForm ℂ L (j.jac i k x • _) _ = _
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
      killing_transport (J.g i k x) (J.bracket i k x hi hk)]

private theorem scalarDbar {f : ℂ → ℂ} {z b : ℂ} (h : ScalarBar f z b) :
    dbar f z = b := by
  obtain ⟨D,hD,he⟩ := h
  unfold dbar
  rw [hD.fderiv,he,smul_eq_mul,smul_eq_mul,← mul_assoc,Complex.I_mul_I]
  ring

omit [FiniteDimensional ℂ L] in
private theorem trace_bar {n : ℕ} (B : Module.Basis (Fin n) ℂ L)
    {f g : ℂ → L} {z : ℂ} {a b : L} (hf : DbarAt f z a) (hg : DbarAt g z b) :
    ScalarBar (fun w => kill (f w) (g w)) z (kill a (g z) + kill (f z) b) := by
  have exp (u v : L) : kill u v = ∑ k, B.coord k u * kill (B k) v := by
    calc
      _ = kill (∑ k, B.coord k u • B k) v :=
        congrArg (fun y => kill y v) (B.sum_repr u).symm
      _ = _ := by simp only [kill,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [show (fun w => kill (f w) (g w)) = _ from funext (fun w => exp (f w) (g w)), exp a _, exp (f z) b]
  rw [← Finset.sum_add_distrib]
  apply ScalarBar.sum
  intro k
  simpa only [add_comm,mul_comm] using (hf (B.coord k)).mul
    (hg (LieModule.traceForm ℂ L L (B k)))


theorem trace_divergence (C : HitchinConnection P D) (u : Sec J) (i : ι)
    (z : ℂ) (hz : z ∈ (j.e i).target) (b : L) (hb : DbarAt (u.val i) z b) :
    (traceSection P u).divergence i z = (kill (higgsPart P i z) b).re := by
  have h := scalarDbar (trace_bar (Module.finBasis ℂ L) (C.holomorphic i z hz) hb)
  rw [show kill (0:L) (u.val i z) = 0 from by simp [kill], zero_add] at h
  exact congrArg Complex.re h

/-- The adjoint terms from both halves of d_D u have the same real trace. -/
theorem mixedTrace (C : HitchinConnection P D) (i : ι)
    (z : ℂ) (hz : z ∈ (j.e i).target) (u : L) :
    (kill (higgsPart P i z) ⁅adjointPart P i z,u⁆).re =
      (kill (higgsPart P i z) ⁅adjointPart P i z,P.dag i z u⁆).re := by
  let q := higgsPart P i z
  let r := P.dag i z q
  have e : P.dag i z ⁅q,r⁆ = ⁅q,r⁆ := by
    rw [dag_bracket P i z hz, show P.dag i z r = q from dag_square P i z q]
  have h := congrArg Complex.re (real_killing C i z hz ⁅q,r⁆ u)
  rw [e,Complex.conj_re] at h
  simp only [kill, LieModule.traceForm_apply_lie_apply] at h
  exact h.symm

variable [IsSemisimple ℂ L]

/-- The compact reduction is allowed to move. Its contribution is exactly
the term −s in this global primitive, where s is reconstructed from Q′. -/
def primitiveTrace (P : HiggsData J) (H : MetricJet.Germ P) (u : Sec J) : ScalarOneForm j :=
  traceSection P (u + adjSec P u - H.speed)

theorem primitiveTrace_divergence (C : HitchinConnection P D) (H : MetricJet.Germ P)
    (a : OneForm J) (u : Sec J) (hu : Derivative P u a)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    (primitiveTrace P H u).divergence i z =
      (kill (higgsPart P i z) (a.1.val i z + P.dag i z (a.2.val i z) - H.symBar i z)).re := by
  obtain ⟨h₁,h₂⟩ := hu i z hz
  have hs := H.speed_chern hz
  unfold ChernAt at hs h₂
  simp only [H.hermitian_speed i,dag_square] at hs
  have h := barMinus (h₁.add h₂) hs
  unfold primitiveTrace
  rw [trace_divergence C _ i z hz _ h]
  rw [map_sub, dag_bracket P i z hz, ← lie_skew (P.dag i z (u.val i z))]
  have eq := mixedTrace C i z hz (u.val i z)
  simp only [adjointPart,kill,map_sub,map_add,map_neg,Complex.add_re, Complex.sub_re,
    Complex.neg_re] at eq ⊢
  rw [eq]
  ring

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
