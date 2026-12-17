import ComplexFiberBundle.Geometry.HodgeVariation.HitchinReesArc

noncomputable section
open Complex Filter
open scoped Topology ComplexConjugate

namespace ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue

set_option maxHeartbeats 2400000

open LieAlgebra
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open scoped ContDiff

theorem arc_linear (μ : ℂ) (t : ℝ) :
    IsLinearMap ℝ (arc μ t) := by
  constructor
  · intro v w
    simp [arc,mul_add]
    ring
  · intro a v
    simp [arc,Complex.real_smul]
    ring

theorem arc_deriv (μ v : ℂ) :
    HasDerivAt (fun t : ℝ => arc μ t v) (μ * conj v) 0 := by
  have hd : HasDerivAt (fun t : ℝ => 1 + t^2 * ‖μ‖^2) 0 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (‖μ‖^2)).const_add 1)
  have ha : HasDerivAt (amplitude μ) 0 0 := by
    simpa [amplitude] using! hd.sqrt (by simp)
  have h₁ : HasDerivAt (fun t : ℝ => (amplitude μ t : ℂ)) 0 0 := by
    simpa using ha.ofReal_comp
  have h₂ : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp
  simpa [arc] using! ((h₁.const_mul I).mul_const v).add ((h₂.mul_const μ).mul_const (conj v))

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

theorem arc_smooth (m : BeltramiRep j) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) (t : ℝ) (v : ℂ) :
    ContDiffAt ℝ ∞ (fun w => arc (m.v i w) t v) z := by
  have hm := m.smooth i z hz
  have h : ContDiffAt ℝ ∞ (fun w => amplitude (m.v i w) t) z := by
    unfold amplitude
    exact (contDiffAt_const.add (contDiffAt_const.mul (hm.norm_sq (𝕜 := ℝ)))).sqrt (by positivity)
  have ha : ContDiffAt ℝ ∞ (fun w => (amplitude (m.v i w) t : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z h
  exact (((contDiffAt_const.mul ha).mul contDiffAt_const).add
    ((contDiffAt_const.mul hm).mul contDiffAt_const))

/-- In holomorphic frames these are the added (1,0) and (0,1) parts
of the fixed flat connection in the section convention. -/
def addHol (P : HiggsData J) (r : ℝ) (i : ι) (z : ℂ) : L :=
  (-(r : ℂ)⁻¹) • higgsPart P i z

def addBar (P : HiggsData J) (r : ℝ) (i : ι) (z : ℂ) : L :=
  (-(r : ℂ)) • adjointPart P i z

theorem fixed_hitchin (c : HitchinConnection P D) (m : BeltramiRep j)
    (r : ℝ) (i : ι) (z v : ℂ) (l : L →ₗ[ℂ] ℂ) :
    let t := hitchinData c m
    fixed (l (t.a i z)) (l (t.b i z)) (l (t.η i z)) (l (t.κ i z)) r v =
      l (v • (c.A i z + addHol P r i z) + conj v • addBar P r i z) := by
  simp only [fixed,hitchinData,addHol,addBar,adjointPart,higgsPart,
    map_neg,map_zero,map_smul,map_add,smul_eq_mul]
  ring

theorem flat_glue (c : HitchinConnection P D) (r : ℝ)
    (i k : ι) (x : X) (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    D.delta i k x + (c.A i (j.e i x) + addHol P r i (j.e i x)) =
        j.jac i k x • J.g i k x (c.A k (j.e k x) + addHol P r k (j.e k x)) ∧
    addBar P r i (j.e i x) =
        conj (j.jac i k x) • J.g i k x (addBar P r k (j.e k x)) := by
  have h : higgsPart P i (j.e i x) =
      j.jac i k x • J.g i k x (higgsPart P k (j.e k x)) := by
    unfold higgsPart
    rw [P.H.glue i k x hi hk,map_smul,smul_comm]
  constructor
  · rw [← add_assoc,c.glue i k x hi hk,map_add,smul_add,addHol,h,addHol,map_smul,
      smul_comm (-(r:ℂ)⁻¹)]
  · unfold addBar adjointPart
    rw [h,map_smulₛₗ,dag_glue P i k x hi hk,map_smul,smul_comm]

/-- The zero curvature equation in a holomorphic frame is
∂̄(A + α) = ∂ᴀβ + [α,β]. The metric connection has ∂ᴀβ = 0.
This verifies the equation for every nonzero real λ. -/
theorem flat_equation (c : HitchinConnection P D) (r : ℝ) (hr : r ≠ 0)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    DbarAt (fun w => c.A i w + addHol P r i w) z
      ⁅addHol P r i z,addBar P r i z⁆ ∧ ChernAt P i (addBar P r i) z 0 := by
  constructor
  · have hc := (c.curvature i z hz).add ((c.holomorphic i z hz).scale (-(r:ℂ)⁻¹))
    rw [smul_zero,add_zero] at hc
    unfold addHol addBar
    rw [smul_lie,lie_smul,smul_smul,neg_mul_neg,inv_mul_cancel₀
      (by exact_mod_cast hr : (r:ℂ) ≠ 0),one_smul]
    exact hc
  · have hb : ChernAt P i (adjointPart P i) z 0 := by
      unfold ChernAt adjointPart
      simp only [dag_square,map_zero]
      exact c.holomorphic i z hz
    simpa only [smul_zero] using! hb.scale (-(r:ℂ))

end ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
end