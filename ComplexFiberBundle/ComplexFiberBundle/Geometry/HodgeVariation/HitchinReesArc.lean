import ComplexFiberBundle.Geometry.HodgeVariation.ReesHiggsCycle

noncomputable section
open Complex Filter
open scoped Topology ComplexConjugate

namespace ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue

set_option maxHeartbeats 2400000

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open scoped ContDiff

/-- An arc of real complex structures in the prescribed direction. -/
def amplitude (μ : ℂ) (t : ℝ) := Real.sqrt (1 + t ^ 2 * ‖μ‖ ^ 2)

def arc (μ : ℂ) (t : ℝ) (v : ℂ) : ℂ :=
  I * amplitude μ t * v + t * μ * conj v

theorem arc_zero (μ v : ℂ) : arc μ 0 v = I * v := by
  simp [arc,amplitude]

theorem arc_square (μ : ℂ) (t : ℝ) (v : ℂ) :
    arc μ t (arc μ t v) = -v := by
  have h : (amplitude μ t : ℂ) ^ 2 = 1 + (t:ℂ) ^ 2 * (μ * conj μ) := by
    rw [mul_conj,Complex.normSq_eq_norm_sq]
    norm_cast
    exact Real.sq_sqrt (by positivity)
  unfold arc
  simp only [map_add,map_mul,conj_I,conj_ofReal,starRingEnd_self_apply]
  linear_combination -v * h + (amplitude μ t : ℂ)^2 * v * I_sq

theorem arc_change {α μ ν : ℂ} (eq : α * μ = conj α * ν) (t : ℝ) (v : ℂ) :
    α * arc μ t v = arc ν t (α * v) := by
  by_cases hz : α = 0
  · simp [arc,hz]
  have hn := congrArg norm eq
  rw [norm_mul,norm_mul,norm_conj] at hn
  have he : amplitude μ t = amplitude ν t := by
    unfold amplitude
    rw [mul_left_cancel₀ (norm_ne_zero_iff.mpr hz) hn]
  unfold arc
  rw [he,map_mul]
  linear_combination (t:ℂ) * conj v * eq

theorem arc_velocity (μ : ℂ) :
    HasDerivAt (fun t : ℝ => arc μ t 1) μ 0 := by
  have hd : HasDerivAt (fun t : ℝ => 1 + t^2 * ‖μ‖^2) 0 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (‖μ‖^2)).const_add 1)
  have ha : HasDerivAt (amplitude μ) 0 0 := by
    simpa [amplitude] using! hd.sqrt (by simp)
  have h₁ : HasDerivAt (fun t : ℝ => (amplitude μ t : ℂ)) 0 0 := by
    simpa using ha.ofReal_comp
  have h₂ : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp
  simpa [arc] using! (h₁.const_mul I).add (h₂.mul_const μ)

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

theorem arc_overlap (m : BeltramiRep j) (i k : ι) (x : X)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) (t : ℝ) (v : ℂ) :
    j.jac i k x * arc (m.v i (j.e i x)) t v =
      arc (m.v k (j.e k x)) t (j.jac i k x * v) :=
  arc_change (m.law i k x hi hk) _ _

/-- Fixed Hitchin connection and the section Higgs field η=−Φ/(2i)
in holomorphic frames. The (0,1) coefficient of the Chern connection
vanishes in these frames. -/
def hitchinData (c : HitchinConnection P D) (m : BeltramiRep j) : TypeData P.H m where
  u i z t := arc (m.v i z) t 1
  a := c.A
  b _ _ := 0
  η i z := -(higgsFactor • P.H.a i z)
  κ i z := P.dag i z (-(higgsFactor • P.H.a i z))
  central i z _ := by rw [arc_zero,mul_one]
  velocity i z _ := arc_velocity _
  signed i z _ := by
    rw [smul_neg,smul_smul]
    have e : (-(2:ℂ) * I) * higgsFactor = -1 := by unfold higgsFactor; field_simp
    rw [e,neg_one_smul,neg_neg]

end ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
end