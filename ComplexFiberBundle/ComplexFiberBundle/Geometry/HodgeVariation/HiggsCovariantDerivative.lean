import ComplexFiberBundle.Geometry.HodgeVariation.HolEndCalculus
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicMetricBounds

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

open private scalarValue from ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicGreen
open private barPair vectorBarExists from ComplexFiberBundle.Geometry.HodgeVariation.OppositeBaseHarmonicAverage

variable {A : ι → ℂ → Module.End ℂ L}

/-- The induced Chern derivative on endomorphisms in a holomorphic frame. -/
def endChern (C : HitchinConnection P D) (A : ι → ℂ → Module.End ℂ L) (i : ι)
    (z : ℂ) : Module.End ℂ L :=
  let b := ad ℂ L (C.A i z)
  endDz (A i) z - (A i z * b - b * A i z)

omit [FiniteDimensional ℂ L] in
theorem HolIntertwiner.smooth (h : HolIntertwiner P A) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) : EndSmooth (A i) z :=
  EndSmooth.ofHol ((j.e i).open_target.eventually_mem hz |>.mono (fun w hw => h.hol i w hw))

theorem HolIntertwiner.dz_hol (h : HolIntertwiner P A) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) (u : L) :
    HolAt (fun w => endDz (A i) w u) z :=
  endDz_hol (j.e i).open_target hz (h.hol i) u

theorem HolIntertwiner.chern_smooth (h : HolIntertwiner P A)
    (C : HitchinConnection P D) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    EndSmooth (endChern C A i) z := by
  have hc : EndSmooth (fun w => ad ℂ L (C.A i w)) z :=
    fun v l => C.smooth i z hz (l.comp ((bracketLin L).flip v))
  have hd : EndSmooth (endDz (A i)) z :=
    EndSmooth.ofHol ((j.e i).open_target.eventually_mem hz |>.mono (fun w hw => h.dz_hol i w hw))
  have ha := h.smooth i z hz
  exact hd.sub ((ha.mul hc).sub (hc.mul ha))

theorem HolIntertwiner.chern_bar (h : HolIntertwiner P A)
    (C : HitchinConnection P D) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    let r := ad ℂ L ⁅higgsPart P i z,adjointPart P i z⁆
    EndBar (endChern C A i) z (r * A i z - A i z * r) := by
  intro r
  have hc : EndBar (fun w => ad ℂ L (C.A i w)) z r :=
    fun v l => C.curvature i z hz (l.comp ((bracketLin L).flip v))
  have hd := EndBar.ofHol (a := endDz (A i)) (h.dz_hol i z hz)
  have ha := EndBar.ofHol (a := A i) (h.hol i z hz)
  simpa only [zero_mul,mul_zero,zero_add,add_zero,zero_sub,neg_sub] using!
    hd.sub ((ha.mul hc).sub (hc.mul ha))

theorem HolIntertwiner.adjoint_smooth (h : HolIntertwiner P A)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    EndSmooth (fun w => fiberAdjoint P i w (A i w)) z := by
  intro v l
  apply dag_smooth P i z hz l (fun w =>
    P.reduction.pair.symm ((fiberMetric P i w v).comp (A i w)))
  intro m
  let e := Module.finBasis ℂ L
  let y := P.reduction.pair.symm m
  have he (w : ℂ) :
      m (P.reduction.pair.symm ((fiberMetric P i w v).comp (A i w))) =
        ∑ k, e.coord k (A i w y) * P.reduction.pair (e k) (P.dag i w v) := by
    let r := P.reduction.pair.symm ((fiberMetric P i w v).comp (A i w))
    calc
      _ = P.reduction.pair y r := by rw [show P.reduction.pair y = m from
        P.reduction.pair.apply_symm_apply m]
      _ = fiberMetric P i w v (A i w y) := by
        rw [P.reduction.symmetric]
        unfold r
        rw [LinearEquiv.apply_symm_apply]
        rfl
      _ = ∑ k, e.coord k (A i w y) * fiberMetric P i w v (e k) := by
        simpa only [map_sum,map_smul,smul_eq_mul] using!
          congrArg (fiberMetric P i w v) (e.sum_repr (A i w y)).symm
      _ = _ := Finset.sum_congr rfl fun k _ => congrArg (_ * ·)
        (P.reduction.symmetric _ _)
  simp_rw [he]
  apply ContDiffAt.sum
  intro k _
  exact (h.smooth i z hz y (e.coord k)).mul
    (dag_smooth P i z hz (P.reduction.pair (e k)) (fun _ => v) (fun _ => contDiffAt_const))

theorem HolIntertwiner.chern_column (h : HolIntertwiner P A)
    (C : HitchinConnection P D) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (u : L) :
    ChernAt P i (fun w => A i w u) z
      (endChern C A i z u + A i z ⁅C.A i z,u⁆) := by
  rw [chern_in_frame C i z hz]
  simp only [endChern,LinearMap.sub_apply,mul_apply_eq_comp,ad_apply]
  rw [show endDz (A i) z u - (A i z ⁅C.A i z,u⁆ - ⁅C.A i z,A i z u⁆) +
      A i z ⁅C.A i z,u⁆ - ⁅C.A i z,A i z u⁆ = endDz (A i) z u by abel]
  exact endDz_at (h.hol i z hz) u

/-- Metric compatibility on the original bundle identifies the Dolbeault
derivative of the adjoint field with the adjoint of the Chern derivative. -/
theorem HolIntertwiner.adjoint_bar (h : HolIntertwiner P A)
    (C : HitchinConnection P D) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    EndBar (fun w => fiberAdjoint P i w (A i w)) z
      (fiberAdjoint P i z (endChern C A i z)) := by
  intro v
  let B := fun w => fiberAdjoint P i w (A i w)
  obtain ⟨b,hb⟩ := vectorBarExists (f := fun w => B w v) (h.adjoint_smooth i z hz v)
  have hid (u : L) :
      fiberMetric P i z (endChern C A i z u) v = fiberMetric P i z u b := by
    have hA : ScalarBar (fun w => fiberMetric P i w (A i w u) v) z
        (fiberMetric P i z (endChern C A i z u + A i z ⁅C.A i z,u⁆) v) := by
      have ht := h.chern_column C i z hz u (P.reduction.pair v)
      simpa only [fiberMetric,P.reduction.symmetric v] using ht
    have hB : ScalarBar (fun w => fiberMetric P i w u (B w v)) z
        (fiberMetric P i z ⁅C.A i z,u⁆ (B z v) + fiberMetric P i z u b) :=
      barPair P (C.metric i z hz u) hb
    have he : (fun w => fiberMetric P i w (A i w u) v) =ᶠ[𝓝 z]
        fun w => fiberMetric P i w u (B w v) := by
      filter_upwards [(j.e i).open_target.mem_nhds hz] with w hw
      rw [fiberMetric_symm P i w hw (A i w u),fiberAdjoint_spec,
          fiberMetric_symm P i w hw u]
    have hx := (scalarValue hA).symm
    rw [he.fderiv_eq] at hx
    have hh := hx.trans (scalarValue hB)
    have hcross : fiberMetric P i z (A i z ⁅C.A i z,u⁆) v =
        fiberMetric P i z ⁅C.A i z,u⁆ (B z v) := by
      rw [fiberMetric_symm P i z hz (A i z _),fiberAdjoint_spec,fiberMetric_symm P i z hz ⁅_,_⁆]
    rw [show fiberMetric P i z (endChern C A i z u + A i z ⁅C.A i z,u⁆) v =
        fiberMetric P i z (endChern C A i z u) v + fiberMetric P i z (A i z ⁅C.A i z,u⁆) v by
          simp only [fiberMetric,map_add,LinearMap.add_apply],hcross,add_comm] at hh
    exact add_left_cancel hh
  have hb' : b = fiberAdjoint P i z (endChern C A i z) v := by
    apply fiberMetric_ext P i z
    intro u
    rw [← fiberAdjoint_spec,fiberMetric_symm P i z hz b,hid u |> Eq.symm,
      fiberMetric_symm P i z hz v]
  rw [← hb']
  exact hb

end ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
end
