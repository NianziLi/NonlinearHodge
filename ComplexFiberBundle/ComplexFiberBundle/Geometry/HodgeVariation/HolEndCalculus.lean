import ComplexFiberBundle.Geometry.HodgeVariation.MetricEndomorphism
import Batteries.Tactic.OpenPrivate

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

open private barred_iff from ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange

private def vectorDz (f : ℂ → L) (z : ℂ) : L :=
  let e := Module.finBasis ℂ L
  ∑ k, deriv (fun w => e.coord k (f w)) z • e k

private theorem vectorDz_spec {f : ℂ → L} {z : ℂ} (hf : HolAt f z) (l : L →ₗ[ℂ] ℂ) :
    HasDerivAt (fun w => l (f w)) (l (vectorDz f z)) z := by
  let e := Module.finBasis ℂ L
  have he (v : L) : (∑ k, e.coord k v * l (e k)) = l v := by
    simpa only [map_sum,map_smul,smul_eq_mul] using! congrArg l (e.sum_repr v)
  have hs := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun k w => e.coord k (f w) * l (e k))
    (A' := fun k => deriv (fun w => e.coord k (f w)) z * l (e k))
    (fun k _ => (hf (e.coord k)).hasDerivAt.mul_const _)
  unfold vectorDz
  simp only [he] at hs
  simpa only [map_sum,map_smul,smul_eq_mul] using! hs

/-- The ordinary derivative of an endomorphism field, taken in a constant frame. -/
def endDz (a : ℂ → Module.End ℂ L) (z : ℂ) : Module.End ℂ L :=
  let e := Module.finBasis ℂ L
  ∑ k, (e.coord k).smulRight (vectorDz (fun w => a w (e k)) z)

theorem endDz_spec {a : ℂ → Module.End ℂ L} {z : ℂ}
    (ha : ∀ v, HolAt (fun w => a w v) z) (v : L) (l : L →ₗ[ℂ] ℂ) :
    HasDerivAt (fun w => l (a w v)) (l (endDz a z v)) z := by
  let e := Module.finBasis ℂ L
  have he (w : ℂ) : (∑ k, e.coord k v * l (a w (e k))) = l (a w v) := by
    simpa only [map_sum,map_smul,smul_eq_mul] using! congrArg (fun u => l (a w u)) (e.sum_repr v)
  have hs := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun k w => e.coord k v * l (a w (e k)))
    (A' := fun k => e.coord k v * l (vectorDz (fun w => a w (e k)) z))
    (fun k _ => (vectorDz_spec (ha (e k)) l).const_mul _)
  simp only [he] at hs
  simpa only [endDz,LinearMap.sum_apply,LinearMap.smulRight_apply,map_sum,map_smul,
    smul_eq_mul] using hs

theorem endDz_hol {a : ℂ → Module.End ℂ L} {z : ℂ} {U : Set ℂ} (hU : IsOpen U) (hz : z ∈ U)
    (ha : ∀ w ∈ U, ∀ v, HolAt (fun t => a t v) w) (v : L) (l : L →ₗ[ℂ] ℂ) :
    DifferentiableAt ℂ (fun w => l (endDz a w v)) z := by
  have ht : DifferentiableOn ℂ (fun w => l (a w v)) U :=
    fun w hw => (ha w hw v l).differentiableWithinAt
  refine ((ht.deriv hU).differentiableAt (hU.mem_nhds hz)).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hz] with w hw
  exact (endDz_spec (ha w hw) v l).deriv.symm

theorem endDz_at {a : ℂ → Module.End ℂ L} {z : ℂ}
    (ha : ∀ v, HolAt (fun w => a w v) z) (v : L) :
    DzAt (fun w => a w v) z (endDz a z v) := by
  intro l
  apply (barred_iff ((endDz_spec ha v l).hasFDerivAt.restrictScalars ℝ)).mpr
  change Complex.I * l (endDz a z v) =
    -Complex.I * (1 * l (endDz a z v) - 2 * l (endDz a z v))
  ring

/-- Dolbeault differentiation in each column of an endomorphism field. -/
def EndBar (a : ℂ → Module.End ℂ L) (z : ℂ) (b : Module.End ℂ L) : Prop :=
  ∀ v, DbarAt (fun w => a w v) z (b v)

def EndSmooth (a : ℂ → Module.End ℂ L) (z : ℂ) : Prop :=
  ∀ v (l : L →ₗ[ℂ] ℂ), ContDiffAt ℝ ∞ (fun w => l (a w v)) z

variable {a b : ℂ → Module.End ℂ L} {z : ℂ} {c d : Module.End ℂ L}

omit [FiniteDimensional ℂ L] in
theorem EndBar.ofHol (ha : ∀ v, HolAt (fun w => a w v) z) : EndBar a z 0 := by
  intro v l
  simpa only [LinearMap.zero_apply,map_zero] using ScalarBar.ofHol (ha v l)

omit [FiniteDimensional ℂ L] in
theorem EndSmooth.ofHol (ha : ∀ᶠ w in 𝓝 z, ∀ v, HolAt (fun t => a t v) w) :
    EndSmooth a z := by
  intro v l
  have ht := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (ha.mono fun _ h => h v l)
  exact ht.contDiffAt.restrict_scalars ℝ

theorem EndBar.sub (ha : EndBar a z c) (hb : EndBar b z d) :
    EndBar (fun w => a w - b w) z (c-d) :=
  fun v => barMinus (ha v) (hb v)

omit [FiniteDimensional ℂ L] in
theorem EndSmooth.sub (ha : EndSmooth a z) (hb : EndSmooth b z) :
    EndSmooth (fun w => a w - b w) z := by
  intro v l
  simp only [LinearMap.sub_apply,map_sub]
  exact (ha v l).sub (hb v l)

private theorem coords (l : L →ₗ[ℂ] ℂ) (a : Module.End ℂ L) (v : L) :
    (∑ k, (Module.finBasis ℂ L).coord k v * l (a ((Module.finBasis ℂ L) k))) =
      l (a v) := by
  simpa only [map_sum,map_smul,smul_eq_mul] using!
    congrArg (fun u => l (a u)) ((Module.finBasis ℂ L).sum_repr v)

theorem EndBar.mul (ha : EndBar a z c) (hb : EndBar b z d) :
    EndBar (fun w => a w * b w) z (c * b z + a z * d) := by
  intro v l
  let e := Module.finBasis ℂ L
  have hs := ScalarBar.sum Finset.univ
    (fun k w => e.coord k (b w v) * l (a w (e k)))
    (fun k => e.coord k (b z v) * l (c (e k)) + e.coord k (d v) * l (a z (e k)))
    (fun k => (hb v (e.coord k)).mul (ha (e k) l))
  simpa only [Finset.sum_add_distrib,e,coords,mul_apply_eq_comp,LinearMap.add_apply,map_add] using hs

theorem EndSmooth.mul (ha : EndSmooth a z) (hb : EndSmooth b z) :
    EndSmooth (fun w => a w * b w) z := by
  intro v l
  let e := Module.finBasis ℂ L
  have hs := ContDiffAt.sum (s := Finset.univ)
    (f := fun k w => e.coord k (b w v) * l (a w (e k)))
    (fun k _ => (hb v (e.coord k)).mul (ha (e k) l))
  simpa only [e,coords,mul_apply_eq_comp] using hs

private theorem trace_coord (a : Module.End ℂ L) :
    (∑ k, (Module.finBasis ℂ L).coord k (a ((Module.finBasis ℂ L) k))) =
      LinearMap.trace ℂ L a := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Module.finBasis ℂ L)]
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply]
  rfl

theorem EndBar.trace (ha : EndBar a z c) :
    ScalarBar (fun w => LinearMap.trace ℂ L (a w)) z (LinearMap.trace ℂ L c) := by
  let e := Module.finBasis ℂ L
  have hs := ScalarBar.sum Finset.univ
    (fun k w => e.coord k (a w (e k))) (fun k => e.coord k (c (e k)))
    (fun k => ha (e k) (e.coord k))
  simpa only [e,trace_coord] using hs

theorem EndSmooth.trace (ha : EndSmooth a z) :
    ContDiffAt ℝ ∞ (fun w => LinearMap.trace ℂ L (a w)) z := by
  let e := Module.finBasis ℂ L
  have hs := ContDiffAt.sum (s := Finset.univ)
    (f := fun k w => e.coord k (a w (e k))) (fun k _ => ha (e k) (e.coord k))
  simpa only [e,trace_coord] using hs

end ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
end
