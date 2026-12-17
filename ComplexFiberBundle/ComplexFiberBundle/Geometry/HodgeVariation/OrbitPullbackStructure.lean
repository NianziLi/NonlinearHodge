import ComplexFiberBundle.Geometry.HodgeVariation.PullbackVelocityFormula
noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
open TensorJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q S Z G ν η ι : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}


namespace Coordinates
variable (C : Coordinates A H e D) (hg : ComplexSemisimple H e)
    {p : FixedTensor ν (ℂ × Z) Z} (hn : C.Normal P p)

open CompactJet Exponential.UnitSection

omit [FiniteDimensional ℂ L] in
include hg hn in
theorem structure_of_pullback (a b : FrameDeformation P D) (W : TangentField j)
    (r : FrameTerm D (fieldSymbol W)) (X : fields A)
    (hX : ∀ i z, z ∈ (j.e i).target → C.field X.val i z = (W.v i z, C.τ.symm (r.val i z)))
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    {u : ℂ} {v : L} (hu : ScalarBar (W.v i) z u) (hv : DbarAt (r.val i) z v)
    (hp : PullsStructure (a.m.v i z) (b.m.v i z) (a.B.val i z) (b.B.val i z) u v) :
    (fixedOrbit A p X (C.idx i) (C.origin i z hz) (1,0)).1 =
      (a.m.v i z - b.m.v i z,C.τ.symm (a.B.val i z - b.B.val i z)) := by
  let y := axis H e z
  have hj (t : ℂ × Z) : p.J (C.idx i) y t = Complex.I • t :=
    (hn.complex i z hz).self_of_nhds t
  have he : (fixedOrbit A p X (C.idx i) (C.origin i z hz) (1,0)).1 =
      Complex.I • fderiv ℝ (C.field X.val i) z 1 - fderiv ℝ (C.field X.val i) z Complex.I := by
    change -fderiv ℝ (X.val (C.idx i)) y (p.J (C.idx i) y (1,0)) +
      (fderiv ℝ (constJ p (C.idx i)) (0,y) (0,X.val (C.idx i) y) (1,0) +
      p.J (C.idx i) y (fderiv ℝ (X.val (C.idx i)) y (1,0))) = _
    rw [C.J_derivative hn i z hz,hj,hj,zero_apply,zero_apply,zero_add,add_comm,
      ← sub_eq_add_neg]
    have hi : Complex.I • ((1 : ℂ),(0 : Z)) = (Complex.I,(0 : Z)) := by simp
    rw [hi,← C.field_derivative X.property i z hz,← C.field_derivative X.property i z hz]
  rw [he]
  apply Prod.ext
  · have hW : W.v i =ᶠ[𝓝 z] (C.projected hg X.property).v i := by
      filter_upwards [(j.e i).open_target.eventually_mem hz] with w hw
      exact congrArg Prod.fst (hX i w hw).symm
    have h := difference_of_bar_velocity hu hp.1
    rw [hW.fderiv_eq,C.projected_derivative hg X.property i z hz,
      C.projected_derivative hg X.property i z hz] at h
    exact h
  · apply C.τ.injective
    change C.τ (Complex.I • (fderiv ℝ (C.field X.val i) z 1).2 -
      (fderiv ℝ (C.field X.val i) z Complex.I).2) = C.τ (C.τ.symm _)
    rw [LinearEquiv.apply_symm_apply]
    apply eq_of_all_evaluations P
    intro ℓ
    have hr : (fun w => ℓ (r.val i w)) =ᶠ[𝓝 z] fun w => ℓ ((C.term hg X.property).val i w) := by
      filter_upwards [(j.e i).open_target.eventually_mem hz] with w hw
      have hv' : (C.term hg X.property).val i w = C.τ (C.field X.val i w).2 :=
        C.vertical_eq X.val i w hw
      rw [hv',hX i w hw,LinearEquiv.apply_symm_apply]
    have hp' := congrArg ℓ hp.2
    simp only [map_add,map_smul,smul_eq_mul] at hp'
    have h := difference_of_bar_velocity (hv ℓ) hp'
    rw [hr.fderiv_eq,C.vertical_derivative hg X.property i z hz,
      C.vertical_derivative hg X.property i z hz] at h
    rw [map_sub,map_smul,map_sub,map_smul,map_sub]
    exact h

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
