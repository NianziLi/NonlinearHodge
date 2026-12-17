import ComplexFiberBundle.Geometry.HodgeVariation.OrbitPullbackStructure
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

include hg hn in
/-- Read the actual infinitesimal orbit on the identity section from
the two principal pullback equations, with no choice of representatives
for the derivatives of the field beyond its values on chart targets. -/
theorem read_of_pullback (a b : FrameDeformation P D) (W : TangentField j)
    (r : FrameTerm D (fieldSymbol W))
    (hp : ∀ i z, z ∈ (j.e i).target → ∃ (u : ℂ) (v : L),
      ScalarBar (W.v i) z u ∧ DbarAt (r.val i) z v ∧
      PullsStructure (a.m.v i z) (b.m.v i z) (a.B.val i z) (b.B.val i z) u v ∧
      PullsHiggs P i z a.m b.m (W.v i) (r.val i z) (a.p.val i z) (b.p.val i z))
    (X : fields A)
    (hX : ∀ i z, z ∈ (j.e i).target → C.field X.val i z = (W.v i z, C.τ.symm (r.val i z)))
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    readValue C (C.coefficient P) (fixedOrbit A p X) i z =
      ((a.m.v i z - b.m.v i z,C.τ.symm (a.B.val i z - b.B.val i z)),
        C.τ.symm (a.p.val i z - b.p.val i z)) := by
  obtain ⟨u,v,hu,hv,hJ,hΦ⟩ := hp i z hz
  let R := fixedOrbit A p X (C.idx i) (C.origin i z hz)
  have hR : (R (1,0)).1 = (a.m.v i z - b.m.v i z,C.τ.symm (a.B.val i z - b.B.val i z)) :=
    C.structure_of_pullback hg hn a b W r X hX i z hz hu hv hJ
  rw [readValue,dite_eq_left hz]
  change ((R (1,0)).1,(R (1,0)).2 - (R (1,0)).1.1 •
    ((2 * Complex.I)⁻¹ • C.coefficient P i z)) = _
  rw [hR]
  rw [Prod.mk.injEq]
  refine ⟨rfl,?_⟩
  let k := C.coefficient P i
  let U := (C.projected hg X.property).v i
  let f := fun w => U w • k w
  have hk : DifferentiableAt ℂ k z := hn.smooth i z hz
  have dU : DifferentiableAt ℝ U z :=
    ((C.projected hg X.property).smooth i z hz).differentiableAt (by simp)
  have df : DifferentiableAt ℝ f z := dU.smul (hk.restrictScalars ℝ)
  have hvel : (R (1,0)).2 = fderiv ℝ f z 1 +
      tangentBracket H e (k z) (C.field X.val i z).2 := by
    have h := C.form_velocity hg X.property hn (v := fixedOrbit A p X)
      (w := 0) (sub_zero _) i z hz 1
    have h' : (R (1,0)).2 = fderiv ℝ f z 1 +
        (1 : ℂ) • tangentBracket H e (k z) (C.field X.val i z).2 :=
      (sub_zero (R (1,0)).2).symm.trans h
    rwa [one_smul] at h'
  have hc : C.τ ((2 * Complex.I)⁻¹ • C.coefficient P i z) = higgsPart P i z := by
    rw [map_smul]
    change (2 * Complex.I)⁻¹ • C.τ (C.τ.symm ((2 * Complex.I) • higgsPart P i z)) = _
    rw [LinearEquiv.apply_symm_apply,inv_smul_smul₀
      (mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) Complex.I_ne_zero)]
  apply C.τ.injective
  rw [LinearEquiv.apply_symm_apply,map_sub,map_smul,hc,hvel,map_add,C.bracket,hX i z hz]
  have hk' : C.τ (k z) = fullHiggs P i z := LinearEquiv.apply_symm_apply C.τ _
  rw [hk',LinearEquiv.apply_symm_apply]
  apply eq_of_all_evaluations P
  intro ℓ
  have hs : (fun w => ℓ (W.v i w • fullHiggs P i w)) =ᶠ[𝓝 z] (C.functional ℓ) ∘ f := by
    filter_upwards [(j.e i).open_target.eventually_mem hz] with w hw
    change _ = ℓ (C.τ ((C.field X.val i w).1 • C.τ.symm (fullHiggs P i w)))
    rw [hX i w hw,map_smul C.τ,LinearEquiv.apply_symm_apply]
  have hl := ((C.functional ℓ).restrictScalars ℝ).hasFDerivAt.comp (f := f) z df.hasFDerivAt
  have hd : fderiv ℝ (fun w => ℓ (W.v i w • fullHiggs P i w)) z 1 =
      ℓ (C.τ (fderiv ℝ f z 1)) :=
    DFunLike.congr_fun (hl.congr_of_eventuallyEq hs).fderiv 1
  rw [map_sub,map_add,← hd]
  exact higgs_of_pullback_velocity hΦ ℓ

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
