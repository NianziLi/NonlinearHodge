import ComplexFiberBundle.Geometry.HodgeVariation.OrbitPullbackReading
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicChernSection

noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge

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
    (M : HitchinConnection P D)

open CompactJet Exponential.UnitSection
omit [FiniteDimensional ℂ L] in
include hg hn in
private theorem axis_structure (m n : BeltramiRep j) (B B₀ : ι → ℂ → L) (W : TangentField j)
    (r : FrameTerm D (fieldSymbol W)) (X : fields A)
    (hX : ∀ i z, z ∈ (j.e i).target → C.field X.val i z = (W.v i z, C.τ.symm (r.val i z)))
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    {u : ℂ} {v : L} (hu : ScalarBar (W.v i) z u) (hv : DbarAt (r.val i) z v)
    (hp : PullsStructure (m.v i z) (n.v i z) (B i z) (B₀ i z) u v) :
    (fixedOrbit A p X (C.idx i) (C.origin i z hz) (1,0)).1 =
      (m.v i z - n.v i z,C.τ.symm (B i z - B₀ i z)) := by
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

include hg hn in
/-- Read the actual infinitesimal orbit on the identity section from
the two principal pullback equations, with no choice of representatives
for the derivatives of the field beyond its values on chart targets. -/
theorem axis_of_velocities (m n : BeltramiRep j) (B B₀ ψ ψ₀ : ι → ℂ → L) (W : TangentField j)
    (r : FrameTerm D (fieldSymbol W))
    (hp : ∀ i z, z ∈ (j.e i).target → ∃ (u : ℂ) (v : L),
      ScalarBar (W.v i) z u ∧ DbarAt (r.val i) z v ∧
      PullsStructure (m.v i z) (n.v i z) (B i z) (B₀ i z) u v ∧
      PullsHiggs P i z m n (W.v i) (r.val i z) (ψ i z) (ψ₀ i z))
    (X : fields A)
    (hX : ∀ i z, z ∈ (j.e i).target → C.field X.val i z = (W.v i z, C.τ.symm (r.val i z)))
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    readValue C (C.coefficient P) (fixedOrbit A p X) i z =
      ((m.v i z - n.v i z,C.τ.symm (B i z - B₀ i z)),
        C.τ.symm (ψ i z - ψ₀ i z)) := by
  obtain ⟨u,v,hu,hv,hJ,hΦ⟩ := hp i z hz
  let R := fixedOrbit A p X (C.idx i) (C.origin i z hz)
  have hR : (R (1,0)).1 = (m.v i z - n.v i z,C.τ.symm (B i z - B₀ i z)) :=
    C.axis_structure hg hn m n B B₀ W r X hX i z hz hu hv hJ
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
