import ComplexFiberBundle.Geometry.HodgeVariation.RelativeHolomorphicCoefficient
import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalFrameField

noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ComplexSemisimple

variable {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {H : Charts G Z η} {e : η}

/-- Differentiating the identity Ad(g⁻¹) (Ad(g) v) = v gives the
infinitesimal action on coefficients written in the moving frame. -/
theorem inverse_adjoint_velocity (h : ComplexSemisimple H e) (u v : Z) :
    fderiv ℝ (fun y => adjointAt H e ((H.c e).symm y)⁻¹ v) (H.c e 1) u =
      tangentBracket H e v u := by
  let a := H.c e 1
  let A := fun y => adjointAt H e ((H.c e).symm y)⁻¹
  let B := actionCurve H e v
  have hA : DifferentiableAt ℂ A a :=
    h.adjoint_inv_hol e a ((H.c e).map_source h.identityChart)
  have hB : DifferentiableAt ℂ B a := h.actionCurve_diff v
  have eA : A a = ContinuousLinearMap.id ℂ Z := by
    simp only [A,a,(H.c e).left_inv h.identityChart,inv_one,h.adjoint_unit]
  have eB : B a = v := by
    simp only [B,actionCurve,a,(H.c e).left_inv h.identityChart,h.adjoint_unit,
      ContinuousLinearMap.id_apply]
  have he : (fun y => A y (B y)) = fun _ => v :=
    funext fun y => h.adjoint_inverse ((H.c e).symm y) v
  have hd := hA.hasFDerivAt.clm_apply hB.hasFDerivAt
  rw [he,eA,eB] at hd
  have hs : tangentBracket H e u v + fderiv ℂ A a u v = 0 :=
    congrArg (fun L : Z →L[ℂ] Z => L u) (hd.unique (hasFDerivAt_const v a))
  have hv := (hA.hasFDerivAt.clm_apply (hasFDerivAt_const v a)).restrictScalars ℝ
  change fderiv ℝ (fun y => A y v) a u = _
  rw [hv.fderiv]
  change A a 0 + fderiv ℂ A a u v = _
  rw [map_zero,zero_add,← neg_eq_iff_add_eq_zero.mpr hs]
  let _ := h.chartRing
  exact lie_skew v u

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ComplexSemisimple
end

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


def localized (H : Charts G Z η) (e : η) (K : ℂ → Z) (q : ℂ × Z) :=
  adjointAt H e ((H.c e).symm q.2)⁻¹ (K q.1)

theorem localized_d (hg : ComplexSemisimple H e) {K : ℂ → Z} {z : ℂ}
    (hd : DifferentiableAt ℂ K z) :
    DifferentiableAt ℝ (localized H e K) (axis H e z) ∧
    ∀ u : ℂ × Z, fderiv ℝ (localized H e K) (axis H e z) u =
      fderiv ℝ K z u.1 + tangentBracket H e (K z) u.2 := by
  let y := H.c e 1
  let f := localized H e K
  have hy : (H.c e).symm y = 1 := (H.c e).left_inv hg.identityChart
  have ha := hg.adjoint_inv_hol e y ((H.c e).map_source hg.identityChart)
  have hf : DifferentiableAt ℝ f (z,y) := ((ha.comp (f := Prod.snd) (z,y)
    differentiableAt_snd).clm_apply (hd.comp (f := Prod.fst) (z,y)
      differentiableAt_fst)).restrictScalars ℝ
  refine ⟨hf,fun u => ?_⟩
  have h₁ : fderiv ℝ f (z,y) (u.1,0) = fderiv ℝ K z u.1 := by
    have hs : f ∘ (fun a => (a,y)) = K := by
      funext a
      simp only [f,localized,Function.comp_apply,hy,inv_one,hg.adjoint_unit]
      rfl
    have hh := (hf.hasFDerivAt.comp (f := fun a => (a,y)) z
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const y z))).fderiv
    rw [hs] at hh
    exact DFunLike.congr_fun hh.symm u.1
  have h₂ : fderiv ℝ f (z,y) (0,u.2) = tangentBracket H e (K z) u.2 := by
    have hh := (hf.hasFDerivAt.comp (f := fun a => (z,a)) y
      ((hasFDerivAt_const z y).prodMk (hasFDerivAt_id y))).fderiv
    exact (DFunLike.congr_fun hh.symm u.2).trans
      (hg.inverse_adjoint_velocity u.2 (K z))
  rw [← h₁,← h₂,← map_add]
  simp [f,axis,y]

def formL (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℂ Z] :
    Z →L[ℝ] ((ℂ × Z) →L[ℝ] Z) :=
  (ContinuousLinearMap.restrictScalarsL ℂ (ℂ × Z) Z ℝ ℝ).comp
    ((ContinuousLinearMap.smulRightL ℂ (ℂ × Z) Z
      (ContinuousLinearMap.fst ℂ ℂ Z)).restrictScalars ℝ)

namespace Coordinates

variable (C : Coordinates A H e D) (hg : ComplexSemisimple H e)
    {p : FixedTensor ν (ℂ × Z) Z} (hn : C.Normal P p)

def coefficient (P : HiggsData J) (i : ι) (z : ℂ) := C.τ.symm (fullHiggs P i z)

omit [FiniteDimensional ℂ L] in
include hg hn in
theorem form_derivative (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (u : ℂ × Z)
    (r : ℂ × Z) :
    fderiv ℝ (constΦ p (C.idx i)) ((0 : ℂ),axis H e z) (0,u) r =
      r.1 • (fderiv ℝ (C.coefficient P i) z u.1 +
        tangentBracket H e (C.coefficient P i z) u.2) := by
  let F := localized H e (C.coefficient P i)
  let q := ((0 : ℂ),axis H e z)
  have he : constΦ p (C.idx i) =ᶠ[𝓝 q] (formL Z) ∘ F ∘ Prod.snd := by
    have hd : ContinuousAt (fun y : ℂ × ℂ × Z => y.2) q := continuousAt_snd
    filter_upwards [hd.eventually (hn.form i z hz)] with y hy
    exact ContinuousLinearMap.ext (hy)
  obtain ⟨hf,hu⟩ := localized_d hg (K := C.coefficient P i) (hn.smooth i z hz)
  have hh := ((formL Z).hasFDerivAt.comp (f := F) (axis H e z) hf.hasFDerivAt).comp
    (f := Prod.snd) q (ContinuousLinearMap.snd ℝ ℂ (ℂ × Z)).hasFDerivAt
  rw [← hu]
  exact DFunLike.congr_fun (DFunLike.congr_fun (hh.congr_of_eventuallyEq he).fderiv (0,u)) r

end Coordinates

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
