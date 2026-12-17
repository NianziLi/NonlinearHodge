import ComplexFiberBundle.Geometry.HodgeVariation.SemiHarmonicOrbitJets
import ComplexFiberBundle.Geometry.HodgeVariation.ParameterTensorJet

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

omit [FiniteDimensional ℂ Z] [FiniteDimensional ℂ L] in
include hg in
theorem switch_derivative (i k : ι) (x : S) (hi : x ∈ (j.e i).source)
    (hk : x ∈ (j.e k).source) :
    ∃ g : G, let q := axis H e (j.e k x)
    let f := switchChart A (C.idx i) (C.idx k) g
    q ∈ (A.c (A.tr (C.idx k) g⁻¹)).target ∧
    (A.c (A.tr (C.idx k) g⁻¹)).symm q ∈ (A.c (C.idx i)).source ∧
    f q = axis H e (j.e i x) ∧
    (∀ y, C.τ (adjointAt H e g y) = J.g i k x (C.τ y)) ∧
    ∀ U, let V := fderiv ℝ f q U
    V.1 = j.jac k i x * U.1 ∧
    C.τ V.2 = J.g i k x (C.τ U.2) + V.1 • D.delta i k x := by
  obtain ⟨u,hm,ha,hd,he⟩ := C.overlap i k x hi hk
  let g := u (j.e i x)
  let q := axis H e (j.e k x)
  let f := switchChart A (C.idx i) (C.idx k) g
  let y := H.c e 1
  let w := fun z => j.e i ((j.e k).symm z)
  have hw : w (j.e k x) = j.e i x := by simp only [w,(j.e k).left_inv hk]
  have hy : (H.c e).symm y = 1 := (H.c e).left_inv hg.identityChart
  have hq := C.mem k _ ((j.e k).map_source hk)
  have ht : q ∈ (A.c (A.tr (C.idx k) g⁻¹)).target := by rw [A.tr_target]; exact hq
  have h0 : f q = axis H e (j.e i x) := by
    have h := he.self_of_nhds
    change f q = (w (j.e k x),H.c e (u (w (j.e k x)) * (H.c e).symm y * g⁻¹)) at h
    rw [hw,hy,mul_one,show u (j.e i x) = g from rfl,mul_inv_cancel] at h
    exact h
  have hf : DifferentiableAt ℝ f q :=
    (A.change _ _ q ht hm).differentiableAt (by simp)
  refine ⟨g,ht,hm,h0,ha,fun U => ?_⟩
  let V := fderiv ℝ f q U
  have hvel : fderiv ℝ f q U = V := rfl
  have hu : fderiv ℝ f q (U.1,0) =
      (j.jac k i x * U.1,(j.jac k i x * U.1) • C.τ.symm (D.delta i k x)) := by
    have dz : HasDerivAt w (j.jac k i x) (j.e k x) :=
      (j.compatible k i x hk hi).hasDerivAt
    change HasDerivAt (fun z => H.c e (u z * g⁻¹)) (C.τ.symm (D.delta i k x)) (j.e i x) at hd
    rw [← hw] at hd
    let a := fun z : ℂ => (z,y)
    have da := ((hasFDerivAt_id (𝕜 := ℝ) (j.e k x)).prodMk (hasFDerivAt_const y (j.e k x)))
    have dd := (dz.prodMk (hd.scomp (j.e k x) dz)).hasFDerivAt.restrictScalars ℝ
    have hs : f ∘ a =ᶠ[𝓝 (j.e k x)] fun z => (w z,H.c e (u (w z) * g⁻¹)) := by
      have ac : ContinuousAt a (j.e k x) := continuousAt_id.prodMk_nhds continuousAt_const
      filter_upwards [ac.eventually he] with z hz
      change f (a z) = (w z,H.c e (u (w z) * (H.c e).symm y * g⁻¹)) at hz
      rw [hy,mul_one] at hz
      exact hz
    have hdd := (hf.hasFDerivAt.comp (f := a) (j.e k x) da).unique (dd.congr_of_eventuallyEq hs)
    have hh := DFunLike.congr_fun hdd U.1
    change fderiv ℝ f q (U.1,0) = (U.1 * j.jac k i x,U.1 • j.jac k i x • C.τ.symm (D.delta i k x)) at hh
    rw [smul_smul,mul_comm U.1] at hh
    exact hh
  have hr : fderiv ℝ f q (0,U.2) = (0,adjointAt H e g U.2) := by
    let a := fun v : Z => (j.e k x,v)
    have da := (hasFDerivAt_const (𝕜 := ℝ) (j.e k x) y).prodMk (hasFDerivAt_id y)
    have dd := ((hasFDerivAt_const (𝕜 := ℝ) (j.e i x) y).prodMk
      ((hg.conjugate_derivative g).restrictScalars ℝ))
    have hs : f ∘ a =ᶠ[𝓝 y] fun v => (j.e i x,conjugateChart H e g v) := by
      have ac : ContinuousAt a y := continuousAt_const.prodMk_nhds continuousAt_id
      filter_upwards [ac.eventually he] with v hv
      change f (a v) = (w (j.e k x),H.c e (u (w (j.e k x)) * (H.c e).symm v * g⁻¹)) at hv
      rw [hw] at hv
      exact hv
    exact DFunLike.congr_fun ((hf.hasFDerivAt.comp (f := a) y da).unique
      (dd.congr_of_eventuallyEq hs)) U.2
  have hs : fderiv ℝ f q (U.1,0) + fderiv ℝ f q (0,U.2) = V := by
    rw [← map_add]
    simpa using hvel
  rw [hu,hr] at hs
  have h₁ : j.jac k i x * U.1 = V.1 := by simpa using congrArg Prod.fst hs
  have h₂ : V.1 • C.τ.symm (D.delta i k x) + adjointAt H e g U.2 = V.2 := by
    rw [h₁] at hs
    exact congrArg Prod.snd hs
  refine ⟨h₁.symm,?_⟩
  rw [← h₂,map_add,map_smul,LinearEquiv.apply_symm_apply,ha,add_comm]

theorem jac_chain (i k : ι) (x : S) (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    j.jac k i x * j.jac i k x = 1 := by
  have h₁ := (j.compatible i k x hi hk).hasDerivAt
  have h₂ := (j.compatible k i x hk hi).hasDerivAt
  let g := fun z => j.e k ((j.e i).symm z)
  let f := fun z => j.e i ((j.e k).symm z)
  have he : g (j.e i x) = j.e k x := by simp only [g,(j.e i).left_inv hi]
  have h₂' : HasDerivAt f (j.jac k i x) (g (j.e i x)) := by rw [he]; exact h₂
  have hq : f ∘ g =ᶠ[𝓝 (j.e i x)] id := by
    have hd := (j.e i).symm.continuousAt ((j.e i).map_source hi)
    filter_upwards [(j.e i).open_target.eventually_mem ((j.e i).map_source hi),
      hd.eventually ((j.e k).open_source.eventually_mem (by rwa [(j.e i).left_inv hi]))] with y hy hy'
    simp only [Function.comp_apply,g,f,(j.e k).left_inv hy',(j.e i).right_inv hy,id_eq]
  exact (h₂'.comp (j.e i x) h₁).unique ((hasDerivAt_id _).congr_of_eventuallyEq hq)

end Coordinates

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q S E G ν : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z F : Type*} {m : ℕ} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Set (Fin m → ℂ)} {b : Fin m → ℂ} {i : ν} {x : E} {A : Atlas Q E S G ν}
    {K : ν → (Fin m → ℂ) × E → (Fin m → ℂ) →L[ℝ] E} {R : ν → (Fin m → ℂ) × E → E →L[ℝ] E}
    {θ : ν → (Fin m → ℂ) × E → E →L[ℝ] Z}


theorem recentered {η : Type*} {H : Charts G Z η} {e : η}
    (h : HolomorphicPair A F U K R θ) (hp : PrincipalHiggs A H e U θ) (hb : b ∈ U)
    {k : ν} {g : G} (hx : x ∈ (A.c k).target)
    (ht : x ∈ (A.c (A.tr k g⁻¹)).target)
    (hy : (A.c (A.tr k g⁻¹)).symm x ∈ (A.c i).source)
    (v : Fin m → ℂ) (u : E) :
    let f := (A.c i) ∘ (A.c (A.tr k g⁻¹)).symm
    let T := fderiv ℝ f x
    T (variation (R k) b v x u) = variation (R i) b v (f x) (T u) ∧
    variation (θ i) b v (f x) (T u) = adjointAt H e g (variation (θ k) b v x u) := by
  intro f T
  have hs := (h.smooth b hb k x hx).2
  have hs' := (h.smooth b hb i (f x) ((A.c i).map_source hy)).2
  have lo : ∀ᶠ t in 𝓝 (0 : ℝ), line b v t ∈ U := by
    apply (along b v).continuousAt.eventually
    rw [line_zero]
    exact h.op.eventually_mem hb
  have d₁ := (along_parameter (hs.1.differentiableAt (by simp)) v).clm_apply
    (hasDerivAt_const (0 : ℝ) u)
  have d₂ := (along_parameter (hs.2.differentiableAt (by simp)) v).clm_apply
    (hasDerivAt_const (0 : ℝ) u)
  have e₁ := (along_parameter (hs'.1.differentiableAt (by simp)) v).clm_apply
    (hasDerivAt_const (0 : ℝ) (T u))
  have e₂ := (along_parameter (hs'.2.differentiableAt (by simp)) v).clm_apply
    (hasDerivAt_const (0 : ℝ) (T u))
  simp only [map_zero,add_zero] at d₁ d₂ e₁ e₂
  constructor
  · apply (T.hasFDerivAt.comp_hasDerivAt 0 d₁).unique
    apply e₁.congr_of_eventuallyEq
    filter_upwards [lo] with t hm
    have he := congrArg Prod.snd (h.transition _ hm _ _ x ht hy (0,u))
    rw [h.rightHolomorphic _ hm k g⁻¹ x hx] at he
    simp only [total,tangentChange,map_zero,zero_add] at he
    exact he
  · apply e₂.unique
    apply (((adjointAt H e g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 d₂).congr_of_eventuallyEq
    filter_upwards [lo] with t hm
    have he := h.formOverlap _ hm _ _ x ht hy u
    rw [(hp _ hm k x hx).2 g⁻¹ u,inv_inv] at he
    exact he.symm

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
