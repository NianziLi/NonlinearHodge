import ComplexFiberBundle.Algebra.LieGroups.SemisimpleAdjointCovering
import ComplexFiberBundle.Geometry.HodgeVariation.RelativeHolomorphicCoefficient
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexJacobian
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NonlinearHodge.PaperGeometry.MultiComplexRegularity

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ComplexSemisimple
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {H : Charts G Z η} {e : η}


open NzLean.Algebra.SemisimpleAdjointCovering
open private local_parameter inner_unique from ComplexFiberBundle.Algebra.LieGroups.SemisimpleAdjointCovering

structure LiftChart (H : Charts G Z η) (e : η) where
  s : (Z →L[ℂ] Z) → Z
  center : s 1 = H.c e 1
  hol : ∀ᶠ T in 𝓝 (1 : Z →L[ℂ] Z), ContDiffAt ℂ ∞ s T
  right : ∀ᶠ T in 𝓝 (1 : Z →L[ℂ] Z),
    (∀ x y, T (tangentBracket H e x y) = tangentBracket H e (T x) (T y)) →
      adjointAt H e ((H.c e).symm (s T)) = T
  left : ∀ᶠ g in 𝓝 (1:G), s (adjointAt H e g) = H.c e g

def LiftChart.lift (K : LiftChart H e) (T : Z →L[ℂ] Z) : G :=
  (H.c e).symm (K.s T)

omit [IsTopologicalGroup G] in
private theorem op_inner (h : ComplexSemisimple H e) (B : Z →L[ℂ] (Z →L[ℂ] Z))
    (he : ∀ x y, B x y = tangentBracket H e x y) :
    Function.Injective B ∧ (∀ D, IsDerivation B D → ∃! x, B x = D) := by
  let _ := h.chartRing
  let _ := h.chartAlgebra
  let _ : LieAlgebra.IsSemisimple ℂ Z := h.semisimple_chart
  have hi (D : Z →L[ℂ] Z) (hd : IsDerivation B D) : ∃! x, B x = D := by
    have hder : ∀ x y, D.toLinearMap ⁅x,y⁆ = ⁅D.toLinearMap x,y⁆ + ⁅x,D.toLinearMap y⁆ := by
      intro x y
      have t := hd x y
      rw [he,he,he] at t
      exact t
    obtain ⟨x,hx,hu⟩ := inner_unique Z D.toLinearMap hder
    refine ⟨x,ContinuousLinearMap.ext (fun y => (he x y).trans (hx y)),?_⟩
    intro u hU
    exact hu u (fun y => (he u y).symm.trans (DFunLike.congr_fun hU y))
  refine ⟨?_,hi⟩
  intro x y hxy
  have hder : IsDerivation B (B x) := by
    intro a b
    simp only [he]
    exact leibniz_lie x a b
  exact (hi (B x) hder).unique rfl hxy.symm

theorem adjoint_lift_chart (h : ComplexSemisimple H e) : Nonempty (LiftChart H e) := by
  let _ : CompleteSpace Z := FiniteDimensional.completeSpace ℂ _
  let c := H.c e
  let p := c 1
  let F := fun z => adjointAt H e (c.symm z)
  let a := fun z => F (z+p)
  let B := fderiv ℂ F p
  have hp : p ∈ c.target := c.map_source h.identityChart
  have ha : a 0 = 1 := by
    simp only [a,F,p,c,zero_add,(H.c e).left_inv h.identityChart,h.adjoint_unit]
    rfl
  have hF : ContDiffAt ℂ ∞ F p :=
    (differentiableOn_contDiffOn_complex c.open_target
      (f := F) (fun z hz => (h.adjoint_hol e z hz).differentiableWithinAt)).contDiffAt
      (c.open_target.mem_nhds hp)
  have hd : HasFDerivAt a B 0 := by
    have hf : HasFDerivAt F B (0 + p) := by
      rw [zero_add]
      exact (hF.differentiableAt (by simp)).hasFDerivAt
    exact hf.comp 0 ((hasFDerivAt_id (𝕜:=ℂ) (0:Z)).add_const p)
  have hca : ContDiffAt ℂ 1 a 0 := by
    have hf : ContDiffAt ℂ 1 F (0 + p) := by rw [zero_add]; exact hF.of_le (by simp)
    exact hf.comp 0 (contDiffAt_id.add contDiffAt_const)
  have he (x y) : B x y = tangentBracket H e x y := by
    have hf := (hF.differentiableAt (by simp)).hasFDerivAt
    have ht := (hf.clm_apply (hasFDerivAt_const (𝕜:=ℂ) y p)).fderiv
    change B x y = fderiv ℂ (fun z => F z y) p x
    rw [ht]
    simp [B]
  obtain ⟨hin,hinner⟩ := op_inner h B he
  have hpres (x) : Preserves B (a x) := by
    intro y z
    rw [he,he]
    exact h.adjoint_bracket _ y z
  obtain ⟨s,hs,hdiff,_,hr,hl⟩ := local_parameter B hin hinner a ha hca hd hpres
  have hh : ∀ᶠ T in 𝓝 (1 : Z →L[ℂ] Z), DifferentiableAt ℂ s T :=
    (hdiff.eventually (by simp)).mono fun _ hx => hx.differentiableAt (by simp)
  obtain ⟨U,hU,ho,hm⟩ := mem_nhds_iff.mp hh
  have hcd := differentiableOn_contDiffOn_complex ho
    (f := s) (fun z hz => (hU hz).differentiableWithinAt)
  refine ⟨⟨fun T => s T + p,by rw [hs,zero_add],?_,?_,?_⟩⟩
  · filter_upwards [ho.mem_nhds hm] with T hT
    exact (hcd.contDiffAt (ho.mem_nhds hT)).add contDiffAt_const
  · filter_upwards [hr] with T hT hbr
    apply hT
    intro x y
    rw [he,he]
    exact hbr _ _
  · have ht : Tendsto (fun g => c g - p) (𝓝 (1:G)) (𝓝 0) := by
      simpa only [show c 1 = p from rfl,sub_self] using
        (c.continuousAt h.identityChart).tendsto.sub (tendsto_const_nhds (x:=p))
    filter_upwards [ht.eventually hl,c.open_source.mem_nhds h.identityChart] with g hg hg'
    change s (adjointAt H e (c.symm (c g - p + p))) = c g - p at hg
    rw [sub_add_cancel,c.left_inv hg'] at hg
    exact (congrArg (· + p) hg).trans (sub_add_cancel _ _)

variable (h : ComplexSemisimple H e)

include h in
theorem adjoint_continuous : Continuous (adjointAt H e) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  obtain ⟨j,hg⟩ := H.cover g
  have ha := (h.adjoint_hol j _ ((H.c j).map_source hg)).continuousAt.comp
    ((H.c j).continuousAt hg)
  apply ha.congr_of_eventuallyEq
  filter_upwards [(H.c j).open_source.mem_nhds hg] with y hy
  simp only [Function.comp_apply,(H.c j).left_inv hy]

namespace LiftChart
variable (K : LiftChart H e)

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
include h in
theorem lift_one : K.lift 1 = 1 := by
  rw [lift,K.center,(H.c e).left_inv h.identityChart]

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
include h in
theorem lift_regular : ∀ᶠ T in 𝓝 (1 : Z →L[ℂ] Z),
    ContinuousAt K.lift T ∧ K.s T ∈ (H.c e).target ∧
    K.lift T ∈ (H.c e).source ∧ H.c e (K.lift T) = K.s T := by
  have hs : Tendsto K.s (𝓝 (1 : Z →L[ℂ] Z)) (𝓝 (H.c e 1)) :=
    K.center ▸ K.hol.self_of_nhds.continuousAt.tendsto
  filter_upwards [K.hol,hs ((H.c e).open_target.mem_nhds
    ((H.c e).map_source h.identityChart))] with T hT ht
  exact ⟨((H.c e).symm.continuousAt ht).comp hT.continuousAt,
    ht,(H.c e).map_target ht,(H.c e).right_inv ht⟩

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
include h in
theorem lift_tendsto : Tendsto K.lift (𝓝 1) (𝓝 (1:G)) := by
  simpa only [K.lift_one h] using (K.lift_regular h).self_of_nhds.1.tendsto

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
include h in
theorem lift_adjoint : ∀ᶠ g in 𝓝 (1:G), K.lift (adjointAt H e g) = g := by
  filter_upwards [K.left,(H.c e).open_source.mem_nhds h.identityChart] with g hg hm
  rw [lift,hg,(H.c e).left_inv hm]

end LiftChart

include h in
theorem local_kernel :
    ∀ᶠ g in 𝓝 (1:G), adjointAt H e g = 1 → g = 1 := by
  obtain ⟨K⟩ := adjoint_lift_chart h
  filter_upwards [K.lift_adjoint h] with g hg he
  rw [← hg,he,K.lift_one h]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ComplexSemisimple
end
