import ComplexFiberBundle.Geometry.HodgeVariation.AdjointCorrection
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeJetLimit
import ComplexFiberBundle.Geometry.HodgeVariation.CenteredGroupCoordinates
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

variable (h : ComplexSemisimple H e)

open ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso

namespace GaugeLimit

variable {a : ℕ → ℂ → G} {A : ℂ → Op Z} {U : Set ℂ}
    (D : GaugeLimit H e a A U) (K : LiftChart H e) {z : ℂ}

omit [IsTopologicalGroup G] in
theorem of_uniform (ho : IsOpen U)
    (hc : ∀ z ∈ U, ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z, ContinuousAt (a p.1) p.2)
    (hl : TendstoLocallyUniformlyOn (fun n y => adjointAt H e (a n y)) A atTop U)
    (hb : ∀ z ∈ U, Function.Bijective (A z))
    (hp : ∀ z ∈ U, ∀ x y, A z (tangentBracket H e x y) = tangentBracket H e (A z x) (A z y))
    (hd : ∀ z ∈ U, ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z,
      DifferentiableAt ℂ (fun y => adjointAt H e (a p.1 y)) p.2) :
    GaugeLimit H e a A U := by
  let _ : CompleteSpace Z := FiniteDimensional.completeSpace ℂ _
  have hh : ∀ z ∈ U, DifferentiableAt ℂ A z := fun _ hz => holomorphic_limit ho hl hd hz
  refine ⟨ho,hc,?_,hb,hp,hh,hd⟩
  intro z hz
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨W,hW,hw⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp hl _ (half_pos hε) z hz
  rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds hz)] at hW
  have h₁ := (hh z hz).continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [tendsto_fst.eventually hw,tendsto_snd.eventually h₁,
    tendsto_snd.eventually (show ∀ᶠ y in 𝓝 z, y ∈ W from hW)] with p h₂ h₃ h₄
  exact (dist_triangle _ (A p.2) _).trans_lt ((add_lt_add
    ((dist_comm _ _).trans_lt (h₂ p.2 h₄)) (Metric.mem_ball.mp h₃)).trans_eq (add_halves ε))

include h

theorem groupAt_of_adjoint {f : ℂ → G}
    (hc : ContinuousAt f z)
    (hd : DifferentiableAt ℂ (fun y => adjointAt H e (f y)) z) :
    GroupAt H f z := by
  obtain ⟨L⟩ := h.adjoint_lift_chart
  let F := fun y => adjointAt H e (f y) * adjointAt H e (f z)⁻¹
  have he : F z = 1 := h.ad_mul_inv _
  have hs : DifferentiableAt ℂ L.s (F z) := by
    rw [he]
    exact L.hol.self_of_nhds.differentiableAt (by simp)
  have hm : (L.s ∘ F) z ∈ (H.c e).target := by
    rw [Function.comp_apply,he,L.center]
    exact (H.c e).map_source h.identityChart
  have hF : DifferentiableAt ℂ F z := hd.mul (differentiableAt_const _)
  have hh := (GroupAt.of_param h (hs.comp z hF) hm).mul (GroupAt.const H (f z) z) h
  have ht : Tendsto (fun y => f y * (f z)⁻¹) (𝓝 z) (𝓝 1) := by
    simpa only [mul_inv_cancel] using hc.tendsto.mul (tendsto_const_nhds (x := (f z)⁻¹))
  have hg : (fun y => L.lift (F y) * f z) =ᶠ[𝓝 z] f := by
    filter_upwards [ht.eventually (L.lift_adjoint h)] with y hy
    rw [show F y = adjointAt H e (f y * (f z)⁻¹) from (h.ad_mul _ _).symm,hy,
      inv_mul_cancel_right]
  refine ⟨hc,?_⟩
  intro i hi
  have hx : L.lift (F z) * f z ∈ (H.c i).source := by
    rw [he,L.lift_one h,one_mul]
    exact hi
  apply (hh.2 i hx).congr_of_eventuallyEq
  exact hg.symm.fun_comp _

include D

omit [IsTopologicalGroup G] in
theorem correction_hol (hz : z ∈ U) :
    ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z,
      K.correction (a p.1 p.2) (A p.2) ∈ (H.c e).source ∧
      DifferentiableAt ℂ (fun y => H.c e (K.correction (a p.1 y) (A y)) - H.c e 1) p.2 := by
  let _ : CompleteSpace Z := FiniteDimensional.completeSpace ℂ _
  filter_upwards [(D.error_limit hz).eventually K.hol,
    (D.error_limit hz).eventually (K.lift_regular h),D.eventuallyHol z hz,
    tendsto_snd.eventually (show ∀ᶠ w in 𝓝 z, w ∈ U from D.openSet.mem_nhds hz)]
    with p hp hr hc hy
  let F := fun y => adjointAt H e (a p.1 y) * Ring.inverse (A y)
  have hd : DifferentiableAt ℂ F p.2 :=
    hc.mul ((D.hol p.2 hy).inverse (op_unit (D.bij p.2 hy)))
  have hs := (hp.differentiableAt (by simp)).comp p.2 hd
  have h₁ := (GroupAt.of_param h hs hr.2.1).2 e hr.2.2.1
  exact ⟨hr.2.2.1,h₁.sub (differentiableAt_const _)⟩

omit [IsTopologicalGroup G] in
theorem correction_jets (k : ℕ) :
    TendstoLocallyUniformlyOn (fun n => iteratedDeriv k
      (fun y => H.c e (K.correction (a n y) (A y)) - H.c e 1)) (fun _ => 0) atTop U := by
  let _ : CompleteSpace Z := FiniteDimensional.completeSpace ℂ _
  let F := fun n y => H.c e (K.correction (a n y) (A y)) - H.c e 1
  have hc : TendstoLocallyUniformlyOn F (fun _ => 0) atTop U := by
    apply joint_locally_uniform D.openSet
    intro z hz
    have ht := (((H.c e).continuousAt h.identityChart).tendsto.comp
      (D.correction_limit h K hz)).sub (tendsto_const_nhds (x := H.c e 1))
    rw [sub_self] at ht
    exact ht
  have he : iteratedDeriv k (fun _ : ℂ => (0:Z)) = fun _ => 0 := by
    induction k with
    | zero => rw [iteratedDeriv_zero]
    | succ k ih => rw [iteratedDeriv_succ,ih]; ext; simp
  rw [← he]
  exact holomorphic_jet_limit D.openSet hc
    (fun _ hz => (D.correction_hol h K hz).mono fun _ hy => hy.2) k

end GaugeLimit

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ComplexSemisimple
end
