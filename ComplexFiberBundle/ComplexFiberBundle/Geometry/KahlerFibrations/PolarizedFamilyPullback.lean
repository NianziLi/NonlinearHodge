import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedLieTransitions
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedIdentityRealForm
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedChernPullback

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
  {ι : Type*} {L : LineAtlas n Y ι}
  {S G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]

local notation "Z" => Coord n

/-- Vary the action and the Kähler tensor simultaneously. The vertical
Jacobian is the partial derivative in the second argument of the action. -/
private theorem pull_varying {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (A : PolarizedAction L (complexFrame G)) (a : B → G.model)
    (u : B → Forms n Y) (t : B) (c : Patch n Y) (z : Z) (hz : z ∈ c.dom)
    (ha : a t = 0) (da : ContDiffAt ℝ ∞ a t) (ho : ∀ᶠ x in 𝓝 t, Kahler (u x))
    (du : ContDiffAt ℝ ∞ (fun p : B × Z => u p.1 c p.2) (t,z)) :
    ContDiffAt ℝ ∞ (fun p : B × Z =>
      pull (A.act ((complexFrame G).pt (a p.1))) (u p.1) c p.2) (t,z) := by
  let C := complexFrame G
  let F := A.eval c
  let R := fun p => (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ G.model Z)
  let q := fun p : B × Z => (a p.1,p.2)
  have dq : ContDiffAt ℝ ∞ q (t,z) := (da.comp (t,z) contDiffAt_fst).prodMk contDiffAt_snd
  have hq : q (t,z) = (0,z) := by simp [q,ha]
  have hf : ContDiffAt ℝ ∞ F (q (t,z)) := by
    rw [hq]
    exact (A.eval_reg c z hz).restrict_scalars ℝ
  have hr : ContDiffAt ℝ ∞ (R ∘ q) (t,z) :=
    ((hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const).comp (t,z) dq
  have hω : ContDiffAt ℝ ∞ (fun p : B × Z => u p.1 c (F (q p))) (t,z) := by
    have he : ((t,z).1,F (q (t,z))) = (t,z) := by
      rw [hq,show F (0,z) = z from A.eval_zero c z hz]
    have h : ContDiffAt ℝ ∞ (fun p : B × Z => u p.1 c p.2) ((t,z).1,F (q (t,z))) :=
      by rw [he]; exact du
    exact h.comp (t,z) (contDiffAt_fst.prodMk (hf.comp (t,z) dq))
  have hb : ContDiffAt ℝ ∞
      (fun p => (ContinuousLinearMap.compL ℝ Z Z ℝ).flip ((R ∘ q) p)) (t,z) :=
    (ContinuousLinearMap.compL ℝ Z Z ℝ).flip.contDiff.contDiffAt.comp (t,z) hr
  have ht := hb.clm_comp (hω.clm_comp hr)
  have hd : ∀ᶠ p in 𝓝 (q (t,z)), DifferentiableAt ℝ F p :=
    ((hf.of_le (m := 1) (by simp)).eventually (by simp)).mono
      (fun _ h => h.differentiableAt_one)
  have hs : Tendsto Prod.snd (𝓝 (t,z)) (𝓝 z) := continuousAt_snd
  have hg : Tendsto (fun p : B × Z => C.pt (a p.1)) (𝓝 (t,z)) (𝓝 1) := by
    have h := da.continuousAt.tendsto
    rw [ha] at h
    exact C.pt_lim.comp (h.comp continuousAt_fst)
  have hp : Tendsto (fun p : B × Z => c.param p.2) (𝓝 (t,z)) (𝓝 (c.param z)) :=
    (c.hol z hz).continuousAt.tendsto.comp hs
  have hu : Tendsto (fun p : B × Z => (A.act (C.pt (a p.1))).e (c.param p.2))
      (𝓝 (t,z)) (𝓝 (c.param z)) := by
    have h := (A.cont.tendsto (1,c.param z)).comp (hg.prodMk_nhds hp)
    rw [A.one] at h
    exact h
  apply ht.congr_of_eventuallyEq
  filter_upwards [dq.continuousAt.tendsto.eventually hd,hs.eventually (c.openDom.eventually_mem hz),
    hu.eventually (c.openImage.eventually_mem ⟨z,hz,rfl⟩),
    (continuous_fst.tendsto (t,z)).eventually ho] with p h hdom him hk
  let d := move (A.act (C.pt (a p.1))) c
  have he := transition_data d c (z := p.2) hdom him
  have hj : HasFDerivAt (fun y : Z => (a p.1,y))
      (ContinuousLinearMap.inr ℝ G.model Z) p.2 :=
    (hasFDerivAt_const _ p.2).prodMk (hasFDerivAt_id p.2)
  have eq : fderiv ℝ (changeParam d c) p.2 = R (q p) :=
    (h.hasFDerivAt.comp (f := fun y => (a p.1,y)) p.2 hj).fderiv
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have hv := hk.2 d c p.2 (changeParam d c) hdom he.1 he.2.1 he.2.2 v w
  rw [eq] at hv
  exact hv

/-- A smooth base-dependent change of polarized frame preserves the
smooth cscK-family condition on the same open set. -/
theorem CscKFamily.polarizedPull {U : Set S.carrier} {η : S.carrier → Forms n Y}
    (A : PolarizedAction L (complexFrame G)) (h : CscKFamily S.model L U η)
    (o : IsOpen U) (g : S.carrier → G.carrier)
    (dg : ∀ s ∈ U, ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞ g s) :
    CscKFamily S.model L U (fun s => pull (A.act (g s)) (η s)) := by
  refine ⟨?_,fun s hs => inChernClass_pull (h.polarized s hs) (A.lift _),?_,?_⟩
  · intro s hs
    have ho := h.kahler s hs
    refine ⟨fun c => ho.1 (move (A.act (g s)) c),?_⟩
    intro c d z f hz hf hd he a b
    exact ho.2 (move (A.act (g s)) c) (move (A.act (g s)) d) z f hz hf hd
      (he.mono fun _ p => congrArg (fun y => (A.act (g s)).e y) p) a b
  · intro s hs
    obtain ⟨r,hr⟩ := h.scalar_eq s hs
    exact ⟨r,fun c z hz => hr (move (A.act (g s)) c) z hz⟩
  intro s hs c p hp
  let u := chartAt S.model s
  let b := g (u.symm p.1)
  let v := fun t => g (u.symm t) * b⁻¹
  let C := complexFrame G
  let d := move (A.act b) c
  have hv : v p.1 = 1 := mul_inv_cancel _
  have du : ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,S.model) ∞ u.symm p.1 :=
    by
      have he : ContMDiffAt 𝓘(ℂ,S.model) 𝓘(ℂ,S.model) ∞ u.symm p.1 :=
        (contMDiffOn_chart_symm (I := 𝓘(ℂ,S.model))).contMDiffAt (u.open_target.mem_nhds hp.1.1)
      rw [contMDiffAt_iff] at he ⊢
      exact ⟨he.1,he.2.restrict_scalars ℝ⟩
  have db : ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞
      (fun k : G.carrier => k * b⁻¹) b := contMDiffAt_id.mul contMDiffAt_const
  have db' : ContMDiffAt 𝓘(ℝ,G.model) 𝓘(ℝ,G.model) ∞
      (fun k : G.carrier => k * b⁻¹) b := by
    rw [contMDiffAt_iff] at db ⊢
    exact ⟨db.1,db.2.restrict_scalars ℝ⟩
  have dv : ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞ v p.1 :=
    db'.comp p.1 ((dg _ hp.1.2).comp p.1 du)
  have dc : ContMDiffAt 𝓘(ℝ,G.model) 𝓘(ℝ,G.model) ∞ C.read (v p.1) := by
    rw [hv]
    let e := chartAt G.model (1 : G.carrier)
    have dh : ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ e 1 :=
      (contMDiffOn_chart (I := 𝓘(ℂ,G.model))).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source _ _))
    have he : ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ C.read 1 := dh.sub contMDiffAt_const
    rw [contMDiffAt_iff] at he ⊢
    exact ⟨he.1,he.2.restrict_scalars ℝ⟩
  have da := contMDiffAt_iff_contDiffAt.mp (dc.comp p.1 dv)
  have ha : (C.read ∘ v) p.1 = 0 := by rw [Function.comp_apply,hv,C.read_one]
  have hU : IsOpen (u.target ∩ u.symm ⁻¹' U) := u.symm.isOpen_inter_preimage o
  have hη : ∀ᶠ x in 𝓝 p.1, Kahler (η (u.symm x)) :=
    (hU.eventually_mem hp.1).mono (fun _ hx => h.kahler _ hx.2)
  have ht : Tendsto (fun x : S.model × Z => v x.1) (𝓝 p) (𝓝 1) := by
    rw [← hv]
    exact dv.continuousAt.tendsto.comp continuousAt_fst
  have dq := pull_varying A (C.read ∘ v) (η ∘ u.symm) p.1 d p.2 hp.2 ha da hη
    ((h.smooth s hs d).contDiffAt ((hU.prod d.openDom).mem_nhds hp))
  apply ContDiffAt.contDiffWithinAt
  apply dq.congr_of_eventuallyEq
  filter_upwards [ht.eventually C.pt_read] with x hx
  change pull (A.act (g (u.symm x.1))) (η (u.symm x.1)) c x.2 =
    pull (A.act (C.pt (C.read (v x.1)))) (η (u.symm x.1)) d x.2
  rw [show C.pt (C.read (v x.1)) = v x.1 from hx]
  have he : move (A.act (g (u.symm x.1))) c = move (A.act (v x.1)) d := by
    refine Patch.ext rfl ?_
    funext y
    exact (congrArg (fun k => (A.act k).e (c.param y))
      (inv_mul_cancel_right (g (u.symm x.1)) b).symm).trans (A.mul (v x.1) b _)
  exact congrArg (fun e => η (u.symm x.1) e x.2) he

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
