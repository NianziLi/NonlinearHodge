import ComplexFiberBundle.Geometry.Mabuchi.StripOverlap
import ComplexFiberBundle.Geometry.Mabuchi.StripConvex

noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {u : Y → ℝ}

open Metric
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative

variable {a : ℝ → Y → ℝ}

private theorem strip_transfer (hΩ : Kahler Ω) (c d : Patch n Y) (t : ℝ)
    {z w : Coord n} (hz : z ∈ c.dom) (hw : w ∈ d.dom) (he : c.param z = d.param w)
    (hs : ContDiffAt ℝ ∞ (localPath d a) (t,w)) (hm : Mixed Ω d (localPath d a) (t,w)) :
    ContDiffAt ℝ ∞ (localPath c a) (t,z) ∧ Mixed Ω c (localPath c a) (t,z) := by
  obtain ⟨r,hr,hr'⟩ := patchInverse d
  let g := r ∘ c.param
  have he' : g z = w := by rw [show g z = r (c.param z) from rfl, he, hr w hw]
  have hy : c.param z ∈ d.param '' d.dom := ⟨w,hw,he.symm⟩
  have hg : DifferentiableAt ℂ g z := mdifferentiableAt_iff_differentiableAt.mp
    ((hr' _ hy).2.2.comp z (c.hol z hz))
  have hg' : ∀ᶠ x in 𝓝 z, c.param x = d.param (g x) := by
    filter_upwards [(c.hol z hz).continuousAt.tendsto (d.openImage.mem_nhds hy)] with x hx
    exact (hr' _ hx).2.1.symm
  subst w
  have eg : localPath c a =ᶠ[𝓝 (t,z)] fun q => localPath d a (q.1,g q.2) := by
    filter_upwards [(continuousAt_snd (p := (t,z))).tendsto.eventually hg'] with q hq
    exact congrArg (a q.1) hq
  obtain ⟨ha,hb⟩ := mixed_change (p := (t,z)) hΩ hz hw hg hg' hs hm
  exact ⟨ha.congr_of_eventuallyEq eg,hb.congr eg⟩

private def stripMap (c : Patch n Y) (p : ℝ × Coord n) := (p.1,c.param p.2)

private theorem stripMap_cont (c : Patch n Y) {p : ℝ × Coord n} (h : p.2 ∈ c.dom) :
    ContinuousAt (stripMap c) p :=
  continuousAt_fst.prodMk_nhds ((c.hol p.2 h).continuousAt.comp continuousAt_snd)

/-- A compactly supported modification in one patch is globally admissible
if it is smooth and has nonnegative mixed form in that patch. -/
theorem subgeodesic_local_modification [BorelSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
    (hΩ : Kahler Ω) (ha : Subgeodesic Ω u v a) (c : Patch n Y)
    {K : Set (ℝ × Coord n)} (hK : IsCompact K) (hd : K ⊆ Ioo (0:ℝ) 1 ×ˢ c.dom)
    (b : ℝ → Y → ℝ) (hout : ∀ t y, (t,y) ∉ stripMap c '' K → b t y = a t y)
    (hin : ∀ p ∈ K, ContDiffAt ℝ ∞ (localPath c b) p ∧ Mixed Ω c (localPath c b) p) :
    Subgeodesic Ω u v b := by
  have hc : IsClosed (stripMap c '' K) := (hK.image_of_continuousOn
    (fun _ hz => (stripMap_cont c (hd hz).2).continuousWithinAt)).isClosed
  have hs (d : Patch n Y) (p : ℝ × Coord n) (hp : p ∈ Ioo (0:ℝ) 1 ×ˢ d.dom) :
      ContDiffAt ℝ ∞ (localPath d b) p ∧ Mixed Ω d (localPath d b) p := by
    by_cases hi : stripMap d p ∈ stripMap c '' K
    · obtain ⟨q,hq,hq'⟩ := hi
      have he : p.1 = q.1 := congrArg (Prod.fst : ℝ × Y → ℝ) hq'.symm
      have hsp : d.param p.2 = c.param q.2 := congrArg Prod.snd hq'.symm
      have eq : (p.1,q.2) = q := by rw [he]
      refine strip_transfer (a := b) hΩ d c p.1 hp.2 (hd hq).2 hsp ?_ ?_
      · rw [eq]
        exact (hin q hq).1
      · rw [eq]
        exact (hin q hq).2
    have eg : localPath d b =ᶠ[𝓝 p] localPath d a := by
      filter_upwards [(stripMap_cont d hp.2).tendsto (hc.isOpen_compl.mem_nhds hi)] with q hq
      exact hout _ _ hq
    exact ⟨((ha.smooth d).contDiffAt ((isOpen_Ioo.prod d.openDom).mem_nhds hp)).congr_of_eventuallyEq eg,
      (ha.mixed d p hp).congr eg⟩
  have hend (t : ℝ) (ht : t ∉ Ioo (0:ℝ) 1) : ∀ᶠ s in 𝓝 t, b s = a s := by
    have ht' : t ∉ Prod.fst '' K := by
      rintro ⟨p,hp,rfl⟩
      exact ht (hd hp).1
    filter_upwards [(hK.image continuous_fst).isClosed.isOpen_compl.mem_nhds ht'] with s hs
    funext y
    apply hout
    rintro ⟨p,hp,hp'⟩
    exact hs ⟨p,hp,congrArg (Prod.fst : ℝ × Y → ℝ) hp'⟩
  exact subgeodesic_of_local ha b (fun d p hp => (hs d p hp).1.contDiffWithinAt)
    (fun d p hp => (hs d p hp).2) (hend 0 (by simp)) (hend 1 (by simp))

/-- Insert the maximum inside a space-time ball. Along its sphere the
regularized maximum has the germ of the original path. -/
theorem paste_strip_test [BorelSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
    (hΩ : Kahler Ω) (ha : Subgeodesic Ω u v a) (c : Patch n Y)
    {p : ℝ × Coord n} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hd : closedBall p r ⊆ Ioo (0:ℝ) 1 ×ˢ c.dom)
    {Q : ℝ × Coord n → ℝ} (hQ : ContDiff ℝ ∞ Q)
    (hm : ∀ q ∈ closedBall p r, Mixed Ω c Q q)
    (hbd : ∀ q ∈ sphere p r, Q q + δ + δ < localPath c a q) :
    ∃ b, Subgeodesic Ω u v b ∧ Q p + δ ≤ localPath c b p := by
  classical
  obtain ⟨ρ,hρ⟩ := c.inverse
  let F := fun q => Q q + δ
  let M := fun q => smoothMax δ (localPath c a q) (F q)
  let b := fun t y => if (t,y) ∈ stripMap c '' ball p r then M (t,ρ y) else a t y
  have he (q : ℝ × Coord n) (hq : q.2 ∈ c.dom) :
      localPath c b q = if q ∈ ball p r then M q else localPath c a q := by
    change (if stripMap c q ∈ stripMap c '' ball p r then M (q.1,ρ (c.param q.2))
      else localPath c a q) = _
    rw [(hρ _ hq).1]
    by_cases hi : q ∈ ball p r
    · rw [ite_eq_left hi,ite_eq_left (mem_image_of_mem _ hi)]
    have ho : stripMap c q ∉ stripMap c '' ball p r := by
      rintro ⟨x,hx,hx'⟩
      have h₁ : x.1 = q.1 := congrArg (Prod.fst : ℝ × Y → ℝ) hx'
      have h₂ : c.param x.2 = c.param q.2 := congrArg Prod.snd hx'
      have e : x = q := Prod.ext h₁ (((hρ _ (hd (ball_subset_closedBall hx)).2).1).symm.trans
        ((congrArg ρ h₂).trans (hρ _ hq).1))
      exact hi (e ▸ hx)
    rw [ite_eq_right hi,ite_eq_right ho]
  refine ⟨b,subgeodesic_local_modification hΩ ha c (isCompact_closedBall p r) hd b ?_ ?_,?_⟩
  · intro t y h
    exact ite_eq_right (fun hi => h (image_mono ball_subset_closedBall hi))
  · intro q hq
    have hs := ((ha.smooth c).contDiffAt ((isOpen_Ioo.prod c.openDom).mem_nhds (hd hq)))
    have hsF : ContDiffAt ℝ ∞ F q := hQ.contDiffAt.add contDiffAt_const
    have hopen : ∀ᶠ x in 𝓝 q, x.2 ∈ c.dom :=
      continuousAt_snd.tendsto (c.openDom.mem_nhds (hd hq).2)
    by_cases hi : q ∈ ball p r
    · have eg : localPath c b =ᶠ[𝓝 q] M := by
        filter_upwards [isOpen_ball.mem_nhds hi,hopen] with x hx hx'
        exact (he x hx').trans (ite_eq_left hx)
      have hf : Mixed Ω c F q := by
        simpa only [F,sub_neg_eq_add] using (hm q hq).sub_const hQ.contDiffAt (-δ)
      exact ⟨(smoothMax_contDiffAt δ hs hsF).congr_of_eventuallyEq eg,
        ((ha.mixed c q (hd hq)).smoothMax hf hs hsF hδ).congr eg⟩
    have hsp : q ∈ sphere p r := mem_sphere.mpr
      ((mem_closedBall.mp hq).antisymm (not_lt.mp (mt mem_ball.mpr hi)))
    have hg : M =ᶠ[𝓝 q] localPath c a :=
      smoothMax_germ hδ hs.continuousAt hsF.continuousAt (hbd q hsp)
    have eg : localPath c b =ᶠ[𝓝 q] localPath c a := by
      filter_upwards [hg,hopen] with x hx hx'
      rw [he x hx',hx,ite_self]
    exact ⟨hs.congr_of_eventuallyEq eg,(ha.mixed c q (hd hq)).congr eg⟩
  · rw [he p (hd (mem_closedBall_self hr.le)).2,ite_eq_left (mem_ball_self hr)]
    exact (le_max_right _ _).trans (smoothMax_bound hδ _ _).1

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
