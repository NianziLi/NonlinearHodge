import ComplexFiberBundle.Geometry.HodgeVariation.HiggsJointDerivative
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsAdjointVelocity

noncomputable section
open Set Filter
open scoped Topology
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

set_option maxHeartbeats 2400000
variable {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}
  {Q : Parameter} {u : Loc Q → G} {z : ℂ} {p : Q.Pts} {γ : ℂ → Q.Pts} {t : ℂ}

def localRatio (H : Charts G Z η) (e i : η) (q : Z × Z) : Z :=
  H.c e ((H.c i).symm q.1 * ((H.c i).symm q.2)⁻¹)

theorem localRatio_diff (hc : ComplexSemisimple H e) (i : η)
    {q : Z × Z} (hx : q.1 ∈ (H.c i).target) (hy : q.2 ∈ (H.c i).target)
    (hm : (H.c i).symm q.1 * ((H.c i).symm q.2)⁻¹ ∈ (H.c e).source) :
    DifferentiableAt ℂ (localRatio H e i) q := by
  obtain ⟨k,hk⟩ := H.cover ((H.c i).symm q.2)⁻¹
  let m := fun y => H.c k ((H.c i).symm y)⁻¹
  have h₁ : DifferentiableAt ℂ m q.2 := hc.inv i k _ hy hk
  have h₂ := hc.mult i k e _ _ hx ((H.c k).map_source hk)
    (by rw [(H.c k).left_inv hk]; exact hm)
  have hd : DifferentiableAt ℂ (fun r : Z × Z => (r.1,m r.2)) q :=
    differentiableAt_fst.prodMk (h₁.comp q differentiableAt_snd)
  have hn : ContinuousAt (fun r : Z × Z => ((H.c i).symm r.2)⁻¹) q :=
    (((H.c i).symm.continuousAt hy).comp continuousAt_snd).inv
  apply (h₂.comp q hd).congr_of_eventuallyEq
  filter_upwards [hn.eventually ((H.c k).open_source.mem_nhds hk)] with r hr
  simp only [localRatio,m,Function.comp_apply,(H.c k).left_inv hr]

theorem localRatio_hol (hc : ComplexSemisimple H e) (i : η)
    {x : Z} (hx : x ∈ (H.c i).target) :
    ∀ᶠ q in 𝓝 (x,x), DifferentiableAt ℂ (localRatio H e i) q := by
  have h₁ : ContinuousAt (fun q : Z × Z => (H.c i).symm q.1) (x,x) :=
    ((H.c i).symm.continuousAt hx).comp continuousAt_fst
  have h₂ : ContinuousAt (fun q : Z × Z => ((H.c i).symm q.2)⁻¹) (x,x) :=
    (((H.c i).symm.continuousAt hx).comp continuousAt_snd).inv
  have hm : (H.c i).symm x * ((H.c i).symm x)⁻¹ ∈ (H.c e).source := by
    rw [mul_inv_cancel]; exact hc.identityChart
  have hxy : (x,x) ∈ (H.c i).target ×ˢ (H.c i).target := ⟨hx,hx⟩
  filter_upwards [((H.c i).open_target.prod (H.c i).open_target).mem_nhds hxy,
      (h₁.mul h₂).eventually ((H.c e).open_source.mem_nhds hm)] with q hq hq'
  exact localRatio_diff hc i hq.1 hq.2 hq'

theorem jointAt_right (hc : ComplexSemisimple H e)
    (hu : jointGroupAt (D := Q) H u (z,p)) :
    jointAt (D := Q) (fun w => H.c e (u w * (u (w.1,p))⁻¹)) (z,p) := by
  obtain ⟨i,hi⟩ := H.cover (u (z,p))
  obtain ⟨g,hg,he⟩ := hu.2 i hi
  let m (w : ℂ × Coord Q.dim) := (w.1,p.val)
  let l (w : ℂ × Coord Q.dim) := (g w,g (m w))
  let c := (z,p.val)
  have md (w : ℂ × Coord Q.dim) : DifferentiableAt ℂ m w :=
    differentiableAt_fst.prodMk (differentiableAt_const _)
  have ld : ∀ᶠ w in 𝓝 c, DifferentiableAt ℂ l w := by
    have h₀ : ∀ᶠ w in 𝓝 (m c), DifferentiableAt ℂ g w := hg
    filter_upwards [hg,(md c).continuousAt.eventually h₀] with w hw hw'
    exact hw.prodMk (hw'.comp w (md w))
  have hr : ∀ᶠ q in 𝓝 (l c), DifferentiableAt ℂ (localRatio H e i) q := by
    have eq : g c = H.c i (u (z,p)) := he.self_of_nhds.symm
    change ∀ᶠ q in 𝓝 (g c,g c), DifferentiableAt ℂ (localRatio H e i) q
    rw [eq]
    exact localRatio_hol hc i ((H.c i).map_source hi)
  refine ⟨localRatio H e i ∘ l,?_,?_⟩
  · filter_upwards [ld,ld.self_of_nhds.continuousAt.eventually hr] with w hw hw'
    exact hw'.comp w hw
  · have hx : ∀ᶠ w in 𝓝 (z,p), (H.c i).symm (g (w.1,w.2.val)) = u w := by
      filter_upwards [he,hu.1.eventually ((H.c i).open_source.mem_nhds hi)] with w hw hw'
      rw [← hw]
      exact (H.c i).left_inv hw'
    have hp : ContinuousAt (fun w : Loc Q => (w.1,p)) (z,p) :=
      continuousAt_fst.prodMk continuousAt_const
    have hh : ∀ᶠ w in 𝓝 ((fun w : Loc Q => (w.1,p)) (z,p)),
        (H.c i).symm (g (w.1,w.2.val)) = u w := hx
    filter_upwards [hx,hp.eventually hh] with w hw hw'
    change H.c e (u w * (u (w.1,p))⁻¹) =
      H.c e ((H.c i).symm (g (w.1,w.2.val)) * ((H.c i).symm (g (w.1,p.val)))⁻¹)
    rw [hw,hw']

theorem group_arc (hc : ComplexSemisimple H e)
    (hu : jointGroupAt (D := Q) H u (z,γ t))
    (hγ : DifferentiableAt ℂ (fun s => (γ s).val) t) :
    RightArc H e (fun s => u (z,γ s)) t := by
  have ha : ContinuousAt γ t :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hγ.continuousAt
  have hp : ContinuousAt (fun s => (z,γ s)) t := continuousAt_const.prodMk ha
  refine ⟨hu.1.tendsto.comp hp.tendsto,?_⟩
  obtain ⟨g,hg,he⟩ := jointAt_right hc hu
  have hd : DifferentiableAt ℂ (fun s => (z,(γ s).val)) t :=
    (differentiableAt_const _).prodMk hγ
  apply (hg.self_of_nhds.comp t hd).congr_of_eventuallyEq
  exact hp.eventually he

variable [FiniteDimensional ℂ Z]

theorem rightSpeed_hol (hc : ComplexSemisimple H e)
    (hu : jointGroupAt (D := Q) H u (z,γ t))
    (hγ : DifferentiableAt ℂ (fun s => (γ s).val) t) :
    DifferentiableAt ℂ (fun y => rightSpeed H e (fun s => u (y,γ s)) t) z :=
  jointAt_deriv_hol (jointAt_right hc hu) hγ

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
