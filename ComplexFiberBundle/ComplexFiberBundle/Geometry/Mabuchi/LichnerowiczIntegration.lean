import ComplexFiberBundle.Geometry.Mabuchi.LichnerowiczDivergence

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {om : Forms n Y}


namespace RealGradient

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] {u v : Y → ℝ}

def pairing (G : RealGradient om u) (H : RealGradient om v) (y : Y) : ℝ :=
  let c := (patch_cover (n := n) y).choose
  let x := (patch_cover (n := n) y).choose_spec.choose
  G.cross H c x

variable (ho : Kahler om) (G : RealGradient om u) (H : RealGradient om v)

theorem pairing_comm : G.pairing H = H.pairing G := by
  funext y
  unfold pairing cross
  exact mixed_trace _ _

include ho in
theorem pairing_divergence :
    ∃ R : Patch n Y → Coord n → Coord n, PoissonFieldLaw R ∧
      (∀ c, ContDiffOn ℝ ∞ (R c) c.dom) ∧
      ∀ c, ∀ x ∈ c.dom, G.pairing H (c.param x) = G.cross H c x ∧
        G.pairing H (c.param x) - v (c.param x) * G.op (c.param x) = wdiv (om c) (R c) x := by
  obtain ⟨R,hl,hp,he⟩ := G.mixed_conservation ho H
  refine ⟨R,hl,hp,?_⟩
  intro c x hx
  let d := (patch_cover (n := n) (c.param x)).choose
  let w := (patch_cover (n := n) (c.param x)).choose_spec.choose
  have hw : w ∈ d.dom ∧ d.param w = c.param x :=
    (patch_cover (n := n) (c.param x)).choose_spec.choose_spec
  let g := changeParam c d
  obtain ⟨hy,hg,heq⟩ := transition_data c d hx ⟨w,hw.1,hw.2⟩
  obtain ⟨r,hr⟩ := d.inverse
  have gw : g x = w :=
    (hr _ hy).1.symm.trans ((congrArg r (heq.self_of_nhds.symm.trans hw.2.symm)).trans
      (hr _ hw.1).1)
  have hv : wdiv (om c) (R c) x = wdiv (om d) (R d) (g x) := by
    refine wdiv_change ho c d x g hx hy hg heq
      ((hp c).contDiffAt (c.openDom.mem_nhds hx))
      ((hp d).contDiffAt (d.openDom.mem_nhds hy)) ?_
    filter_upwards [c.openDom.mem_nhds hx,hg.continuousAt (d.openDom.mem_nhds hy),
      antiTransition_hol c d x g hx hy hg heq,heq.eventually_nhds] with z hz hu hd h
    exact hl c d z g hz hu hd h
  rw [gw,he d w hw.1,hw.2] at hv
  have h : G.pairing H (c.param x) = G.cross H c x :=
    by
      change G.cross H d w = G.cross H c x
      linarith only [hv,he c x hx]
  exact ⟨h,hv.symm⟩

include ho in
theorem pairing_continuous : Continuous (G.pairing H) := by
  obtain ⟨R,_,hp,he⟩ := G.pairing_divergence ho H
  have hq : Continuous (fun y => G.pairing H y - v y * G.op y) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨c,x,hx,rfl⟩ := patch_cover (n := n) y
    have hn := c.openDom.mem_nhds hx
    have hd : ContinuousAt (fun z => G.pairing H (c.param z) - v (c.param z) *
        G.op (c.param z)) x := by
      apply (wdiv_smooth (density_log_smooth ho c hx)
        ((hp c).contDiffAt hn)).continuousAt.congr_of_eventuallyEq
      filter_upwards [hn] with z hz using (he c z hz).2
    intro U hU
    let f := fun y => G.pairing H y - v y * G.op y
    have hp' : c.param ⁻¹' (f ⁻¹' U) ∈ 𝓝 x := hd hU
    change f ⁻¹' U ∈ 𝓝 (c.param x)
    exact mem_of_superset (param_nhds c hx hp') (Set.image_preimage_subset _ _)
  have hc : Continuous (v * G.op) := H.potential.1.mul (G.op_smooth ho).1
  exact (hq.add hc).congr (fun y => sub_add_cancel _ _)

variable [CompactSpace Y] [T2Space Y]

include ho in
theorem pairing_integral :
    (∫ y, v y * G.op y ∂kahlerVolume om) = ∫ y, G.pairing H y ∂kahlerVolume om := by
  obtain ⟨R,hl,hp,he⟩ := G.pairing_divergence ho H
  have hi := integral_wdiv ho hl hp
    (d := fun y => G.pairing H y - v y * G.op y)
    ((G.pairing_continuous ho H).sub (H.potential.1.mul (G.op_smooth ho).1))
    (fun c x hx => (he c x hx).2)
  rw [integral_sub (poissonIntegrable ho (G.pairing_continuous ho H))
    (poissonIntegrable ho (f := fun y => v y * G.op y)
      (H.potential.1.mul (G.op_smooth ho).1))] at hi
  exact (sub_eq_zero.mp hi).symm

include ho in
theorem op_symmetric :
    (∫ y, v y * G.op y ∂kahlerVolume om) = ∫ y, u y * H.op y ∂kahlerVolume om := by
  rw [G.pairing_integral ho H,H.pairing_integral ho G,G.pairing_comm H]

end RealGradient
end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
