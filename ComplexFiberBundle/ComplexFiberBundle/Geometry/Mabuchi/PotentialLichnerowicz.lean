import ComplexFiberBundle.Geometry.Mabuchi.IntegratedDivergence
import ComplexFiberBundle.Geometry.KahlerFibrations.CscKGradientVariation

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

open private contraction_ddc from ComplexFiberBundle.Geometry.KahlerFibrations.CscKGradientVariation

/-- A global smooth real gradient in every holomorphic parametrization. -/
structure RealGradient (om : Forms n Y) (u : Y → ℝ) where
  W : Patch n Y → Coord n → Coord n
  law : PoissonFieldLaw W
  smooth : ∀ c, ContDiffOn ℝ ∞ (W c) c.dom
  potential : SmoothPotential (n := n) u
  grad : ∀ c, ∀ z ∈ c.dom, ∀ v,
    om c z (W c z) (Complex.I • v) = fderiv ℝ (u ∘ c.param) z v

namespace RealGradient

variable {u v : Y → ℝ}

theorem exists_grad (ho : Kahler om) (hu : SmoothPotential (n := n) u) :
    Nonempty (RealGradient om u) := by
  obtain ⟨W,hl,hw,hg⟩ := smoothRealGradient (E := ℝ) (D := univ) isOpen_univ
    (η := fun _ _ => om) (fun _ _ _ => ho)
    (fun c => (ho.1 c).1.comp contDiffOn_snd fun _ h => h.2)
    (u := fun _ _ => u) (fun c => (hu.2 c).comp contDiffOn_snd fun _ h => h.2)
  refine ⟨W 0 0,hl 0 0 trivial,?_,hu,hg 0 0 trivial⟩
  intro c
  exact (hw c).comp (f := fun z => (((0:ℝ),(0:ℝ)),z))
    (contDiffOn_const.prodMk contDiffOn_id) (fun _ h => ⟨trivial,h⟩)

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

/-- Twice the usual positive Lichnerowicz operator, corresponding to a
variation of the Kähler form by twice the complex Hessian. -/
def op (G : RealGradient om u) (y : Y) : ℝ :=
  let c := (patch_cover (n := n) y).choose
  let x := (patch_cover (n := n) y).choose_spec.choose
  traceA (om c x) (localExterior (variationCovector (om c) (G.W c)) x)

variable (ho : Kahler om) (G : RealGradient om u)

include ho in
theorem op_field :
    ∃ P : Patch n Y → Coord n → Coord n, PoissonFieldLaw P ∧
      (∀ c, ContDiffOn ℝ ∞ (P c) c.dom) ∧
      ∀ c, ∀ x ∈ c.dom, om c x (P c x) = variationCovector (om c) (G.W c) x ∧
        wdiv (om c) (P c) x = G.op (c.param x) ∧
        G.op (c.param x) =
          traceA (om c x) (localExterior (variationCovector (om c) (G.W c)) x) := by
  obtain ⟨P,hl,hp,he⟩ := variation_dual ho G.law G.smooth G.potential.2 G.grad
  refine ⟨P,hl,hp,?_⟩
  intro c x hx
  suffices h : wdiv (om c) (P c) x = G.op (c.param x) from
    ⟨(he c x hx).1,h,h.symm.trans (he c x hx).2⟩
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
  change wdiv (om c) (P c) x =
    traceA (om d w) (localExterior (variationCovector (om d) (G.W d)) w)
  rw [← (he d w hw.1).2,← gw]
  refine wdiv_change ho c d x g hx hy hg heq
    ((hp c).contDiffAt (c.openDom.mem_nhds hx))
    ((hp d).contDiffAt (d.openDom.mem_nhds hy)) ?_
  filter_upwards [c.openDom.mem_nhds hx,hg.continuousAt (d.openDom.mem_nhds hy),
    antiTransition_hol c d x g hx hy hg heq,heq.eventually_nhds] with z hz hu hd h
  exact hl c d z g hz hu hd h

include ho in
theorem op_smooth : SmoothPotential (n := n) G.op := by
  obtain ⟨P,_,hp,he⟩ := G.op_field ho
  have hs (c : Patch n Y) : ContDiffOn ℝ ∞ (G.op ∘ c.param) c.dom := by
    intro z hz
    have hn := c.openDom.mem_nhds hz
    apply ContDiffAt.contDiffWithinAt
    apply (wdiv_smooth (density_log_smooth ho c hz)
      ((hp c).contDiffAt hn)).congr_of_eventuallyEq
    filter_upwards [hn] with w hw using (he c w hw).2.1.symm
  refine ⟨continuous_iff_continuousAt.mpr ?_,hs⟩
  intro y
  obtain ⟨c,x,hx,rfl⟩ := patch_cover (n := n) y
  intro U hU
  have hp' : c.param ⁻¹' (G.op ⁻¹' U) ∈ 𝓝 x :=
    (hs c).continuousOn.continuousAt (c.openDom.mem_nhds hx) hU
  change G.op ⁻¹' U ∈ 𝓝 (c.param x)
  exact mem_of_superset (param_nhds c hx hp') (Set.image_preimage_subset _ _)

include ho in
theorem scalar_deriv
    (hc : ∀ c, ∀ x ∈ c.dom, ∀ y ∈ c.dom, scalar (om c) x = scalar (om c) y)
    {η : ℝ → Forms n Y} {t : ℝ} (ht : η t = om)
    (hs : ∀ c, ∀ x ∈ c.dom, ContDiffAt ℝ ∞ (fun q : ℝ × Coord n => η q.1 c q.2) (t,x))
    (hd : ∀ c, ∀ x ∈ c.dom, ∀ v w,
      HasDerivAt (fun s => η s c x v w) (2 * ddc u c x v w) t)
    (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) :
    HasDerivAt (fun s => scalar (η s c) x) (-G.op (c.param x)) t := by
  obtain ⟨P,_,_,he⟩ := G.op_field ho
  subst om
  rw [(he c x hx).2.2]
  apply scalar_variation (η := fun s => η s c) c.openDom (ho.1 c)
    (G.smooth c) _ (hc c) hx (hs c x hx)
  intro z hz v w
  have hn := c.openDom.mem_nhds hz
  have hgrad : ∀ᶠ y in 𝓝 z, ∀ a,
      η t c y (G.W c y) (Complex.I • a) = fderiv ℝ (u ∘ c.param) y a :=
    Filter.eventually_of_mem hn (G.grad c)
  rw [(contraction_ddc ((G.potential.2 c).contDiffAt hn) hgrad v w).1]
  exact hd c z hz v w

end RealGradient
end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
