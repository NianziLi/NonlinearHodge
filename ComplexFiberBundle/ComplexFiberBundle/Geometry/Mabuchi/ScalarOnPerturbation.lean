import ComplexFiberBundle.Geometry.Mabuchi.PolarizedPotentialClass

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

open ChernCircle InducedOrbit

/-- Vary the potential by a real multiple of a prescribed smooth scalar. -/
def perturbForm (om : Forms n Y) (u : Scalar n Y) (s : ℝ) : Forms n Y :=
  reconstructed om (s • u.val)

theorem perturbForm_apply (u : Scalar n Y) (s : ℝ)
    (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) (v w : Coord n) :
    perturbForm om u s c x v w = om c x v w + s * (2 * ddc u.val c x v w) := by
  rw [perturbForm,reconstructed_apply _ _ _ hx,
    ddc_smul_real (RealGradient.potential_of_scalar u) s c x hx]
  ring

theorem perturbForm_zero (ho : Kahler om) (u : Scalar n Y) :
    perturbForm om u 0 = om := by
  funext c x
  by_cases hx : x ∈ c.dom
  · apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    rw [perturbForm_apply u 0 c x hx,zero_mul,add_zero]
  · simp [perturbForm,reconstructed,hx,(ho.1 c).2.1 _ hx]

theorem perturbForm_smooth (ho : Kahler om) (u : Scalar n Y)
    (c : Patch n Y) (s : ℝ) (x : Coord n) (hx : x ∈ c.dom) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Coord n => perturbForm om u q.1 c q.2) (s,x) := by
  have hp := RealGradient.potential_of_scalar u
  have h := reconstructed_smooth (D := (univ : Set ℝ)) (p := fun s => s • u.val)
    isOpen_univ ho (fun d =>
      contDiffOn_fst.smul ((hp.2 d).comp contDiffOn_snd fun _ h => h.2)) c
  exact h.contDiffAt ((isOpen_univ.prod c.openDom).mem_nhds ⟨mem_univ _,hx⟩)

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]

omit [T2Space Y] in
theorem perturbForm_regular (ho : Kahler om) (u : Scalar n Y) :
    ∀ᶠ s in 𝓝 (0:ℝ), PotentialClass om (perturbForm om u s) := by
  let ρ := fun (_ : ℝ) (s : ℝ) => perturbForm om u s
  have hs (c : Patch n Y) : ContDiffOn ℝ ∞
      (fun q : (ℝ × ℝ) × Coord n => ρ q.1.1 q.1.2 c q.2) (univ ×ˢ c.dom) := by
    intro q hq
    have hd : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × Coord n => (q.1.2,q.2)) q :=
      (contDiffAt_snd.comp q contDiffAt_fst).prodMk contDiffAt_snd
    exact ((perturbForm_smooth ho u c q.1.2 q.2 hq.2).comp q hd).contDiffWithinAt
  have hu := RealGradient.potential_of_scalar u
  have hp (s : ℝ) : SmoothPotential (n := n) (s • u.val) :=
    ⟨hu.1.const_smul s,fun c => (hu.2 c).const_smul s⟩
  obtain ⟨V,hV,h₀,_,hpos⟩ := shrink_positive (D := univ) (S := {((0:ℝ),(0:ℝ))})
    (ρ := ρ) isOpen_univ (subset_univ _) hs
    (fun _ s _ => reconstructed_change ho (hp s)) (by
      intro b s hs
      have he : s = 0 := congrArg Prod.snd (show (b,s) = ((0:ℝ),0) from hs)
      subst s
      change Kahler (perturbForm om u 0)
      rwa [perturbForm_zero ho u])
  have ht : ContinuousAt (fun s : ℝ => ((0:ℝ),s)) 0 := continuousAt_const.prodMk continuousAt_id
  filter_upwards [ht.eventually (hV.eventually_mem (h₀ (mem_singleton _)))] with s h
  have hk := reconstructed_kahler ho (hp s) (hpos 0 s h)
  refine ⟨ho,hk,_,potential_double (hp s),?_⟩
  intro c x hx v w
  exact (reconstructed_apply om _ c hx v w).trans (congrArg (om c x v w + ·)
    (ddc_smul_real (hp s) 2 c x hx v w).symm)

/-- Every smooth potential supplies an actual variation through Kähler forms
in the same potential class, and at a cscK metric its scalar curvature
has the indicated first derivative. -/
theorem scalar_on_perturbation (ho : Kahler om)
    (hc : ∃ a : ℝ, ∀ c, ∀ x ∈ c.dom, scalar (om c) x = a) (u : Scalar n Y) :
    perturbForm om u 0 = om ∧
    (∀ᶠ s in 𝓝 (0:ℝ), PotentialClass om (perturbForm om u s)) ∧
    ∀ c, ∀ x ∈ c.dom,
      HasDerivAt (fun s => scalar (perturbForm om u s c) x)
        (-(RealGradient.lich ho u).val (c.param x)) (0:ℝ) := by
  obtain ⟨a,ha⟩ := hc
  refine ⟨perturbForm_zero ho u,perturbForm_regular ho u,?_⟩
  apply RealGradient.scalar_linearization ho
    (fun c x hx y hy => (ha c x hx).trans (ha c y hy).symm) u (perturbForm_zero ho u)
    (fun c x hx => perturbForm_smooth ho u c 0 x hx)
  intro c x hx v w
  simp_rw [perturbForm_apply u _ c x hx]
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (2 * ddc u.val c x v w)).const_add (om c x v w))

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
