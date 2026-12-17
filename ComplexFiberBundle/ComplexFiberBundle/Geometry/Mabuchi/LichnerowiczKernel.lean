import ComplexFiberBundle.Geometry.Mabuchi.LichnerowiczIntegration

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


open private poissonContinuous_zero poissonTransitionComplex from
  ComplexFiberBundle.Geometry.Mabuchi.WeakPoissonForDivergence

namespace RealGradient

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] {u v : Y → ℝ}
  (ho : Kahler om) (G : RealGradient om u) (H : RealGradient om v)

include ho in
theorem square (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) :
    0 ≤ G.pairing G (c.param x) ∧
    (G.pairing G (c.param x) = 0 ↔ antiPart (fderiv ℝ (G.W c) x) = 0) := by
  obtain ⟨R,_,_,he⟩ := G.pairing_divergence ho G
  rw [(he c x hx).1]
  have hn := c.openDom.mem_nhds hx
  apply antiTrace_criterion ho c hx
  apply antiPart_symm_gradient ho c hx (G.W c) (u ∘ c.param)
    ((G.smooth c).contDiffAt hn) ((G.potential.2 c).contDiffAt hn)
  filter_upwards [hn] with z hz using G.grad c z hz

include ho in
theorem pairing_nonnegative (y : Y) : 0 ≤ G.pairing G y := by
  obtain ⟨c,x,hx,rfl⟩ := patch_cover (n := n) y
  exact (G.square ho c x hx).1

variable [CompactSpace Y] [T2Space Y]

include ho in
theorem op_mean_zero : (∫ y, G.op y ∂kahlerVolume om) = 0 := by
  obtain ⟨P,hl,hp,he⟩ := G.op_field ho
  exact integral_wdiv ho hl hp (G.op_smooth ho).1 (fun c x hx => (he c x hx).2.1.symm)

include ho in
theorem nonnegative :
    0 ≤ ∫ y, u y * G.op y ∂kahlerVolume om := by
  rw [G.pairing_integral ho G]
  exact integral_nonneg (G.pairing_nonnegative ho)

include ho in
theorem energy_zero_iff :
    (∫ y, u y * G.op y ∂kahlerVolume om) = 0 ↔ G.op = 0 := by
  refine ⟨fun h => ?_,fun h => by simp [h]⟩
  rw [G.pairing_integral ho G] at h
  have hz := poissonContinuous_zero ho (G.pairing_continuous ho G)
    (G.pairing_nonnegative ho) h
  obtain ⟨H⟩ := exists_grad ho (G.op_smooth ho)
  have hcross : G.pairing H = 0 := by
    obtain ⟨R,_,_,he⟩ := G.pairing_divergence ho H
    funext y
    obtain ⟨c,x,hx,rfl⟩ := patch_cover (n := n) y
    rw [(he c x hx).1,cross,(G.square ho c x hx).2.mp (hz _)]
    simp [rTrace]
  have hs : (∫ y, G.op y * G.op y ∂kahlerVolume om) = 0 := by
    rw [G.pairing_integral ho H,hcross]
    simp
  have hq := (G.op_smooth ho).1
  have he := poissonContinuous_zero ho (f := fun y => G.op y * G.op y)
    (hq.mul hq) (fun _ => mul_self_nonneg _) hs
  exact funext fun y => mul_self_eq_zero.mp (he y)

include ho in
theorem kernel :
    G.op = 0 ↔ ∀ c, ContDiffOn ℂ ∞ (G.W c) c.dom := by
  constructor
  · intro hz
    obtain ⟨P,_,_,he⟩ := G.op_field ho
    apply gradient_holomorphic ho G.law G.smooth G.potential.2 G.grad
    intro c x hx
    filter_upwards [c.openDom.mem_nhds hx] with y hy
    rw [← (he c x hx).2.2,← (he c y hy).2.2,hz]
    rfl
  · intro h
    apply (G.energy_zero_iff ho).mp
    rw [G.pairing_integral ho G]
    have hz : G.pairing G = 0 := by
      funext y
      obtain ⟨c,x,hx,rfl⟩ := patch_cover (n := n) y
      apply (G.square ho c x hx).2.mpr
      have hd := ((h c).contDiffAt (c.openDom.mem_nhds hx)).differentiableAt (by simp)
      apply ContinuousLinearMap.ext
      intro v
      rw [antiPart_apply,J_apply,J_apply,poissonTransitionComplex hd,smul_smul,
        Complex.I_mul_I,neg_one_smul,add_neg_cancel,smul_zero]
      rfl
    simp [hz]

end RealGradient
end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
