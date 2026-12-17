import ComplexFiberBundle.Geometry.Mabuchi.SmoothLichnerowicz
import ComplexFiberBundle.Geometry.Mabuchi.PoissonTestTransport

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

namespace LocalLich

variable {A : Coord n → Bilinear n} {x : Coord n} 

/-- Gradient written so that all coefficients act by smooth linear maps. -/
def grad (A : Coord n → Bilinear n) (f : Coord n → ℝ) (z : Coord n) : Coord n :=
  (A z).inverse ((fderiv ℝ f z).comp (-J n))

def lap (A : Coord n → Bilinear n) (f : Coord n → ℝ) : Coord n → ℝ :=
  wdiv A (grad A f)

def op (A : Coord n → Bilinear n) (f : Coord n → ℝ) : Coord n → ℝ :=
  wdiv A (fun z => (A z).inverse (variationCovector A (grad A f) z))

theorem wdiv_congr {V W : Coord n → Coord n} (h : V =ᶠ[𝓝 x] W) :
    wdiv A V x = wdiv A W x := by
  rw [wdiv,wdiv,h.fderiv_eq,h.eq_of_nhds]

theorem variation_congr {V W : Coord n → Coord n} (h : V =ᶠ[𝓝 x] W) :
    variationCovector A V x = variationCovector A W x := by
  have he : wdiv A V =ᶠ[𝓝 x] wdiv A W := by
    filter_upwards [eventually_eventually_nhds.mpr h] with z hz
    exact wdiv_congr hz
  rw [variationCovector,variationCovector,dc,dc,he.fderiv_eq,h.eq_of_nhds]

theorem op_congr {f g : Coord n → ℝ} (he : f =ᶠ[𝓝 x] g) : op A f x = op A g x := by
  have hw : grad A f =ᶠ[𝓝 x] grad A g := by
    filter_upwards [eventually_eventually_nhds.mpr he] with z hz
    have hh : f =ᶠ[𝓝 z] g := hz
    rw [grad,grad,hh.fderiv_eq]
  apply wdiv_congr
  filter_upwards [eventually_eventually_nhds.mpr hw] with z hz
  rw [variation_congr hz]

theorem op_zero (A : Coord n → Bilinear n) (x : Coord n) : op A 0 x = 0 := by
  have hw : grad A 0 = 0 := by
    ext z
    simp [grad]
  have hd : wdiv A 0 = 0 := by
    ext z
    simp [wdiv,rTrace]
  have hv : variationCovector A (grad A 0) = 0 := by
    ext z v
    simp [hw,variationCovector,hd,dc_apply]
  unfold op
  rw [hv]
  simp only [Pi.zero_apply,map_zero]
  exact congrFun hd x

variable (ho : Kahler om)

include ho in
theorem inverse_apply (c : Patch n Y) (hx : x ∈ c.dom) (v : Coord n) :
    (om c x).inverse (om c x v) = v := by
  generalize h : om c x = L
  have hi := kahler_invertible ho c hx
  rw [h] at hi
  obtain ⟨e,rfl⟩ := hi
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_apply v

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]

omit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y] in
theorem grad_in_chart (u : Scalar n Y) (c : Patch n Y) (hx : x ∈ c.dom) :
    (RealGradient.gradOf ho u).W c x = grad (om c) (u.val ∘ c.param) x := by
  let G := RealGradient.gradOf ho u
  have he : (fderiv ℝ (u.val ∘ c.param) x).comp (-J n) = om c x (G.W c x) := by
    ext v
    have h := G.grad c x hx (Complex.I • v)
    rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg] at h
    rw [ContinuousLinearMap.comp_apply,neg_apply,J_apply,map_neg,← h,neg_neg]
  rw [grad,he,inverse_apply ho c hx]

theorem op_in_chart (u : Scalar n Y) (c : Patch n Y) (hx : x ∈ c.dom)
    {f : Coord n → ℝ} (he : u.val ∘ c.param =ᶠ[𝓝 x] f) :
    (RealGradient.lich ho u).val (c.param x) = op (om c) f x := by
  let G := RealGradient.gradOf ho u
  obtain ⟨P,_,_,hp⟩ := G.op_field ho
  change G.op (c.param x) = _
  rw [← (hp c x hx).2.1,← op_congr he]
  apply wdiv_congr
  filter_upwards [c.openDom.mem_nhds hx] with z hz
  have hw : G.W c =ᶠ[𝓝 z] grad (om c) (u.val ∘ c.param) := by
    filter_upwards [c.openDom.mem_nhds hz] with t ht using grad_in_chart ho u c ht
  rw [← variation_congr hw,← (hp c z hz).1,inverse_apply ho c hz]

theorem vanish_outside (u : Scalar n Y) {y : Y} (hy : u.val =ᶠ[𝓝 y] 0) :
    (RealGradient.lich ho u).val y = 0 := by
  obtain ⟨c,z,hz,rfl⟩ := patch_cover (n := n) y
  have he : u.val ∘ c.param =ᶠ[𝓝 z] 0 := hy.comp_tendsto (c.hol z hz).continuousAt.tendsto
  rw [op_in_chart ho u c hz he,op_zero]

end LocalLich
end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
