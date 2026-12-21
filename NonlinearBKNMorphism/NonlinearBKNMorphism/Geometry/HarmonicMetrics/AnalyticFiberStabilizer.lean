import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AnalyticFiberAction
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HermitianRealForm

noncomputable section
open Set Filter NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open scoped Topology ContDiff Manifold
namespace NonlinearHodge.PaperGeometry.SuspendedMetric
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
universe u
variable {M : ComplexManifold.{u}} {ωM : Tensor M} (h : Kahler M ωM)

theorem mappedVector_jac (f : M.carrier → M.carrier)
    (hf : MDifferentiable 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) f)
    (x : M.carrier) (v : M.model) : Definition515.mappedVector f x v = jac M f x v := by
  have hd := (hf x).hasMFDerivAt.2
  change HasFDerivWithinAt (fun z => chartAt M.model (f x) (f ((chartAt M.model x).symm z)))
    (jac M f x) (range (id : M.model → M.model)) (chartAt M.model x x) at hd
  rw [Set.range_id] at hd
  unfold Definition515.mappedVector
  rw [((hd.hasFDerivAt univ_mem).restrictScalars ℝ).fderiv]
  rfl

theorem Kahler.pull_realForm_iff (f : M.carrier → M.carrier)
    (hf : MDifferentiable 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) f) :
    pullTwo h.realForm f = h.realForm ↔
    ∀ (x : M.carrier) (v w : M.model),
      ωM.eval (f x,jac M f x v,jac M f x w) = ωM.eval (x,v,w) := by
  constructor
  · intro he x v w
    have hp (u : M.model) :
        h.realForm (f x) (jac M f x v) (jac M f x u) = h.realForm x v u := by
      rw [← mappedVector_jac f hf,← mappedVector_jac f hf,← Definition515.pullTwo_eval,he]
    apply Complex.ext
    · have hc := hp (Complex.I • w)
      rw [map_smul, h.realForm_I, h.realForm_I] at hc
      exact hc
    · exact hp w
  · intro he
    funext x
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    rw [Definition515.pullTwo_eval, mappedVector_jac f hf, mappedVector_jac f hf,
      h.realForm_eval,h.realForm_eval,he]

end NonlinearHodge.PaperGeometry.SuspendedMetric

namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveOfKahlerType
variable {B : KahlerBase.{0}} (X : ReductiveOfKahlerType B) (p : X.G.AnalyticPresentation)

theorem analyticStabilizer {ωY : SuspendedMetric.Tensor X.Y} (h : SuspendedMetric.Kahler X.Y ωY)
    (g : p.G.carrier) :
    let _ := X.analyticAction p
    g ∈ Corollary513.metricStabilizer (X.analyticHolomorphic p) h.realForm ↔
      p.e.symm g ∈ Definition520.metricStabilizer X.G X.Y X.action ωY := by
  let _ := X.analyticAction p
  let K := Corollary513.metricStabilizer (X.analyticHolomorphic p) h.realForm
  change g ∈ K ↔ _
  rw [← K.inv_mem_iff]
  change pullTwo h.realForm (fun y : X.Y.carrier => (g⁻¹)⁻¹ • y) = h.realForm ↔ _
  rw [inv_inv]
  have hd : MDifferentiable 𝓘(ℂ,X.Y.model) 𝓘(ℂ,X.Y.model) (fun y : X.Y.carrier => g • y) := by
    change MDifferentiable _ _ (evalAut X.Y (X.action (p.e.symm g)))
    generalize X.action (p.e.symm g) = a
    rcases a with ⟨f,f',_,_⟩
    exact ComplexManifold.HolomorphicMap.holomorphic f
  exact h.pull_realForm_iff _ hd

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveOfKahlerType
end
