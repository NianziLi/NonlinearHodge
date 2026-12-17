import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFixedLift

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {P E S G ι κ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {c : κ → OpenPartialHomeomorph S ℂ}
  {H : Charts G Z η} {e : η} {u v : FixedTensor ι E Z}
  {σ τ : ℂ → P} {z : ℂ} {a b : Z} {d : OpenPartialHomeomorph S ℂ}

variable {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
set_option maxHeartbeats 2400000

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open Metric
open scoped Classical

variable {j : CurveAtlas S κ} {k : κ} {i : ι}

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : Y → Subtype (stablePair A j.e H e F)}
    {w : Y → Fiber F A j.e H e} {t : Y}

/-- Pointwise real differentiability of the Higgs field on the fixed
smooth bundle. No differentiability of moving holomorphic frames. -/
def fieldDiff (A : Atlas P E S G ι) (r : Y → FixedTensor ι E Z) (t : Y) : Prop :=
  ∀ i y, y ∈ (A.c i).target → ∀ v : E, DifferentiableAt ℝ (fun p => (r p).Φ i y v) t

def fieldSpeed (A : Atlas P E S G ι) (r : Y → FixedTensor ι E Z) (t h : Y)
    (σ : ℂ → P) (i : ι) (z : ℂ) : Z :=
  fderiv ℝ (fun p => evalAt A σ i z (r p)) t h

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
theorem fieldDiff.eval {r : Y → FixedTensor ι E Z}
    (hd : fieldDiff A r t) (hi : σ z ∈ (A.c i).source) :
    DifferentiableAt ℝ (fun p => evalAt A σ i z (r p)) t :=
  hd i _ ((A.c i).map_source hi) _

omit [IsTopologicalGroup G] in
theorem killing_real_derivative (hc : ComplexSemisimple H e) {m : Y → Z}
    (hm : DifferentiableAt ℝ m t) :
    DifferentiableAt ℝ (fun p => hc.chartKilling (m p) (m p)) t ∧
    ∀ h, fderiv ℝ (fun p => hc.chartKilling (m p) (m p)) t h =
      2 * hc.chartKilling (m t) (fderiv ℝ m t h) := by
  let B : Z →L[ℂ] Z →L[ℂ] ℂ :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp hc.chartKilling).toContinuousLinearMap
  let B' : Z →L[ℝ] Z →L[ℝ] ℂ :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ Z ℂ ℝ ℝ).toContinuousLinearMap.comp
      (B.restrictScalars ℝ)
  have hd := B'.hasFDerivAt_of_bilinear hm.hasFDerivAt hm.hasFDerivAt
  refine ⟨hd.differentiableAt,?_⟩
  intro h
  have he : fderiv ℝ (fun p => hc.chartKilling (m p) (m p)) t h =
      hc.chartKilling (m t) (fderiv ℝ m t h) + hc.chartKilling (fderiv ℝ m t h) (m t) :=
    DFunLike.congr_fun hd.fderiv h
  rw [he,chartKilling_swap hc (fderiv ℝ m t h) (m t),← two_mul]

theorem sample_real_derivative (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (hr : ∀ y, Quot.mk _ (r y) = (w y).val)
    (hd : fieldDiff A (fun y => (r y).val) t)
    (hs : FrameGerm A (j.e k) (r t).val σ z a) (hi : σ z ∈ (A.c i).source) :
    let V := fun y => (fiberQuadratic (j := j) pr hc (w y)).val k z
    DifferentiableAt ℝ V t ∧ ∀ h, fderiv ℝ V t h =
      2 * hc.chartKilling a (fieldSpeed A (fun y => (r y).val) t h σ i z) := by
  let m := fun y => evalAt A σ i z (r y).val
  have he : (fun y => (fiberQuadratic (j := j) pr hc (w y)).val k z) =
      (fun y => hc.chartKilling (m y) (m y)) :=
    funext fun y => fixed_lift_square (j := j) pr hc (w y) (r y) (hr y) hs hi
  have hm : m t = a := hs.eval_self hi
  dsimp only
  rw [he]
  obtain ⟨h₁,h₂⟩ := killing_real_derivative (m := m) hc (hd.eval hi)
  refine ⟨h₁,?_⟩
  intro h
  rw [h₂ h,hm]
  rfl

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
