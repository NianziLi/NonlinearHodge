import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKCurvatureVariation

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}

section Potentials

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]

/-- Time derivative of a family of real potentials, with all other parameters fixed. -/
def potentialTime (p : E → ℝ → Y → ℝ) (b : E) (t : ℝ) (y : Y) : ℝ :=
  deriv (fun s => p b s y) t

theorem potentialTime_contDiff {D : Set (E × ℝ)} (hd : IsOpen D)
    {p : E → ℝ → Y → ℝ}
    (hs : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun q : (E × ℝ) × Coord n => p q.1.1 q.1.2 (c.param q.2)) (D ×ˢ c.dom)) :
    ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun q : (E × ℝ) × Coord n => potentialTime p q.1.1 q.1.2 (c.param q.2)) (D ×ˢ c.dom) := by
  intro c q hq
  let P := fun a : (E × ℝ) × Coord n => p a.1.1 a.1.2 (c.param a.2)
  let e : (E × ℝ) × Coord n := ((0,1),0)
  have hU := hd.prod c.openDom
  have hC : ContDiffAt ℝ ∞ P q := (hs c).contDiffAt (hU.mem_nhds hq)
  have hS : ContDiffAt ℝ ∞ (fun a => fderiv ℝ P a e) q :=
    (hC.fderiv_right (by simp)).clm_apply contDiffAt_const
  apply ContDiffAt.contDiffWithinAt
  apply hS.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hq] with a ha
  have hp : DifferentiableAt ℝ P a :=
    ((hs c).contDiffAt (hU.mem_nhds ha)).differentiableAt (by simp)
  have he : HasDerivAt (fun r : ℝ => ((a.1.1,r),a.2)) e a.1.2 :=
    ((hasDerivAt_const a.1.2 a.1.1).prodMk (hasDerivAt_id' a.1.2)).prodMk
      (hasDerivAt_const a.1.2 a.2)
  exact (hp.hasFDerivAt.comp_hasDerivAt _ he).deriv

theorem ddc_variation {D : Set (E × ℝ)} (hd : IsOpen D)
    {p : E → ℝ → Y → ℝ}
    (hs : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun q : (E × ℝ) × Coord n => p q.1.1 q.1.2 (c.param q.2)) (D ×ˢ c.dom)) :
    ∀ b t, (b,t) ∈ D → ∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ v w,
      HasDerivAt (fun s => ddc (p b s) c x v w) (ddc (potentialTime p b t) c x v w) t := by
  intro b t hbt c x hx v w
  let H := fun (s : ℝ) (y : Coord n) => p b s (c.param y)
  have hc (y : Coord n) (hy : y ∈ c.dom) :
      ContDiffAt ℝ ∞ (fun q : ℝ × Coord n => H q.1 q.2) (t,y) := by
    have hp := (hs c).contDiffAt ((hd.prod c.openDom).mem_nhds
      (show ((b,t),y) ∈ D ×ˢ c.dom from ⟨hbt,hy⟩))
    exact hp.comp (t,y) (f := fun q : ℝ × Coord n => ((b,q.1),q.2))
      ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)
  have ht : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => H s y) (potentialTime p b t (c.param y)) t := by
    filter_upwards [c.openDom.mem_nhds hx] with y hy
    have he : ContDiffAt ℝ ∞ (fun s => H s y) t :=
      (hc y hy).comp t (f := fun s => (s,y)) (contDiffAt_id.prodMk contDiffAt_const)
    exact (he.differentiableAt (by simp)).hasDerivAt
  have ht' := curv_variation (h := H) (u := potentialTime p b t ∘ c.param) (hc x hx) ht
  let R := ContinuousLinearMap.apply ℝ (Covector n) v
  let S := ContinuousLinearMap.apply ℝ ℝ w
  have hv := linear_variation (E := Bilinear n) (F := Covector n) R ht'
  have hb := linear_variation (E := Covector n) (F := ℝ) S hv
  change HasDerivAt (fun s => curv (H s) x v w) (curv (potentialTime p b t ∘ c.param) x v w) t at hb
  simpa only [curv_apply,H,ddc,Function.comp_def] using hb

end Potentials

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
