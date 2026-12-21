import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKGradientVariation
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKHolomorphicVariation

/-!
# A holomorphic gradient on each compact cscK fiber

For a smooth path of Kähler forms written in terms of potentials,
differentiate the potentials and take the real gradient with respect
to the moving form. The gradient variation and scalar variation
theorems of the first paper give holomorphicity, also at the endpoints.
-/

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
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

namespace NonlinearBKNMorphism.Polarized.Jumping

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]

set_option maxHeartbeats 1100000

/-- The real gradient of the time derivative of the potential is
holomorphic on each fiber. Only the scalar curvature on the closed
time interval is assumed to be constant in the space variable. -/
theorem holomorphic_gradient (η : ℝ → Forms n Y) (Ω : Forms n Y) (p : ℝ → Y → ℝ)
    (ho : ∀ t, Kahler (η t))
    (hs : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun q : ℝ × Coord n => η q.1 c q.2) (univ ×ˢ c.dom))
    (hp : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun q : ℝ × Coord n => p q.1 (c.param q.2)) (univ ×ˢ c.dom))
    (he : ∀ t, ∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ v w,
      η t c x v w = Ω c x v w + 2 * ddc (p t) c x v w)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, ∃ r : ℝ, ∀ c : Patch n Y, ∀ x ∈ c.dom, scalar (η t c) x = r)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    let u := fun y => deriv (fun s => p s y) t
    (∀ c : Patch n Y, ContDiffOn ℝ ∞ (u ∘ c.param) c.dom) ∧
      ∃ W : Patch n Y → Coord n → Coord n, PoissonFieldLaw W ∧
        (∀ c, ContDiffOn ℂ ∞ (W c) c.dom) ∧
        (∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ v,
          η t c x (W c x) (Complex.I • v) = fderiv ℝ (u ∘ c.param) x v) := by
  let d := fun q : (ℝ × ℝ) × Coord n => (q.1.2,q.2)
  have hd : ContDiff ℝ ∞ d := contDiff_fst.snd.prodMk contDiff_snd
  have hm (c : Patch n Y) : MapsTo d (univ ×ˢ c.dom) (univ ×ˢ c.dom) :=
    fun _ h => ⟨mem_univ _,h.2⟩
  have hη (c : Patch n Y) := (hs c).comp hd.contDiffOn (hm c)
  have hpot (c : Patch n Y) := (hp c).comp hd.contDiffOn (hm c)
  obtain ⟨W,hl,hw,hg,hv⟩ := gradient_variation (U := (univ : Set ℝ))
    (D := univ) isOpen_univ (subset_univ _) (η := fun _ => η) (fun _ s _ => ho s)
    hη (p := fun _ => p) hpot (Ω := Ω) (fun _ _ s _ => he s)
  let u := fun y => deriv (fun s => p s y) t
  have heval : ContDiff ℝ ∞ (fun x : Coord n => (((0 : ℝ),t),x)) :=
    contDiff_const.prodMk contDiff_id
  have hm' (c : Patch n Y) : MapsTo (fun x => (((0 : ℝ),t),x)) c.dom (univ ×ˢ c.dom) :=
    fun _ h => ⟨mem_univ _,h⟩
  have hu (c : Patch n Y) : ContDiffOn ℝ ∞ (u ∘ c.param) c.dom :=
    (potentialTime_contDiff isOpen_univ (p := fun _ : ℝ => p) hpot c).comp
      heval.contDiffOn (hm' c)
  have hW (c : Patch n Y) : ContDiffOn ℝ ∞ (W 0 t c) c.dom :=
    (hw c).comp heval.contDiffOn (hm' c)
  have hgrad := hg 0 t (mem_univ _)
  refine ⟨hu,W 0 t,hl 0 t (mem_univ _),?_,hgrad⟩
  exact holomorphic_variation (η := η) (u := u) ht (ho t)
    (fun c _ hx => (hs c).contDiffAt
      ((isOpen_univ.prod c.openDom).mem_nhds ⟨mem_univ _,hx⟩))
    hc (hl 0 t (mem_univ _)) hW hu hgrad
    (fun c x hx v w => (hv 0 (mem_univ _) t ht c x hx v w).2.1)

end NonlinearBKNMorphism.Polarized.Jumping
end
