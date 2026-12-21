import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKRigidity
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKScalarVariation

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


variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]

variable [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- The holomorphicity conclusion for a given smooth variation field.
Only scalar curvatures on the closed interval enter the argument. -/
theorem holomorphic_variation {η : ℝ → Forms n Y} {t : ℝ}
    {W : Patch n Y → Coord n → Coord n} {u : Y → ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (ho : Kahler (η t))
    (hs : ∀ (c : Patch n Y) x, x ∈ c.dom →
      ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => η p.1 c p.2) (t,x))
    (hc : ∀ s ∈ Icc (0:ℝ) 1, ∃ S : ℝ, ∀ c, ∀ x ∈ c.dom, scalar (η s c) x = S)
    (hl : PoissonFieldLaw W) (hw : ∀ c, ContDiffOn ℝ ∞ (W c) c.dom)
    (hu : ∀ c : Patch n Y, ContDiffOn ℝ ∞ (u ∘ c.param) c.dom)
    (hg : ∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ v,
      η t c x (W c x) (Complex.I • v) = fderiv ℝ (u ∘ c.param) x v)
    (hd : ∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ v w,
      HasDerivAt (fun s => η s c x v w)
        (exteriorOne (fun z => η t c z (W c z)) x v w) t) :
    ∀ c : Patch n Y, ContDiffOn ℂ ∞ (W c) c.dom := by
  apply gradient_holomorphic ho hl hw hu hg
  intro c x hx
  have he (s) (hs' : s ∈ Icc (0:ℝ) 1) (a) (ha : a ∈ c.dom) (b) (hb : b ∈ c.dom) :
      scalar (η s c) a = scalar (η s c) b := by
    obtain ⟨S,h⟩ := hc s hs'
    rw [h c a ha,h c b hb]
  have hr (y) (hy : y ∈ c.dom) := scalar_variation (η := fun s => η s c)
    (t := t) c.openDom (ho.1 c) (hw c) (hd c) (he t ht) hy (hs c y hy)
  have hD := uniqueDiffOn_Icc (show (0:ℝ) < 1 by norm_num) t ht
  filter_upwards [c.openDom.mem_nhds hx] with y hy
  have hd' : HasDerivWithinAt (fun s => scalar (η s c) y)
      (-traceA (η t c x) (localExterior (variationCovector (η t c) (W c)) x))
      (Icc (0:ℝ) 1) t :=
    (hr x hx).hasDerivWithinAt.congr (fun s hs' => he s hs' y hy x hx) (he t ht y hy x hx)
  exact neg_inj.mp (((hr y hy).hasDerivWithinAt.derivWithin hD).symm.trans
    (hd'.derivWithin hD))

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
