import NonlinearBKNMorphism.Geometry.KahlerFibrations.ExactFormRegularity

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff Manifold Topology InnerProductSpace
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation.Exact

open ComplexFiberBundle.Geometry.Mabuchi.LocalPoisson

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]
variable {A : Forms n Y}

set_option maxHeartbeats 2400000
variable [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
/-- The scalar weak solution for an exact real (1,1)-form is smooth
on every chart, including when the manifold is disconnected. -/
theorem solve (hA : Kahler A) (V : Datum A) :
    ∃ g : smoothFunctions n Y, ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ddc g.val c z a b = exteriorOne (insertion A V c) z a b := by
  obtain ⟨u,β,hc,hr,hw,ht⟩ := distributionalDefect hA V
  have hj : TypeOneOne β :=
    fun c ψ hψ a b => (ht c ψ hψ.1 hψ.2.1 hψ.2.2 a b).1
  have hz : Closed β :=
    weakExactPrimitiveClosed hA (hr.compatible hA)
      (fun c _ K hk hi => hr.memLp c K hk hi)
      (primitive_of_realizes hA V hr hw) hj
  obtain ⟨f,hf⟩ := weakPotentialLimit hA V u hc (by
    intro c ψ hψ hk hs a b
    have he : weakExterior (β c) a b ψ = 0 := hz c ψ ⟨hψ,hk,hs⟩ a b
    exact he ▸ (ht c ψ hψ hk hs a b).2)
  obtain ⟨g,hg⟩ := glueScalarRepresentatives (n := n) f
    (fun c d _ h => ae_changeParam c d h)
    (fun c _ hp => chartTraceRegularity hA V c f (hf c).1 (hf c).2 hp)
  refine ⟨g,fun c => ?_⟩
  exact ddc_of_weak_representative hA V c f (hf c).1 (hf c).2 g (hg c)

end ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation.Exact

namespace ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]
variable [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- Every exact real (1,1)-form on a compact Kähler manifold has
a global smooth real potential for dᶜu = −du ∘ J / 2. -/
theorem exactRealPotential {om : Forms n Y} {a : OneForm n Y}
    (ho : Kahler om) (ha : SmoothCovectorField a)
    (ht : ∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ v w : Coord n,
      localExterior (a c) x (Complex.I • v) (Complex.I • w) = localExterior (a c) x v w) :
    ∃ u : Y → ℝ, SmoothPotential (n := n) u ∧ ∀ c : Patch n Y, ∀ x ∈ c.dom,
      ∀ v w, ddc u c x v w = localExterior (a c) x v w := by
  obtain ⟨V,hv,he⟩ := smoothCovectorDual ho a ha
  have hd (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) (v w : Coord n) :
      exteriorOne (fun y => om c y (V.val c y)) x v w = localExterior (a c) x v w := by
    have hh : (fun y => om c y (V.val c y)) =ᶠ[𝓝 x] a c := by
      filter_upwards [c.openDom.mem_nhds hx] with y hy using he c y hy
    unfold exteriorOne
    rw [hh.fderiv_eq]
    rfl
  let W : Exact.Datum om := ⟨V,hv,by
    intro c x hx v w
    rw [hd c x hx,hd c x hx,ht c x hx]⟩
  obtain ⟨g,hg⟩ := Exact.solve ho W
  exact ⟨g.val,g.property,fun c x hx v w => (hg c x hx v w).trans (hd c x hx v w)⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
end
