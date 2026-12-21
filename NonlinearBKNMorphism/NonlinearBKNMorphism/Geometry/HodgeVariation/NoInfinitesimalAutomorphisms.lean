import NonlinearBKNMorphism.Geometry.HodgeVariation.IntrinsicMarkedFamily
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContinuousMap unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedOrbit
open MarkedSeparation
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A global holomorphic tangent section expressed in the chosen curve charts. -/
def HolomorphicField (v : X → X → ℂ) : Prop :=
  (∀ i x, x ∈ (chartAt ℂ i).source →
    AnalyticAt ℂ (v i ∘ (chartAt ℂ i).symm) (chartAt ℂ i x)) ∧
  ∀ i j x, x ∈ (chartAt ℂ i).source → x ∈ (chartAt ℂ j).source →
    deriv ((chartAt ℂ j) ∘ (chartAt ℂ i).symm) (chartAt ℂ i x) * v i x = v j x

theorem field_continuous {v : X → X → ℂ} (hv : HolomorphicField v) {i x : X}
    (hx : x ∈ (chartAt ℂ i).source) : ContinuousAt (v i) x := by
  let e := chartAt ℂ i
  have h := (hv.1 i x hx).continuousAt.comp (f := e) (e.continuousAt hx)
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact congrArg (v i) (e.left_inv hy).symm

theorem contract {v ω : X → X → ℂ} (hv : HolomorphicField v)
    (hω : IsHolomorphicDifferential ω) (i x : X) (hi : x ∈ (chartAt ℂ i).source) :
    ω i x * v i x = ω x x * v x x := by
  have hx := mem_chart_source ℂ x
  rw [← hω.2 i x x hi hx,mul_assoc,hv.2 i x x hi hx]

theorem contract_holomorphic {v ω : X → X → ℂ} (hv : HolomorphicField v)
    (hω : IsHolomorphicDifferential ω) (x : X) :
    let e := chartAt ℂ x
    AnalyticAt ℂ ((fun z => ω z z * v z z) ∘ e.symm) (e x) := by
  let e := chartAt ℂ x
  have hx := mem_chart_source ℂ x
  apply ((hω.1 x x hx).mul (hv.1 x x hx)).congr
  filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with y hy
  exact contract hv hω x _ (e.map_target hy)

variable [CompactSpace X] [PreconnectedSpace X]

/-- Maximum modulus on a compact connected curve. -/
theorem scalar_rigid {f : X → ℂ}
    (hf : ∀ x, AnalyticAt ℂ (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x))
    (x y : X) : f x = f y := by
  have hc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro z
    let e := chartAt ℂ z
    have hz := mem_chart_source ℂ z
    have h := (hf z).continuousAt.comp (f := e) (e.continuousAt hz)
    apply h.congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hz] with w hw
    exact congrArg f (e.left_inv hw).symm
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn ⟨x,mem_univ _⟩ hc.norm.continuousOn
  have hu : IsOpen {z | f z = f p} := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    let e := chartAt ℂ z
    have he := mem_chart_source ℂ z
    have hm : IsLocalMax (norm ∘ f ∘ e.symm) (e z) := by
      apply IsMaxOn.isLocalMax (s := univ) _ univ_mem
      intro w _
      change ‖f (e.symm w)‖ ≤ ‖f (e.symm (e z))‖
      rw [e.left_inv he,show f z = f p from hz]
      exact hp (mem_univ _)
    have h := Complex.eventually_eq_of_isLocalMax_norm
      ((hf z).eventually_analyticAt.mono fun _ ha => ha.differentiableAt) hm
    filter_upwards [e.open_source.mem_nhds he, (e.continuousAt he).eventually h] with w hw hh
    change f (e.symm (e w)) = f (e.symm (e z)) at hh
    rw [e.left_inv hw,e.left_inv he] at hh
    exact hh.trans hz
  have he := (show IsClopen {z | f z = f p} from ⟨isClosed_eq hc continuous_const,hu⟩).eq_univ
    ⟨p,rfl⟩
  have h (z : X) : f z = f p := show z ∈ {w | f w = f p} from he.symm ▸ mem_univ z
  exact (h x).trans (h y).symm

/-- No infinitesimal automorphisms when the genus is at least two. -/
theorem field_zero (hg : GeometricGenusAtLeastTwo X)
    {v : X → X → ℂ} (hv : HolomorphicField v) (i x : X) (hi : x ∈ (chartAt ℂ i).source) :
    v i x = 0 := by
  obtain ⟨α,β,hα,hβ,hind⟩ := hg
  obtain ⟨c,d,hcd,hx⟩ : ∃ c d : ℂ, (c ≠ 0 ∨ d ≠ 0) ∧ c * α x x + d * β x x = 0 := by
    by_cases ha : α x x = 0
    · exact ⟨1,0,Or.inl one_ne_zero,by simp [ha]⟩
    · exact ⟨β x x,-α x x,Or.inr (neg_ne_zero.mpr ha),by ring⟩
  let ω := fun i x => c * α i x + d * β i x
  have hω : IsHolomorphicDifferential ω := differentialLinearCombination hα hβ c d
  by_contra h
  apply (differentialFiniteZeros hω (hind c d hcd)).2 x
  filter_upwards [(field_continuous hv hi).eventually_ne h,
    (chartAt ℂ i).open_source.mem_nhds hi] with y hy hy'
  have he : ω i y * v i y = 0 := (contract hv hω i y hy').trans
    ((scalar_rigid (f := fun z => ω z z * v z z) (contract_holomorphic hv hω) y x).trans
      (by rw [show ω x x = 0 from hx,zero_mul]))
  rw [← hω.2 y i y (mem_chart_source ℂ y) hy',(mul_eq_zero.mp he).resolve_right hy,zero_mul]

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedOrbit
end
