import ComplexFiberBundle.Geometry.HodgeVariation.RelativeProductInverse
import ComplexFiberBundle.Geometry.HodgeVariation.RelativeEnergyOrthogonal
import ComplexFiberBundle.Geometry.HodgeVariation.CenteredClassifyingMap

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.HodgeVariation

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.ProductGerm

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D} {U : Set S} {s : S}
    {H : D ≃ Part L A U} {T : HolProduct L A s}
    {C : GeometricChart plots} {a : C.D.Pts}
    {B : QuotientChart L (curveCoordinates A)} {b : B.D.Pts}
    {r : S}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

variable {N : MarkedNeighborhood A s}
    (k : ProductGerm H (flatProduct N L).product C a B b r)

theorem source_section (hs : SmoothInCharts H plots)
    (hbase : (H (C.c a)).val.val.1 = r) (g : FiberCoordinates B s b)
    (T₀ : W ≃L[ℝ] Coord g.n) :
    ∃ ν : Coord (A.baseDimension r) × W → C.D.Pts,
      let Φ := fun z => (ν z).val
      Φ 0 = a.val ∧ ContDiffAt ℝ ∞ Φ 0 ∧ Function.Bijective (fderiv ℝ Φ 0) ∧
      Tendsto ν (𝓝 0) (𝓝 a) ∧
      ∀ᶠ z in 𝓝 0, k.Z (Φ z) = (z.1,g.ψ (T₀ z.2)) ∧
        ∃ hu : (H (C.c (ν z))).val.val.1 ∈ N.domain,
          markedClass N (H (C.c (ν z))).val hu = g.value (T₀ z.2) ∧
          (Common.base A).c r (H (C.c (ν z))).val.val.1 = z.1 := by
  classical
  obtain ⟨Φ,h₀,hd,hz,hr,hbij⟩ := k.product_inverse hs hbase g T₀
  let ν := fun z => if h : Φ z ∈ C.D.region then (⟨Φ z,h⟩ : C.D.Pts) else a
  have he : (fun z => (ν z).val) =ᶠ[𝓝 0] Φ := by
    filter_upwards [hr] with z h
    obtain ⟨u,hu,_⟩ := h
    have hm : Φ z ∈ C.D.region := hu ▸ u.property
    simp only [ν,dite_eq_left hm]
  have ht : Tendsto (fun z => (ν z).val) (𝓝 0) (𝓝 a.val) :=
    (show Tendsto Φ (𝓝 0) (𝓝 a.val) from h₀ ▸ hd.continuousAt.tendsto).congr' he.symm
  refine ⟨ν,he.self_of_nhds.trans h₀,hd.congr_of_eventuallyEq he,?_,
    tendsto_subtype_rng.mpr ht,?_⟩
  · rw [he.fderiv_eq]
    exact hbij
  filter_upwards [he,hz,hr] with z e h h'
  obtain ⟨u,hu,hv⟩ := h'
  have eq : ν z = u := Subtype.ext (e.trans hu.symm)
  exact ⟨(congrArg k.Z e).trans h,by rw [eq]; exact hv⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.ProductGerm
end
