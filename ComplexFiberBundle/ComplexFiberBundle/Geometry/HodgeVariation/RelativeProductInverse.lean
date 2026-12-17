import ComplexFiberBundle.Geometry.HodgeVariation.RelativeProductCoordinates
import ComplexFiberBundle.Geometry.HodgeVariation.IsomonodromyClass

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

theorem reconstruct_fiber (k : ProductGerm H T C a B b r)
    (g : FiberCoordinates B s b) :
    ∀ᶠ x in 𝓝 a.val, g.ψ (g.inv (k.Z x).2) = (k.Z x).2 := by
  have ht : Tendsto (fun z => (k.Z z).2) (𝓝 a.val) (𝓝 b.val) := by
    simpa only [k.zero] using k.diff.continuousAt.snd.tendsto
  have hb := B.openD.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds g.onto
  filter_upwards [k.reads,ht.eventually hb] with x hx hb'
  obtain ⟨u,w,hu,_,hw,he⟩ := hx
  obtain ⟨w',h₀,e₀⟩ := hb'
  have h : w' = w := Subtype.ext (e₀.trans (congrArg Prod.snd he))
  subst w'
  rw [← e₀]
  apply h₀
  change (chartPoint B w).val.1 = s
  rw [← hw]
  exact (T.τ ⟨(H (C.c u)).val,hu⟩).2.property

variable {N : MarkedNeighborhood A s}
    (k : ProductGerm H (flatProduct N L).product C a B b r)

/-- Realize the product of base and marked de Rham coordinates back
in the given quotient chart, with both the ambient-coordinate and
monodromy-class identities on a joint neighborhood of the origin. -/
theorem product_inverse (hs : SmoothInCharts H plots)
    (hbase : (H (C.c a)).val.val.1 = r) (g : FiberCoordinates B s b)
    (T₀ : W ≃L[ℝ] Coord g.n) :
    ∃ Φ : Coord (A.baseDimension r) × W → Coord C.D.dim,
      Φ 0 = a.val ∧ ContDiffAt ℝ ∞ Φ 0 ∧
      (∀ᶠ z in 𝓝 0, k.Z (Φ z) = (z.1,g.ψ (T₀ z.2))) ∧
      (∀ᶠ z in 𝓝 0, ∃ u : C.D.Pts, u.val = Φ z ∧
        ∃ hu : (H (C.c u)).val.val.1 ∈ N.domain,
          markedClass N (H (C.c u)).val hu = g.value (T₀ z.2) ∧
          (Common.base A).c r (H (C.c u)).val.val.1 = z.1) ∧
      Function.Bijective (fderiv ℝ Φ 0) := by
  obtain ⟨Φ,h₀,hd,hbij,hr,_⟩ := k.product_coordinates g hs hbase T₀
  have ht : Tendsto Φ (𝓝 0) (𝓝 a.val) := h₀ ▸ hd.continuousAt.tendsto
  have he : ∀ᶠ z in 𝓝 0, k.Z (Φ z) = (z.1,g.ψ (T₀ z.2)) := by
    filter_upwards [hr,ht.eventually (k.reconstruct_fiber g)] with z hz hv
    exact Prod.ext hz.1 (hv.symm.trans (congrArg g.ψ hz.2))
  refine ⟨Φ,h₀,hd,he,?_,hbij⟩
  have hv : Tendsto (fun z : Coord (A.baseDimension r) × W => T₀ z.2) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (T₀.continuous.comp continuous_snd).tendsto
      (0 : Coord (A.baseDimension r) × W)
  filter_upwards [he,ht.eventually k.reads,hv.eventually g.value_spec] with z hz hh hg
  obtain ⟨u,w,hu,eu,hw,eq⟩ := hh
  obtain ⟨w',hw',ew,eh⟩ := hg
  have h : w' = w := Subtype.ext (ew.symm.trans (congrArg Prod.snd (hz.symm.trans eq)))
  subst w'
  refine ⟨u,eu,hu,?_,?_⟩
  · exact (markedClass_eq N (H (C.c u)).val hu).trans
      ((congrArg flatValue (Subtype.ext hw)).trans eh.symm)
  · have e₁ := congrArg Prod.fst (eq.symm.trans hz)
    dsimp only at e₁
    rw [(flatProduct N L).product.base_eq] at e₁
    exact e₁

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.ProductGerm
end
