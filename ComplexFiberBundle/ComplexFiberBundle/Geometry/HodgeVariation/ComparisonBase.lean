import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonJoint
import ComplexFiberBundle.Geometry.HodgeVariation.SaturatedComponents

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}


open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

namespace Universal

variable {s : S} (N : MarkedNeighborhood A s)
    {E Z ι κ η Δ B : Type*} [TopologicalSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {V : Δ → B → Type*} [∀ a b, TopologicalSpace (V a b)]
    (J : ∀ a b, Atlas (V a b) E (CurveFiber f s) G ι)
    (c : B → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ)
    (K : Charts G Z η) (k : η)
    (φ : ↥N.domain → B)
    (α : ∀ u : ↥N.domain, CurveFiber f s ≃ₜ CurveFiber f u.val)



private theorem base_sat {B : Type*} [TopologicalSpace B] (A : ComplexBase B)
    {P : Parameter} {q : P.Pts → B} (h : Saturated A.plots P q) : A.plots P q := by
  classical
  have hq : Continuous q := by
    refine ⟨fun U hU => saturated_preimage_open (V := U) ?_ h⟩
    exact fun D g hg => hU.preimage hg.1
  refine ⟨hq,?_⟩
  intro x i hi
  let u : P.Pts → B → Option (Coord (A.dim i)) := fun _ y =>
    if y ∈ (A.c i).source then some (A.c i y) else none
  have hu : Invariant A.plots P u := by
    intro D k _ a ha t c ht
    have hm : a t ∈ (A.c i).source := by
      by_contra hm
      simp [u,hm] at ht
    obtain ⟨g,hg,he⟩ := ha.2 t i hm
    refine ⟨g,hg,?_⟩
    filter_upwards [ha.1.continuousAt.eventually ((A.c i).open_source.eventually_mem hm),he]
      with z hz he'
    simp only [u,ite_eq_left hz,he']
  obtain ⟨g,hg,he⟩ := h P id (ParamHol.ident P) (Coord (A.dim i)) u hu x
    (A.c i (q x)) (by simp [u,hi])
  refine ⟨g,hg,?_⟩
  filter_upwards [hq.continuousAt.eventually ((A.c i).open_source.eventually_mem hi),he]
    with z hz he'
  simp only [u,id_eq,ite_eq_left hz,Option.some.injEq] at he'
  exact he'.symm


variable (M : ComplexBase ↥N.domain)

theorem source_stable : ParamStable (sourcePlots N J c K k φ α M) := by
  apply sumPlots.stable
  intro a P Q b i hb hi
  exact Descent.stable (families (ℂ × Z) (familyAtlas N J φ α a) (familyCharts N c φ α) K k M)
    P Q (fun t => inclusion (ℂ × Z) (familyAtlas N J φ α a) (familyCharts N c φ α) K k (b t))
    i hb hi

/-- The base part of the comparison is determined on invariant plots.
It depends only on the inclusion of the open base chart into S. -/
theorem source_projection
    (hM : ComplexBase.Hol M (Common.base A) (Subtype.val : ↥N.domain → S))
    (C : GeometricChart (sourcePlots N J c K k φ α M)) :
    BasePlot A C.D (fun t => (C.c t).2.1.val) := by
  rw [← Common.plots_eq]
  apply hM.map
  apply base_sat
  apply C.saturated.mapWith (fun _ z => z.2.1)
  intro P _ _ q hq
  apply base_sat
  apply Saturated.locality
  intro Q k' hk x
  have hq' := source_stable N J c K k φ α M
    P Q q k' hq hk
  obtain ⟨W,hW,hx,a,b,hb,he⟩ := hq' x
  refine ⟨W,hW,hx,?_⟩
  change Saturated M.plots (paramPart Q W hW)
    (fun z => ((fun t => q (k' t)) (pin Q W hW z)).2.1)
  have hzb : (fun z : (paramPart Q W hW).Pts => (q (k' (pin Q W hW z))).2.1) =
      (fun z => (b z).1) := by
    funext z
    exact congrArg (fun m : Family N J c K k φ α => m.2.1) (he z)
  rw [hzb]
  have ht : Saturated (families (ℂ × Z) (familyAtlas N J φ α a) (familyCharts N c φ α) K k M)
      _ (fun t => inclusion (ℂ × Z) (familyAtlas N J φ α a) (familyCharts N c φ α) K k (b t)) := hb
  exact ht.mapWith (fun _ z => z.1) (fun _ _ _ _ h => h.1)

end Universal

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
