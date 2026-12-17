import ComplexFiberBundle.Geometry.HodgeVariation.MarkedDeRhamChartChange

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.SemisimpleEnergy

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
universe u
variable {U : ComplexManifold.{u}} {D : HiggsMorphisms.Object U}
    {X G : Type*} [TopologicalSpace X]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → U.carrier} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e} {s t : U.carrier}
    {W V P Q : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]


/-- A straight path in the given total-space chart. -/
def centeredPath (D : HiggsMorphisms.Object U) (x : D.total.carrier)
    (v : D.total.model) (t : ℝ) :=
  let i := chartAt D.total.model x
  i.symm (i x + t • v)

theorem centeredPath_zero (x : D.total.carrier) (v : D.total.model) :
    centeredPath D x v 0 = x := by
  simp only [centeredPath,zero_smul,add_zero]
  exact (chartAt D.total.model x).left_inv (mem_chart_source _ _)

theorem centeredPath_tendsto (x : D.total.carrier) (v : D.total.model) :
    Tendsto (centeredPath D x v) (𝓝 0) (𝓝 x) := by
  let i := chartAt D.total.model x
  have h : Tendsto (fun t : ℝ => i x + t • v) (𝓝 0) (𝓝 (i x)) := by
    simpa using (show Continuous (fun t : ℝ => i x + t • v) by fun_prop).continuousAt
      (x := 0) |>.tendsto
  have hi : x ∈ i.source := mem_chart_source _ _
  simpa only [i.left_inv hi] using!
    (i.symm.continuousAt (i.map_source hi)).tendsto.comp h

/-- Derivative of the marked character of the given comparison H,
measured in one centered chart. -/
def ReadsComparison (H : ∀ y, FiberSpace L (curveCoordinates A) (D.projection y))
    (x : D.total.carrier) (N : MarkedNeighborhood A s)
    (k : CharacterChart D P W) (B : FiberFrame L A s k.fiberA) : Prop :=
  ∀ v : D.total.model, ∃ p : ℝ → W, p 0 = 0 ∧ HasDerivAt p (k.rate v) 0 ∧
    ∀ᶠ r in 𝓝 0, ∃ h : D.projection (centeredPath D x v r) ∈ N.domain,
      B.point (p r) = fiberCoordinate N L ⟨_,h⟩ (H _)

theorem common_rates_of_comparison
    (H : ∀ y, FiberSpace L (curveCoordinates A) (D.projection y))
    (x : D.total.carrier) (N : MarkedNeighborhood A s) (M : MarkedNeighborhood A t)
    (hx : D.projection x ∈ N.domain ∩ M.domain)
    {k : CharacterChart D P W} {l : CharacterChart D Q V}
    (B : FiberFrame L A s k.fiberA) (C : FiberFrame L A t l.fiberA)
    (hk : ReadsComparison H x N k B) (hl : ReadsComparison H x M l C) :
    CommonRates (k := k) (l := l) N M ⟨_,hx⟩ B C := by
  classical
  intro v
  let z := centeredPath D x v
  let b : ℝ → ↥(N.domain ∩ M.domain) := fun r =>
    if hb : D.projection (z r) ∈ N.domain ∩ M.domain then
      ⟨D.projection (z r),hb⟩ else ⟨D.projection x,hx⟩
  obtain ⟨p,hp,dp,ep⟩ := hk v
  obtain ⟨q,hq,dq,eq⟩ := hl v
  have hit : ∀ᶠ r in 𝓝 0, D.projection (z r) ∈ N.domain ∩ M.domain := by
    filter_upwards [ep,eq] with r hr hr'
    exact ⟨hr.choose,hr'.choose⟩
  have tb : Tendsto b (𝓝 0) (𝓝 (⟨D.projection x,hx⟩ : ↥(N.domain ∩ M.domain))) := by
    apply tendsto_subtype_rng.mpr
    have t := (D.projection.holomorphic x).continuousAt.tendsto.comp (centeredPath_tendsto x v)
    apply t.congr'
    filter_upwards [hit] with r hr
    change D.projection (z r) = (b r).val
    simp only [b,dite_eq_left hr]
  refine ⟨b,p,q,tb,hp,hq,dp,dq,?_⟩
  filter_upwards [ep,eq,hit] with r h₁ h₂ h₃
  have hbr : b r = ⟨D.projection (z r),h₃⟩ := by simp only [b,dite_eq_left h₃]
  let R (a : ↥(N.domain ∩ M.domain)) := ∃ y : FiberSpace L (curveCoordinates A) a.val,
    B.point (p r) = fiberCoordinate N L ⟨a.val,a.property.1⟩ y ∧
    C.point (q r) = fiberCoordinate M L ⟨a.val,a.property.2⟩ y
  apply Eq.mpr (congrArg R hbr)
  exact ⟨H (z r),h₁.choose_spec,h₂.choose_spec⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end