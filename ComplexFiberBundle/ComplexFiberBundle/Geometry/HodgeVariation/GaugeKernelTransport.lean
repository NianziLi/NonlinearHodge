import ComplexFiberBundle.Geometry.HodgeVariation.FlatAdjointLines
import ComplexFiberBundle.Geometry.HodgeVariation.ChartParallelZero
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeReadVanishing

noncomputable section
open Complex LieAlgebra Filter Set
open scoped ContDiff ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2700000
set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 250000

open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom

variable {X κ Q E ι κ₀ : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PathConnectedSpace X] {j : CurveAtlas X κ} [TopologicalSpace Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ConnectedSpace G] [T2Space G] {L : LieCharts G}
    {A : Atlas Q E X G ι} {D : Charts X (Fin 2 → ℝ) κ₀}
    {u u' : FixedTensor ι E (Coord L.dim)} {R : Set Q} {F : Frame A}
    {adjoint : Coord L.dim → Coord L.dim} {a : Connection L X}

/-- For a flat reading in the given Lie charts, the right logarithmic
derivative along horizontal sections identifies the infinitesimal Higgs
automorphisms with parallel adjoint sections. Irreducibility eliminates them. -/
theorem gauge_zero_of_transport (ss : SemisimpleGroup G)
    (U : FramedAtlas A j L.dolbeaultCharts u)
    (pr : Principal A D L.dolbeaultCharts)
    (hc : ComplexSemisimple L.dolbeaultCharts (1 : G))
    (hread : Interprets A u' R L.dolbeaultCharts 1 adjoint a F) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    ∀ {P : HiggsData (U.asAdjoint pr hc)} (M : HitchinConnection P (U.asJet pr hc)),
    (∀ (i : κ) (w : ℂ), w ∈ (j.e i).target → ∀ (f : X → Q),
      (∀ᶠ y in 𝓝 ((j.e i).symm w), A.π (f y) = y) →
      FlatAt A u' R L.dolbeaultCharts 1 adjoint f ((j.e i).symm w) →
      let g := fun z => U.ratio pr i (f ((j.e i).symm z))
      ∀ v : ℂ, ContinuousAt (fun t : ℝ => g (w+t • v)) 0 ∧
        HasDerivAt (fun t : ℝ => L.dolbeaultCharts.c 1 (g (w+t • v) * (g w)⁻¹))
          ((-v) • (M.A i w + higgsPart P i w) - (conj v) • adjointPart P i w) 0) →
    ∀ s : Sec (U.asAdjoint pr hc), gaugeD P s = 0 → s = 0 := by
  let _ := hc.chartRing
  let _ := hc.chartAlgebra
  intro P M hv s hs
  refine gauge_read_vanishing (u' := u') U pr hc hread (L.parallel_zero ss a) s ?_
  intro i x hx f hf hm
  refine parallel_read_in_section U pr hc M s hs i x hx f ?_
  have ht : Tendsto (j.e i).symm (𝓝 (j.e i x)) (𝓝 x) := by
    simpa only [(j.e i).left_inv hx] using
      ((j.e i).symm.continuousAt ((j.e i).map_source hx)).tendsto
  filter_upwards [(j.e i).open_target.mem_nhds ((j.e i).map_source hx),
    ht.eventually hf.eventually_nhds,ht.eventually hm] with w hw hw' hm'
  exact hv i w hw f hw' hm'

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
