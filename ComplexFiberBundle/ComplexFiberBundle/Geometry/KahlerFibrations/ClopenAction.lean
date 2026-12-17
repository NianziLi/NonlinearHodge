import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedActionTopology

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames.Component

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {ι : Type*} {L : LineAtlas n Y ι} {U : TopologicalSpace.Opens Y}
  {κ : Type*} {L' : LineAtlas n U κ}

/-- Continuity of extension by the identity only uses the action formulas.
There is no choice of a lift in the topology of the automorphism group. -/
theorem clopen_continuous (hU : IsClosed (U : Set Y))
    (e : polarizedGroup L' → polarizedGroup L)
    (hi : ∀ g (x : U), (e g).val.e x.val = (g.val.e x).val)
    (ho : ∀ g (x : Y), x ∉ U → (e g).val.e x = x) :
    letI := actionTopology (evalGroup (polarizedGroup L'))
    letI := actionTopology (evalGroup (polarizedGroup L))
    Continuous e := by
  let := actionTopology (evalGroup (polarizedGroup L'))
  let := actionTopology (evalGroup (polarizedGroup L))
  let : CompactSpace U := isCompact_iff_compactSpace.mp hU.isCompact
  apply continuous_iff_continuousAt.mpr
  intro a
  apply (tendsto_iff_joint L e (e a)).mpr
  intro y
  rw [← nhds_prod_eq]
  by_cases hy : y ∈ U
  · let x : U := ⟨y,hy⟩
    let i := Prod.map (id : polarizedGroup L' → polarizedGroup L') (Subtype.val : U → Y)
    have he : IsOpenEmbedding i := IsOpenEmbedding.id.prodMap U.isOpen.isOpenEmbedding_subtypeVal
    have hj : Continuous (fun p : polarizedGroup L' × U => p.1.val.e p.2) :=
      action_continuous (evalGroup (polarizedGroup L'))
    have hm : map i (𝓝 (a,x)) = 𝓝 (a,y) := he.map_nhds_eq _
    rw [← hm,tendsto_map'_iff,show (e a).val.e y = _ from hi a x]
    exact ((continuous_subtype_val.comp hj).tendsto (a,x)).congr'
      (Eventually.of_forall fun p => (hi p.1 p.2).symm)
  · rw [ho a y hy]
    refine (continuous_snd.tendsto (a,y)).congr' ?_
    filter_upwards [continuous_snd.continuousAt
      (hU.isOpen_compl.mem_nhds (show y ∈ (U : Set Y)ᶜ from hy))] with p hp
    exact (ho p.1 p.2 hp).symm

theorem clopen_component (hU : IsClosed (U : Set Y))
    (e : polarizedGroup L' → polarizedGroup L)
    (hi : ∀ g (x : U), (e g).val.e x.val = (g.val.e x).val)
    (ho : ∀ g (x : Y), x ∉ U → (e g).val.e x = x) (g : polarizedGroup L') :
    letI := actionTopology (evalGroup (polarizedGroup L'))
    letI := actionTopology (evalGroup (polarizedGroup L))
    g ∈ connectedComponent (1 : polarizedGroup L') →
      e g ∈ connectedComponent (1 : polarizedGroup L) := by
  let := actionTopology (evalGroup (polarizedGroup L'))
  let := actionTopology (evalGroup (polarizedGroup L))
  have he : e 1 = 1 := by
    refine Subtype.ext (bihol_ext fun y => ?_)
    by_cases hy : y ∈ U
    · exact hi 1 ⟨y,hy⟩
    · exact ho 1 y hy
  intro hg
  have hm := (clopen_continuous hU e hi ho).mapsTo_connectedComponent 1 hg
  rwa [he] at hm

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames.Component
end
