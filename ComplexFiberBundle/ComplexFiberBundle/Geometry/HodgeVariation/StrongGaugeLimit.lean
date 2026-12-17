import ComplexFiberBundle.Geometry.HodgeVariation.GaugeSmoothLimit
import Batteries.Tactic.OpenPrivate
import ComplexFiberBundle.Geometry.HodgeVariation.LpBracket
import ComplexFiberBundle.Geometry.HodgeVariation.WeakGaugeSystem

noncomputable section
open Complex LieAlgebra Filter Set MeasureTheory
open scoped ContDiff ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} (P : HiggsData J)


open ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel.StrongLimit
open private GaugeSystem.smooth_bar_classical from ComplexFiberBundle.Geometry.HodgeVariation.WeakGaugeSystem

private theorem bracket_limit (s : ℕ → Sec J) (i : ι) (u : Sec J) (p : Hol J)
    (hs : ChartL2Limit (j.e i).target (fun n => (s n).val i) (u.val i))
    (hp : ChartL2Limit (j.e i).target (fun n => (gaugeD P (s n)).2.val i) (p.val i))
    (z : ℂ) (hz : z ∈ (j.e i).target) :
    (gaugeD P u).2.val i z = p.val i z := by
  obtain ⟨K,hK,hz',hi⟩ := exists_compact_between (isCompact_singleton (x := z))
    (j.e i).open_target (singleton_subset_iff.mpr hz)
  let e := Module.finBasis ℂ L
  have hc (f : Sec J) (l : L →ₗ[ℂ] ℂ) :
      ContinuousOn (fun w => l (f.val i w)) K :=
    fun w hw => (f.property.2.1 i w (hi hw) l).continuousAt.continuousWithinAt
  have hd (f : Hol J) (l : L →ₗ[ℂ] ℂ) :
      ContinuousOn (fun w => l (f.val i w)) K :=
    fun w hw => (f.property.2.1 i w (hi hw) l).continuousAt.continuousWithinAt
  obtain ⟨σ,hσ,ht⟩ := lp_seq hK (fun n => (s n).val i) (u.val i) (fun n => hc (s n))
    (hc u) (fun k => by simpa only [map_sub] using (hs K hK hi (e.coord k)).2)
  apply ext_coord
  intro k
  let B := fun m w => e.coord k ((gaugeD P (s (σ m))).2.val i w)
  have h : TendstoInMeasure (volume.restrict K) B atTop (fun w => e.coord k (p.val i w)) := by
    apply tendsto_measure hK (fun m => hd _ _) (hd _ _)
    exact (hp K hK hi (e.coord k)).2.comp hσ.tendsto_atTop
  obtain ⟨τ,hτ,hτ'⟩ := h.exists_seq_tendsto_ae
  have he : (fun w => e.coord k ((gaugeD P u).2.val i w)) =ᵐ[volume.restrict K]
      fun w => e.coord k (p.val i w) := by
    filter_upwards [ht,hτ'] with w hw hw'
    simp only [B,gaugeD_bracket] at hw' ⊢
    exact tendsto_nhds_unique ((hw ((e.coord k).comp
      (bracketLin L (higgsPart P i w)))).comp hτ.tendsto_atTop) hw'
  exact Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset interior_subset he) isOpen_interior
    ((hd _ _).mono interior_subset) ((hd _ _).mono interior_subset)
    (hz' (mem_singleton z))

private theorem smooth_primitive (s : ℕ → Sec J) (i : ι) (b : Bar J)
    (S : ℂ → L) (hs : ChartL2Limit (j.e i).target (fun n => (s n).val i) S)
    (hb : ChartL2Limit (j.e i).target (fun n => (gaugeD P (s n)).1.val i) (b.val i)) :
    ∃ U : ℂ → L, WeakSmoothOn (j.e i).target U ∧
      ChartL2Limit (j.e i).target (fun n => (s n).val i) U := by
  have hU := (j.e i).open_target
  obtain ⟨U,hu,he⟩ := GaugeSystem.reassemble hU S (by
    intro k
    let l := (Module.finBasis ℂ L).coord k
    apply glue_smooth_representative
    exact local_smooth_of_weakBar (κ := Unit) hU (w := fun _ => l ∘ S)
      (F := fun _ => l ∘ b.val i) (G := fun _ => l ∘ b.val i)
      (P := fun _ _ _ => 0) (Q := fun _ _ _ => 0)
      (fun _ K hK hk => (hs K hK hk l).1)
      (fun _ => gauge_weak_first P i Subset.rfl s S (b.val i) hs hb l)
      (fun _ => Eventually.of_forall fun _ => by simp)
      (fun _ z hz => (b.property.2.1 i z hz l).contDiffWithinAt)
      (fun _ _ => contDiffOn_const) (fun _ _ => contDiffOn_const) ())
  exact ⟨U,hu,hs.congr he⟩

/-- Local L² convergence of a section sequence and of both observations
to smooth forms gives a single smooth global primitive. -/
theorem gauge_limit_with_sections (s : ℕ → Sec J) (b : Bar J) (p : Hol J)
    (hs : ∀ i, ∃ S, ChartL2Limit (j.e i).target (fun n => (s n).val i) S)
    (hb : ∀ i, ChartL2Limit (j.e i).target (fun n => (gaugeD P (s n)).1.val i) (b.val i))
    (hp : ∀ i, ChartL2Limit (j.e i).target (fun n => (gaugeD P (s n)).2.val i) (p.val i)) :
    ∃ u : Sec J, gaugeD P u = (b,p) := by
  choose S hS using hs
  choose U hU hc using fun i => smooth_primitive P s i b (S i) (hS i) (hb i)
  obtain ⟨u,hu⟩ := chartLimit_glue continuous_const s U hc hU
  have h' (i : ι) : ChartL2Limit (j.e i).target (fun n => (s n).val i) (u.val i) :=
    (hc i).congr ((ae_restrict_mem (j.e i).open_target.measurableSet).mono
      (fun z hz => (hu i z hz).symm))
  refine ⟨u,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · funext i z
    by_cases hz : z ∈ (j.e i).target
    · have h := GaugeSystem.smooth_bar_classical (j.e i).open_target
        (WeakSmoothOn.form i u) (WeakSmoothOn.form i b)
        (gauge_weak_first P i Subset.rfl s (u.val i) (b.val i) (h' i) (hb i)) z hz
      exact dbarUnique P (gaugeD_bar P u i z hz) h
    · exact ((gaugeD P u).1.property.1 i z hz).trans (b.property.1 i z hz).symm
  · funext i z
    by_cases hz : z ∈ (j.e i).target
    · exact bracket_limit P s i u p (h' i) (hp i) z hz
    · exact ((gaugeD P u).2.property.1 i z hz).trans (p.property.1 i z hz).symm

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end