import ComplexFiberBundle.Geometry.HodgeVariation.HolomorphicReductionTransitions

noncomputable section

open Filter Set Topology
open scoped ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable {P E X κ ι κ₀ : Type*} [TopologicalSpace P] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Atlas P E X G ι} {j : CurveAtlas X κ} {D : Charts X (Fin 2 → ℝ) κ₀}
  {J : ι → E → E →L[ℝ] E} {L : Subgroup G} {R : Set P}


open ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ Z] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {u : FixedTensor ι E Z}

/-- The parabolic degree for any choice of one curve chart per point.
The degree is constructed before choosing the metric. -/
theorem ReductionFrames.degree (V : ReductionFrames A j u.J L R)
    (pr : Principal A D H) (h : ComplexSemisimple H e) (hp : fixedPair A H e F u)
    (c : X → κ) (hc : ∀ x, x ∈ (j.e (c x)).source) :
    ∃ d : ℤ, HasParabolicDegree A j.e H e u.J L R d ∧
      ∀ b : X → X → ℝ,
        (∀ i x, x ∈ V.U i → ContDiffAt ℝ ∞ (b i ∘ (j.e (c x)).symm) (j.e (c x) x)) →
        (∀ i k x, x ∈ V.U i → x ∈ V.U k →
          b k x = b i x + Real.log (‖(h.determinantCharacter L (V.change i k x) : ℂ)‖ ^ 2)) →
        (∀ i x, x ∈ V.U i → 0 ≤ (lap (b i ∘ (j.e (c x)).symm) (j.e (c x) x)).re) →
        d ≤ 0 ∧ (d = 0 → ∀ i x, x ∈ V.U i →
          (lap (b i ∘ (j.e (c x)).symm) (j.e (c x) x)).re = 0) := by
  let : ChartedSpace ℂ X := {
    atlas := Set.range j.e
    chartAt := fun x => j.e (c x)
    mem_chart_source := hc
    chart_mem_atlas := fun x => ⟨c x,rfl⟩ }
  exact V.parabolic_degree pr h (fun x => ⟨c x,rfl⟩) (V.holomorphic pr h hp)

/-- Every invariant reduction of a fixed pair has a degree in the
divisor convention used in the stability criterion. -/
theorem InvariantReduction.degree (pr : Principal A D H) (h : ComplexSemisimple H e)
    (hp : fixedPair A H e F u) (hr : InvariantReduction A j.e H e u.J u.Φ L R) :
    ∃ d : ℤ, HasParabolicDegree A j.e H e u.J L R d := by
  choose c hc using j.cover
  obtain ⟨V⟩ := hr.frames (j := j)
  obtain ⟨d,hd,_⟩ := V.degree pr h hp c hc
  exact ⟨d,hd⟩

/-- A sufficient criterion for stability in terms of local Hermitian
metrics on the adjoint determinant lines of invariant reductions. -/
theorem fixedPair.higgsStable_of_metric (pr : Principal A D H) (h : ComplexSemisimple H e)
    (hp : fixedPair A H e F u)
    (metric : ∀ L M : Subgroup G, ParabolicLevi H L M → ∀ R : Set P,
      InvariantReduction A j.e H e u.J u.Φ L R →
        ∃ (V : ReductionFrames A j u.J L R) (b : X → X → ℝ),
          (∀ i k x, x ∈ V.U i → x ∈ V.U k →
            b k x = b i x + Real.log (‖(h.determinantCharacter L (V.change i k x) : ℂ)‖ ^ 2)) ∧
          (∀ i x, x ∈ V.U i → ∀ k, x ∈ (j.e k).source →
            ContDiffAt ℝ ∞ (b i ∘ (j.e k).symm) (j.e k x) ∧
            0 ≤ (lap (b i ∘ (j.e k).symm) (j.e k x)).re) ∧
          (∃ i x, x ∈ V.U i ∧ ∃ k, x ∈ (j.e k).source ∧
            0 < (lap (b i ∘ (j.e k).symm) (j.e k x)).re)) :
    HiggsStable A j.e H e u.J u.Φ := by
  intro L M hl R hr
  obtain ⟨V,b,hb,hs,i,x,hi,k,hk,hpos⟩ := metric L M hl R hr
  have hx (y : X) : ∃ l, y ∈ (j.e l).source ∧ (y = x → l = k) := by
    by_cases hy : y = x
    · exact ⟨k,hy.symm ▸ hk,fun _ => rfl⟩
    obtain ⟨l,hl⟩ := j.cover y
    exact ⟨l,hl,fun h => (hy h).elim⟩
  choose c hc using hx
  obtain ⟨d,hd,hm⟩ := V.degree pr h hp c (fun y => (hc y).1)
  obtain ⟨hle,he⟩ := hm b (fun a y ha => (hs a y ha _ (hc y).1).1) hb
    (fun a y ha => (hs a y ha _ (hc y).1).2)
  refine ⟨d,hd,lt_of_le_of_ne hle fun hz => ?_⟩
  have hz' := he hz i x hi
  rw [(hc x).2 rfl] at hz'
  exact hpos.ne' hz'


end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
