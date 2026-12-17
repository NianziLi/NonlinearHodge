import ComplexFiberBundle.Geometry.PeriodMaps.RelativeDiskCohomology

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
open CechEstimate Equations

variable {I D E X S : Type} [Fintype I] [TopologicalSpace X] [TopologicalSpace S]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  {f : X → S} {s : S} {U : Opens X}

open NonlinearHodge.PaperGeometry
namespace MovingData
variable [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  {W : CoverDolbeault.OpenCover X X}
  (k : AdaptedFrames.Atlas (E := D) (B := E) f W (Coord 1))
  (hk : k.InverseHolomorphic)
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)
  {V : Opens S} {p : Code (oxCoeff D X) (preOpen hf.continuous V)}
  {q : I → Code (oxCoeff D X) (preOpen hf.continuous V)}
  (m : MovingData E f s p q)

/-- A single neighborhood supporting the entire family of holomorphic
solutions and all comparisons required by the unrestricted resolution. -/
theorem near (family : SmoothProjectiveCurves f) (hs : s ∈ V)
    (hb : Function.Bijective (frame k hk q s)) :
    ∃ (B : Opens S) (v : E → Unknown m.A (I → ℂ)), s ∈ B ∧ B ≤ V ∧
      (∀ t ∈ B, Function.Bijective (frame k hk q t)) ∧
      (∀ i, ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ⊤ (m.coefficient v i) B) ∧
      (∀ x ∈ preOpen hf.continuous B, ∃ i : m.A, x ∈ i.val.mid) ∧
      Splits (oxCoeff D X) (preOpen hf.continuous B) (fun i : m.A => i.val.mid)
        (m.liftValue v) (m.localValue v) := by
  obtain ⟨v,ha,_,_,hv⟩ := m.solution k hk family hb
  have hπ : ContinuousAt (chartAt E s) s := (chartAt E s).continuousAt (mem_chart_source E s)
  have ht := hπ.eventually (hv.and (ha.eventually_analyticAt.and
    ((MovingDisk.inner_cover family m.covers).and (MovingDisk.K_stable m.A))))
  have h : ∀ᶠ t in 𝓝 s, t ∈ V ∧ t ∈ (chartAt E s).source ∧
      Function.Bijective (frame k hk q t) ∧
      m.rows.Solves (m.diff m.a) (chartAt E s t) (v (chartAt E s t)) ∧
      DifferentiableAt ℂ v (chartAt E s t) ∧
      (∀ y : CurveFiber f t, ∃ i : m.A, y.val ∈ i.val.inner) ∧
      ∀ i j : m.A, ∀ z ∈ Disk, i.val.param (chartAt E s t) z ∈ j.val.inner →
        z ∈ i.val.K j.val := by
    filter_upwards [V.isOpen.eventually_mem hs,
      (chartAt E s).open_source.eventually_mem (mem_chart_source E s),ht]
      with t h₁ h₂ h₃
    rw [(chartAt E s).left_inv h₂] at h₃
    exact ⟨h₁,h₂,h₃.1.1,h₃.1.2,h₃.2.1.differentiableAt,h₃.2.2⟩
  obtain ⟨B,hB,ho,hs⟩ := eventually_nhds_iff.mp h
  let B' : Opens S := ⟨B,ho⟩
  refine ⟨B',v,hs,fun t ht => (hB t ht).1,fun t ht => (hB t ht).2.2.1,?_,?_,?_,?_⟩
  · intro i
    apply (oxSections_iff E B' _).mp
    intro t ht
    apply (oxCoeff_iff E _ _).mpr
    apply RelativeCurve.germ_of_mdiff
    filter_upwards [ho.eventually_mem ht] with r hr
    exact m.coefficient_hol v i r (hB r hr).2.1 (hB r hr).2.2.2.2.1
  · intro x hx
    obtain ⟨i,hi⟩ := (hB (f x) hx).2.2.2.2.2.1 ⟨x,rfl⟩
    exact ⟨i,hi.1,hi.2.trans (by norm_num : (1:ℝ)/2 < 1)⟩
  · intro i x hx hi
    apply (oxCoeff_iff D _ _).mpr
    apply RelativeCurve.germ_of_mdiff
    filter_upwards [(preOpen hf.continuous B').isOpen.eventually_mem hx,
      i.val.mid_open.eventually_mem hi] with y hy hy'
    exact m.localValue_hol v hf i y hy' (hB (f y) hy).2.2.2.2.1
  intro i j x hx hi hj
  obtain ⟨_,_,_,hsolve,_,hcov,hK⟩ := hB (f x) hx
  exact m.overlaps_on_total v hsolve hcov hK x rfl i j hi hj

include m in
/-- Local division by a fiber basis at the level of actual cohomology
classes of a neighborhood, before passing to sheafification. -/
theorem divide (family : SmoothProjectiveCurves f) (hs : s ∈ V)
    (hb : Function.Bijective (frame k hk q s)) :
    ∃ (B : Opens S) (c : I → S → ℂ) (r : Code (oxCoeff D X) (preOpen hf.continuous B)),
      s ∈ B ∧ B ≤ V ∧
      (∀ t ∈ B, Function.Bijective (frame k hk q t)) ∧
      (∀ i, ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ⊤ (c i) B) ∧
      (∀ x y, r.rep x y = p.rep x y + ∑ i, c i (f y) * (q i).rep x y) ∧
      clQ (unrestricted (oxCoeff D X) (preOpen hf.continuous B) 0) = clQ r := by
  obtain ⟨B,v,h₁,h₂,h₃,hc,hcover,hu⟩ := m.near k hk hf family hs hb
  have hi : preOpen hf.continuous B ≤ preOpen hf.continuous V := fun _ hx => h₂ hx
  let c := m.coefficient v
  let a := fun i => c i ∘ f
  have ha : ∀ x ∈ preOpen hf.continuous B, ∀ i, a i ∈ oxCoeff D X x := by
    intro x hx i
    exact (oxSections_iff D (preOpen hf.continuous B) (a i)).mpr
      ((hc i).comp hf.contMDiffOn (fun _ h => h)) x hx
  let r := mixCode (trim hi p) (fun i => trim hi (q i)) a ha
  refine ⟨B,c,r,h₁,h₂,h₃,hc,?_,?_⟩
  · intro x y
    exact mix_apply (p.rep x) (fun i => (q i).rep x) a y
  have hp : Represents (trim hi p) (fun i : m.A => i.val.mid) m.a :=
    fun i x hx hx' => m.lhs i x (hi hx) hx'.1
  have hq : ∀ j, Represents (trim hi (q j)) (fun i : m.A => i.val.mid) (m.b j) :=
    fun j i x hx hx' => m.rhs j i x (hi hx) hx'.1
  exact (hp.mixCode hq a ha).null_of_splits ox_stable (fun i => i.val.mid_open) hcover hu

end MovingData
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
