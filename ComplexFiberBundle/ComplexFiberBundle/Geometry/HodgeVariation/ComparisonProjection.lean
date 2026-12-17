import ComplexFiberBundle.Geometry.HodgeVariation.HodgeComparisonAssembly

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison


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

private theorem pin_near {P : Parameter} (W : Set P.Pts) (hW : IsOpen W) {x : P.Pts}
    (hx : x ∈ W) {R : P.Pts → Prop}
    (h : ∀ᶠ t in 𝓝 (⟨x.val,x,hx,rfl⟩ : (paramPart P W hW).Pts), R (pin P W hW t)) :
    ∀ᶠ t in 𝓝 x, R t := by
  obtain ⟨U,hu,ho,hp⟩ := _root_.mem_nhds_iff.mp h
  obtain ⟨B,hB,hU⟩ := isOpen_induced_iff.mp ho
  have hxB : x.val ∈ B := by
    change (⟨x.val,x,hx,rfl⟩ : (paramPart P W hW).Pts) ∈
      (fun z : (paramPart P W hW).Pts => z.val) ⁻¹' B
    rwa [hU]
  filter_upwards [hW.mem_nhds hx,continuous_subtype_val.continuousAt
    (hB.mem_nhds hxB)] with t ht ht'
  let y : (paramPart P W hW).Pts := ⟨t.val,t,ht,rfl⟩
  have hy : y ∈ U := by rw [← hU];exact ht'
  exact hu hy

private theorem base_sum {B Δ : Type*} [TopologicalSpace B]
    (A : ComplexBase B) {M : Δ → Type*} {r : ∀ d, Plots (M d)}
    (p : (Σ d, M d) → B)
    (h : ∀ d P a, r d P a → A.plots P (fun t => p ⟨d,a t⟩))
    {P : Parameter} {q : P.Pts → Σ d, M d} (hq : sumPlots r P q) :
    A.plots P (fun t => p (q t)) := by
  constructor
  · refine continuous_iff_continuousAt.mpr ?_
    intro x
    obtain ⟨W,hW,hx,d,a,ha,he⟩ := hq x
    have hb : A.plots (paramPart P W hW) (fun t => p (q (pin P W hW t))) := by
      simp_rw [he]
      exact h d _ a ha
    apply tendsto_def.mpr
    intro U hU
    apply pin_near W hW hx (R := fun t => p (q t) ∈ U)
    exact (hb.1.continuousAt (x := ⟨x.val,x,hx,rfl⟩)).eventually (eventually_mem_set.mpr hU)
  · intro x i hi
    obtain ⟨W,hW,hx,d,a,ha,he⟩ := hq x
    have hb : A.plots (paramPart P W hW) (fun t => p (q (pin P W hW t))) := by
      simp_rw [he]
      exact h d _ a ha
    obtain ⟨g,hg,eg⟩ := hb.2 ⟨x.val,x,hx,rfl⟩ i hi
    exact ⟨g,hg,pin_near W hW hx (R := fun t => g t.val = A.c i (p (q t))) eg⟩

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}

open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {E Z ι η Δ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {V : Δ → S → Type*} [∀ a s, TopologicalSpace (V a s)]
    (J : ∀ a s, Atlas (V a s) E (CurveFiber f s) G ι)
    (K : Charts G Z η) (k : η)
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)


/-- The projection is holomorphic in every relative Dolbeault
coordinate. It is computed on classifying families, descended to
each quotient, and then across all the open type components. -/
theorem dol_projection (C : GeometricChart (relPlots J K k genus A)) :
    BasePlot A C.D (fun t => (C.c t).2.1) := by
  rw [← Common.plots_eq]
  apply base_sat
  apply C.saturated.mapWith (fun _ z => z.2.1)
  intro P _ _ q hq
  apply base_sum (Common.base A) (fun z : Marked.Total J (curves A genus) K k => z.2.1) _ hq
  intro a D b hb
  apply base_sat
  have ht : Saturated (families (ℂ × Z) (J a) (curves A genus) K k (Common.base A))
      D (fun t => inclusion (ℂ × Z) (J a) (curves A genus) K k (b t)) := hb
  exact ht.mapWith (fun _ z => z.1) (fun _ _ _ _ h => h.1)


end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
