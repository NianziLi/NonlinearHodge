import ComplexFiberBundle.Geometry.HodgeVariation.AnalyticParameters

noncomputable section
open Set Filter
open scoped Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

variable {P Q : Parameter} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- On an open parameter region it suffices to differentiate local
representatives at their own centers. All those representatives agree
locally with the same total function obtained by filling undefined values
with zero. -/
theorem partialHol_of_center_derivatives (hP : IsOpen P.region)
    {a : P.Pts → Option V}
    (ha : ∀ (x : P.Pts) (c : V), a x = some c →
      ∃ f : Coord P.dim → V, DifferentiableAt ℂ f x.val ∧
        ∀ᶠ y in 𝓝 x, a y = some (f y.val)) :
    PartialHol P a := by
  classical
  let g := fun z : Coord P.dim =>
    if hz : z ∈ P.region then (a ⟨z,hz⟩).getD 0 else 0
  have eq (x : P.Pts) (c : V) (hx : a x = some c) : g x.val = c := by
    simp [g,x.property,hx]
  have lift (x : P.Pts) (p : Coord P.dim → Prop)
      (hp : ∀ᶠ y in 𝓝 x, p y.val) : ∀ᶠ z in 𝓝 x.val, p z := by
    rw [← nhdsWithin_eq_nhds.mpr (hP.mem_nhds x.property),← map_nhds_subtype_val x]
    exact eventually_map.mpr hp
  have hg (x : P.Pts) (c : V) (hx : a x = some c) : DifferentiableAt ℂ g x.val := by
    obtain ⟨f,df,he⟩ := ha x c hx
    apply df.congr_of_eventuallyEq
    exact lift x (fun z => g z = f z) (he.mono fun y hy => eq y _ hy)
  intro x c hx
  obtain ⟨f,_,he⟩ := ha x c hx
  refine ⟨g,lift x (fun z => DifferentiableAt ℂ g z) ?_,?_⟩
  · exact he.mono fun y hy => hg y _ hy
  · filter_upwards [he] with y hy
    exact hy.trans (congrArg some (eq y _ hy).symm)

/-- The same ambient witness pulls back through a parameter map.
The source parameter region can be singular. -/
theorem PartialHol.precomp {a : P.Pts → Option V} (ha : PartialHol P a)
    {k : Q.Pts → P.Pts} (hk : ParamHol Q P k) :
    PartialHol Q (fun y => a (k y)) := by
  intro x c hx
  obtain ⟨f,df,he⟩ := ha (k x) c hx
  obtain ⟨l,dl,el⟩ := hk.2 x
  have ht : ∀ᶠ z in 𝓝 (l x.val), DifferentiableAt ℂ f z := by
    rw [el.self_of_nhds]
    exact df
  refine ⟨f ∘ l,?_,?_⟩
  · filter_upwards [dl,dl.self_of_nhds.continuousAt.eventually ht] with y dy hy
    exact hy.comp y dy
  · have hc : ContinuousAt k x := hk.1.continuousAt
    filter_upwards [el,hc.eventually he] with y hy hy'
    simpa only [Function.comp_apply,hy] using hy'

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end
