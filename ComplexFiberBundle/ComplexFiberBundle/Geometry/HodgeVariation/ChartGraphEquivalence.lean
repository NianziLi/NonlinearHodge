import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonGraphPlots

noncomputable section
open Set Filter
open scoped Topology Classical ContDiff
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X Y U B : Type*} [TopologicalSpace U] [TopologicalSpace B]
    {r : Plots X} {s : Plots Y} {M : ComplexBase U} {N : ComplexBase B}
    {p : X → U} {q : Y → B} {φ : U → B} {H : X → Y} {G : Y → U → X}

/-- No regularity of the forward map across the fibers is assumed. -/
theorem comparison_equiv (hp : ChartFibration r p M) (hq : ChartFibration s q N)
    (hφ : ComplexBase.Hol M N φ)
    (e : X ≃ {z : Y × U // q z.1 = φ z.2}) (he : ∀ z, (e z).val.2 = p z)
    (hH : VerticalRead r s p (fun z => (e z).val.1))
    (hG : ∀ (T : Parameter) (b : T.Pts → {z : Y × U // q z.1 = φ z.2}),
      Saturated s T (fun t => (b t).val.1) → M.plots T (fun t => (b t).val.2) →
      Saturated r T (e.symm ∘ b))
    {T : Parameter} {a : T.Pts → X} (ha : Saturated r T a) :
    Saturated s T (fun t => (e (a t)).val.1) := by
  by_cases ht : Nonempty T.Pts
  · obtain ⟨t⟩ := ht
    let G (b : Y) (u : U) := if h : q b = φ u then e.symm ⟨(b,u),h⟩ else a t
    have hv (z : X) : q (e z).val.1 = φ (p z) := by
      rw [← he]; exact (e z).property
    have hi : PairInverse p q φ (fun z => (e z).val.1) G := by
      refine ⟨hv,?_,?_⟩
      · intro z
        rw [show G (e z).val.1 (p z) = e.symm ⟨((e z).val.1,p z),hv z⟩
          from dite_eq_left (hv z)]
        exact e.symm_apply_eq.mpr (Subtype.ext (Prod.ext rfl (he z).symm))
      · intro b u h
        have hg : e (G b u) = ⟨(b,u),h⟩ := by
          rw [show G b u = e.symm ⟨(b,u),h⟩ from dite_eq_left h,e.apply_symm_apply]
        rw [← he,hg]; exact ⟨rfl,rfl⟩
    apply comparison_plots hp hq hφ hi hH _ ha
    intro D b u hb hu hbu
    let g := fun z => (⟨(b z,u z),hbu z⟩ : {z : Y × U // q z.1 = φ z.2})
    rw [show (fun z => G (b z) (u z)) = e.symm ∘ g from funext fun z => dite_eq_left (hbu z)]
    exact hG D g hb hu
  · intro D k _ F _ _ _ f _ z
    exact (ht ⟨k z⟩).elim

theorem stable_subplots (r : Plots X) (i : Y → X) :
    ParamStable (inducedPlots (Saturated r) i) :=
  fun D T a k ha hk => Descent.stable r D T (i ∘ a) k ha hk

theorem saturate_subplots (r : Plots X) (i : Y → X) {D : Parameter} {a : D.Pts → Y} :
    Saturated (inducedPlots (Saturated r) i) D a ↔ Saturated r D (i ∘ a) := by
  refine ⟨?_,Descent.family_map (stable_subplots r i) D a⟩
  intro h T k hk F _ _ _ u hu
  exact h T k hk F (fun z y => u z (i y)) (fun R f hf b hb =>
    (show Saturated r R (i ∘ b) from hb) R id (ParamHol.ident R) F
      (fun z x => u (f z) x) (fun D j hj q hq => hu D (f ∘ j)
        (by have h := ParamHol.comp hf hj; exact h) q hq))

theorem regular_subplots (r : Plots X) {i : Y → X} (hi : Function.Injective i)
    (ho : PlotOpen r (range i)) (z : Y) (hz : RegularPoint (Saturated r) (i z)) :
    ∃ C : GeometricChart (inducedPlots (Saturated r) i), z ∈ range C.c := by
  apply (geometricChart_iff_regular (stable_subplots r i) z).mpr
  have hw : PlotOpen (Saturated r) (range i) := fun _ _ h => saturated_preimage_open ho h
  let e := Equiv.ofInjective i hi
  have h := RegularPoint.restrict hw (e z) hz
  have h' : RegularPoint (inducedPlots (Saturated r) i) (e.symm (e z)) := by
    refine RegularPoint.transfer e.symm ?_ ?_ h
    · intro T a ha
      have he : i ∘ (fun z => e.symm (a z)) = fun z => (a z).val :=
        funext fun z => congrArg Subtype.val (e.apply_symm_apply (a z))
      change Saturated r T (i ∘ _)
      rwa [he]
    · exact fun _ _ h => h
  rwa [show Saturated (inducedPlots (Saturated r) i) = inducedPlots (Saturated r) i from
    funext fun _ => funext fun _ => propext (saturate_subplots r i),← e.symm_apply_apply z]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
end
