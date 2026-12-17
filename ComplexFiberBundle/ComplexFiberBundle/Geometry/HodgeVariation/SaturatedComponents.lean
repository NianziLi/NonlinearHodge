import ComplexFiberBundle.Geometry.HodgeVariation.AnalyticFamilyMap

noncomputable section
open Set Filter
open scoped Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

private theorem part_param_hol (P : Parameter) (W : Set P.Pts) (hW : IsOpen W) :
    ParamHol (paramPart P W hW) P (pin P W hW) := by
  constructor
  · have h : Continuous (fun z : (paramPart P W hW).Pts => z.val) := continuous_subtype_val
    exact h.subtype_mk (fun z => (pin P W hW z).property)
  · intro x
    exact ⟨id,Eventually.of_forall (fun _ => differentiableAt_id),Eventually.of_forall fun _ => rfl⟩

/-- The tests by local invariant sections glue on open covers, including
after a change of auxiliary parameters. -/
theorem Saturated.locality {M : Type*} (r : Plots M) : Descent.Local (Saturated r) := by
  intro P q h Q k hk F nF sF dF u hu x v hx
  obtain ⟨W,hW,hxW,hs⟩ := h Q k hk x
  let E := paramPart Q W hW
  let j := pin Q W hW
  let p : E.Pts := ⟨x.val,x,hxW,rfl⟩
  have hj : ParamHol E Q j := part_param_hol Q W hW
  have hh : Invariant r E (fun t y => u (j t) y) := by
    intro D l hl d hd
    exact hu D (fun t => j (l t)) (ParamHol.comp hj hl) d hd
  obtain ⟨g,hg,eg⟩ := hs E id (ParamHol.ident E) F (fun t y => u (j t) y) hh p v hx
  refine ⟨g,hg,?_⟩
  obtain ⟨U,hu',ho,hp⟩ := _root_.mem_nhds_iff.mp eg
  obtain ⟨B,hB,hU⟩ := isOpen_induced_iff.mp ho
  have hxB : x.val ∈ B := by
    change p ∈ (fun z : E.Pts => z.val) ⁻¹' B
    rwa [hU]
  filter_upwards [hW.mem_nhds hxW,continuous_subtype_val.continuousAt
    (hB.mem_nhds hxB)] with t ht ht'
  let y : E.Pts := ⟨t.val,t,ht,rfl⟩
  have hy : y ∈ U := by
    rw [← hU]
    exact ht'
  exact hu' hy

variable {Δ : Type*} {A : Δ → Type*} {r : Plots (Σ d, A d)}

private def componentValue (d : Δ) (z : {z : Σ i, A i // z.1 = d}) : A d :=
  (z.property : z.val.1 = d) ▸ z.val.2

private theorem componentValue_mk (d : Δ) (z : {z : Σ i, A i // z.1 = d}) :
    Sigma.mk d (componentValue d z) = z.val := by
  rcases z with ⟨⟨i,a⟩,h⟩
  change i = d at h
  subst i
  rfl

/-- Saturation commutes with decomposition into open components.
No point or constant family is required in any component. -/
theorem saturated_components (h : ParamStable r) (o : ∀ d, PlotOpen r {z | z.1 = d}) :
    Saturated r = sumPlots (fun d => Saturated (inducedPlots r (Sigma.mk d))) := by
  funext P q
  apply propext
  constructor
  · intro hq x
    let d := (q x).1
    let V : Set (Σ i, A i) := {z | z.1 = d}
    let W := q ⁻¹' V
    have hW : IsOpen W := saturated_preimage_open (o d) hq
    let j := pin P W hW
    have hm (t : (paramPart P W hW).Pts) : q (j t) ∈ V := by
      obtain ⟨y,hy,he⟩ := t.property
      rwa [show j t = y from Subtype.ext he.symm]
    have hs := Saturated.restrict h (o d)
      (Descent.stable r P _ q j hq (part_param_hol P W hW)) hm
    let f := componentValue (A := A) d
    refine ⟨W,hW,show (q x).1 = d from rfl,d,fun t => f ⟨q (j t),hm t⟩,?_,
      fun t => (componentValue_mk d ⟨q (j t),hm t⟩).symm⟩
    apply hs.mapWith (fun _ => f)
    intro D k _ z hz
    change r D (fun t => Sigma.mk d (componentValue d (z t)))
    simp only [componentValue_mk]
    exact hz
  · intro hq
    apply Saturated.locality r P q
    intro Q k hk x
    obtain ⟨W,hW,hx,d,a,ha,he⟩ :=
      sumPlots.stable (fun d => Descent.stable (inducedPlots r (Sigma.mk d))) P Q q k hq hk x
    refine ⟨W,hW,hx,?_⟩
    rw [funext he]
    exact ha.mapWith (fun _ => Sigma.mk d) (fun _ _ _ _ hz => hz)

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end
