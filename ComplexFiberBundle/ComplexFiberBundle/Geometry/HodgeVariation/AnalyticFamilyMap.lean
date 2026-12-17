import ComplexFiberBundle.Geometry.HodgeVariation.SmoothQuotientAtlas

/-! Maps on geometric quotients defined by holomorphic families. -/

noncomputable section

open Set

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

variable {Y Z : Type*}

/-- Continuity for the quotient topology, pullback of its local holomorphic
functions with auxiliary parameters, and preservation of its analytic plots. -/
def QuotientHol (r : Plots Y) (s : Plots Z) (f : Y → Z) : Prop :=
  (∀ V, PlotOpen s V → PlotOpen r (f ⁻¹' V)) ∧
  (∀ (P : Parameter) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] (u : P.Pts → Z → Option F),
    Invariant s P u → Invariant r P (fun t x => u t (f x))) ∧
  ∀ (P : Parameter) (q : P.Pts → Y), Saturated r P q →
    Saturated s P (fun t => f (q t))

variable {r : Plots Y} {s : Plots Z}

theorem quotientHol_of_families (f : Y → Z)
    (h : ∀ P q, r P q → s P (fun t => f (q t))) :
    QuotientHol r s f := by
  refine ⟨?_,?_,?_⟩
  · intro V hv P q hq
    exact hv P _ (h P q hq)
  · intro P F _ _ _ u hu Q k hk q hq
    exact hu Q k hk _ (h Q q hq)
  · intro P q hq
    exact hq.mapWith (fun _ => f) (fun D _ _ d hd => h D d hd)

/-- An equivalence preserving classifying families in both directions
preserves the regular locus, including points without a chosen lift. -/
theorem regularEquiv (e : Y ≃ Z)
    (h : ∀ P q, r P q → s P (fun t => e (q t)))
    (h' : ∀ P q, s P q → r P (fun t => e.symm (q t))) (y : Y) :
    RegularPoint (Saturated r) y ↔ RegularPoint (Saturated s) (e y) := by
  have hf := (quotientHol_of_families e h).2.2
  have hg := (quotientHol_of_families e.symm h').2.2
  refine ⟨RegularPoint.transfer e hf hg,?_⟩
  intro hy
  simpa only [e.symm_apply_apply] using RegularPoint.transfer e.symm hg hf hy

/-- On regular coordinate domains, the descended map is holomorphic
in the ordinary local chart criterion. -/
theorem quotientHol_chart (hs : ParamStable s) (f : Y → Z) (hf : QuotientHol r s f)
    {P : Parameter} {q : P.Pts → Y} (hq : ChartPlot r P q)
    (hreg : ∀ t, RegularPoint (Saturated s) (f (q t))) :
    ChartPlot s P (fun t => f (q t)) :=
  ChartPlot.of_saturated hs (hf.2.2 P q hq.saturated) hreg

/-- Restriction uses the analytic structure induced from each ambient
space. The subsets need not themselves be open in those spaces. -/
theorem saturated_induced {f : Y → Z}
    (hf : ∀ (P : Parameter) (q : P.Pts → Y), Saturated r P q →
      Saturated s P (fun t => f (q t)))
    {A : Y → Prop} {B : Z → Prop} (hm : ∀ y, A y → B (f y))
    (P : Parameter) (q : P.Pts → Subtype A)
    (hq : inducedPlots (Saturated r) (fun y : Subtype A => y.val) P q) :
    inducedPlots (Saturated s) (fun z : Subtype B => z.val) P
      (fun t => ⟨f (q t).val,hm _ (q t).property⟩) :=
  hf P (fun t => (q t).val) hq

theorem QuotientHol.induced {f : Y → Z} (hf : QuotientHol r s f)
    {A : Y → Prop} {B : Z → Prop} (hm : ∀ y, A y → B (f y)) :
    QuotientHol (inducedPlots (Saturated r) (fun y : Subtype A => y.val))
      (inducedPlots (Saturated s) (fun z : Subtype B => z.val))
      (fun y => ⟨f y.val,hm _ y.property⟩) :=
  quotientHol_of_families _ (saturated_induced hf.2.2 hm)

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end

noncomputable section
open Set Filter
open scoped Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

universe u v w
variable {Δ : Type u} {A : Δ → Type v} {B : Δ → Type w}

/-- Holomorphic families on the disjoint union. Each parameter point has
an open neighborhood on which the type is constant and the representative
of that component is a plot. -/
def sumPlots (r : ∀ d, Plots (A d)) : Plots (Σ d, A d) := fun P q =>
  ∀ x : P.Pts, ∃ W : Set P.Pts, ∃ hW : IsOpen W, x ∈ W ∧
    ∃ d : Δ, ∃ a : (paramPart P W hW).Pts → A d, r d _ a ∧
      ∀ t, q (pin P W hW t) = ⟨d,a t⟩

namespace sumPlots
variable {r : ∀ d, Plots (A d)} {s : ∀ d, Plots (B d)}

theorem map (F : ∀ d, A d → B d)
    (h : ∀ d P q, r d P q → s d P (fun t => F d (q t)))
    {P : Parameter} {q : P.Pts → Σ d, A d} (hq : sumPlots r P q) :
    sumPlots s P (fun t => Sigma.map id F (q t)) := by
  intro x
  obtain ⟨W,hW,hx,d,a,ha,he⟩ := hq x
  refine ⟨W,hW,hx,d,fun t => F d (a t),h d _ a ha,fun t => ?_⟩
  exact congrArg (Sigma.map id F) (he t)

/-- The two directions act on the same type label, also when the
component spaces have different universes. -/
theorem equiv (F : ∀ d, A d ≃ B d)
    (h : ∀ d P q, r d P q → s d P (fun t => F d (q t)))
    (h' : ∀ d P q, s d P q → r d P (fun t => (F d).symm (q t))) :
    (∀ P q, sumPlots r P q → sumPlots s P (fun t => Equiv.sigmaCongrRight F (q t))) ∧
    (∀ P q, sumPlots s P q → sumPlots r P (fun t => (Equiv.sigmaCongrRight F).symm (q t))) :=
  ⟨fun _ _ hq => map (fun d => F d) h hq,fun _ _ hq => map (fun d => (F d).symm) h' hq⟩

private theorem inside (P : Parameter) (W : Set P.Pts) (hW : IsOpen W)
    (t : (paramPart P W hW).Pts) : pin P W hW t ∈ W := by
  obtain ⟨x,hx,he⟩ := t.property
  rwa [show pin P W hW t = x from Subtype.ext he.symm]

private theorem inclusion (P : Parameter) (W : Set P.Pts) (hW : IsOpen W) :
    ParamHol (paramPart P W hW) P (pin P W hW) := by
  constructor
  · have h : Continuous (fun z : (paramPart P W hW).Pts => z.val) := continuous_subtype_val
    exact h.subtype_mk (fun z => (pin P W hW z).property)
  · intro x
    exact ⟨id,Eventually.of_forall (fun _ => differentiableAt_id),Eventually.of_forall fun _ => rfl⟩

theorem stable (hr : ∀ d, ParamStable (r d)) : ParamStable (sumPlots r) := by
  intro P Q q k hq hk x
  obtain ⟨W,hW,hx,d,a,ha,he⟩ := hq (k x)
  let V := k ⁻¹' W
  have hV : IsOpen V := hW.preimage hk.1
  let j := pin Q V hV
  let b : (paramPart Q V hV).Pts → (paramPart P W hW).Pts :=
    fun t => ⟨(k (j t)).val,k (j t),inside Q V hV t,rfl⟩
  have hp : ParamHol (paramPart Q V hV) P (fun t => k (j t)) :=
    ParamHol.comp hk (inclusion Q V hV)
  have hb : ParamHol (paramPart Q V hV) (paramPart P W hW) b :=
    ⟨(continuous_subtype_val.comp hp.1).subtype_mk (fun t => (b t).property),hp.2⟩
  exact ⟨V,hV,hx,d,fun t => a (b t),hr d _ _ _ _ ha hb,fun t => he (b t)⟩

theorem mk {d : Δ} (hr : ParamStable (r d)) {P : Parameter} {a : P.Pts → A d}
    (ha : r d P a) : sumPlots r P (fun t => ⟨d,a t⟩) := by
  intro x
  exact ⟨univ,isOpen_univ,mem_univ _,d,_,hr _ _ _ _ ha (inclusion P _ isOpen_univ),fun _ => rfl⟩

theorem mk_iff (hr : ∀ d, ParamStable (r d)) {d : Δ} (hl : Descent.Local (r d))
    (P : Parameter) (a : P.Pts → A d) :
    sumPlots r P (fun t => ⟨d,a t⟩) ↔ r d P a := by
  refine ⟨fun h => hl P a ?_,mk (hr d)⟩
  intro Q k hk x
  obtain ⟨W,hW,hx,i,b,hb,he⟩ := stable hr P Q _ k h hk x
  let p : (paramPart Q W hW).Pts := ⟨x.val,x,hx,rfl⟩
  have hd : d = i := congrArg Sigma.fst (he p)
  subst i
  refine ⟨W,hW,hx,?_⟩
  have heq : (fun t => a (k (pin Q W hW t))) = b := by
    funext t
    exact Sigma.mk.inj_iff.mp (he t) |>.2 |> eq_of_heq
  rw [heq]
  exact hb

private theorem open_pin (P : Parameter) (W : Set P.Pts) (hW : IsOpen W) :
    IsOpenMap (pin P W hW) := by
  intro B hB
  obtain ⟨O,hO,he⟩ := isOpen_induced_iff.mp hB
  have hi : pin P W hW '' B = W ∩ (fun x : P.Pts => x.val) ⁻¹' O := by
    rw [← he]
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨inside P W hW t,ht⟩
    · intro hx
      exact ⟨⟨x.val,x,hx.1,rfl⟩,hx.2,rfl⟩
  rw [hi]
  exact hW.inter (hO.preimage (show Continuous (fun x : P.Pts => x.val) from
    continuous_subtype_val))

theorem open_iff (hr : ∀ d, ParamStable (r d)) (V : Set (Σ d, A d)) :
    PlotOpen (sumPlots r) V ↔ ∀ d, PlotOpen (r d) (Sigma.mk d ⁻¹' V) := by
  constructor
  · exact fun h d P q hq => h P _ (mk (hr d) hq)
  intro h P q hq
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨W,hW,hxW,d,a,ha,he⟩ := hq x
  let p : (paramPart P W hW).Pts := ⟨x.val,x,hxW,rfl⟩
  have ho := open_pin P W hW _ (h d _ a ha)
  apply mem_of_superset (ho.mem_nhds (show x ∈ pin P W hW '' (a ⁻¹' (Sigma.mk d ⁻¹' V))
      from ⟨p,show Sigma.mk d (a p) ∈ V by rw [← he p]; exact hx,rfl⟩))
  rintro _ ⟨t,ht,rfl⟩
  change q (pin P W hW t) ∈ V
  rw [he t]
  exact ht

theorem component_open (d : Δ) : PlotOpen (sumPlots r) {z | z.1 = d} := by
  intro P q hq
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨W,hW,hxW,i,a,_,he⟩ := hq x
  let p : (paramPart P W hW).Pts := ⟨x.val,x,hxW,rfl⟩
  have hid : i = d := (congrArg Sigma.fst (he p)).symm.trans hx
  refine mem_of_superset (hW.mem_nhds hxW) ?_
  intro y hy
  let t : (paramPart P W hW).Pts := ⟨y.val,y,hy,rfl⟩
  exact (congrArg Sigma.fst (he t)).trans hid

theorem restrict (hr : ∀ d, ParamStable (r d)) {d : Δ} (hl : Descent.Local (r d))
    {P : Parameter} {q : P.Pts → Σ i, A i} (hq : sumPlots r P q)
    (W : Set P.Pts) (hW : IsOpen W) (a : (paramPart P W hW).Pts → A d)
    (he : ∀ t, q (pin P W hW t) = ⟨d,a t⟩) :
    r d (paramPart P W hW) a := by
  apply (mk_iff hr hl _ a).mp
  rw [← funext he]
  exact stable hr _ _ q _ hq (inclusion P W hW)

end sumPlots
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end
