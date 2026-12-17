import ComplexFiberBundle.Geometry.HodgeVariation.AnalyticParameters

/-!
Smooth charts of a reduced geometric quotient. The chart conditions
refer only to the original families and their invariant sections.
The comparison with saturated plots and the differentiability of
transitions are consequences of these conditions.
-/
noncomputable section

open Set Filter
open scoped Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {M : Type*} {r : Plots M}

/-- A coordinate domain parametrizing an open part of the quotient.
Both the topology and descent of sections are tested on the families. -/
structure GeometricChart (r : Plots M) where
  D : Parameter
  c : D.Pts → M
  openD : IsOpen D.region
  inj : Function.Injective c
  open_iff : ∀ W : Set D.Pts, PlotOpen r (c '' W) ↔ IsOpen W
  read : ∀ (Q : Parameter) (a : Q.Pts → D.Pts),
    r Q (fun t => c (a t)) → ParamHol Q D a
  descend : ∀ (P : Parameter) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
      [FiniteDimensional ℂ F] (u : P.Pts → M → Option F), Invariant r P u →
      ∀ (Q : Parameter) (k : Q.Pts → P.Pts), ParamHol Q P k →
        ∀ a : Q.Pts → D.Pts, ParamHol Q D a →
          PartialHol Q (fun t => u (k t) (c (a t)))

namespace GeometricChart

variable (C : GeometricChart r)

def Agrees : Prop :=
  ∀ (P : Parameter) (a : P.Pts → C.D.Pts),
    ParamHol P C.D a ↔ Saturated r P (fun t => C.c (a t))

theorem open_range : PlotOpen r (range C.c) := by
  simpa only [image_univ] using (C.open_iff univ).mpr isOpen_univ

theorem saturated : Saturated r C.D C.c := by
  intro Q k hk F nF sF dF u hu
  exact C.descend Q F u hu Q id (ParamHol.ident Q) k hk

theorem agrees (hr : ParamStable r) : C.Agrees := by
  intro P a
  exact ⟨Descent.stable r C.D P C.c a C.saturated,
    coordinates_of_saturated hr C.inj C.open_range C.read a⟩

theorem regular (hr : ParamStable r) {z : M} (hz : z ∈ range C.c) :
    RegularPoint (Saturated r) z :=
  ⟨C.D,C.c,C.openD,C.inj,hz,fun _ _ hq => saturated_preimage_open C.open_range hq,
    C.agrees hr⟩

end GeometricChart

theorem geometricChart_iff_regular (hr : ParamStable r) (z : M) :
    (∃ C : GeometricChart r, z ∈ range C.c) ↔ RegularPoint (Saturated r) z := by
  constructor
  · rintro ⟨C,hz⟩
    exact C.regular hr hz
  · rintro ⟨D,c,hD,hc,hz,ho,hm⟩
    have hp : Saturated r D c := (hm D id).mp (ParamHol.ident D)
    have ho' : PlotOpen r (range c) :=
      fun P q hq => ho P q (Descent.family_map hr P q hq)
    have hi : ∀ (Q : Parameter) (a : Q.Pts → D.Pts),
        r Q (fun t => c (a t)) → ParamHol Q D a :=
      fun Q a h => (hm Q a).mpr (Descent.family_map hr Q _ h)
    refine ⟨⟨D,c,hD,hc,coordinate_open_iff hr hc ho' hi hp,hi,?_⟩,hz⟩
    intro P F nF sF dF u hu Q k hk a ha
    refine hp Q a ha F (fun t y => u (k t) y) ?_
    intro E j hj q hq
    exact hu E (fun t => k (j t)) (ParamHol.comp hk hj) q hq

namespace GeometricChart
private theorem pin_inside (P : Parameter) (W : Set P.Pts) (hW : IsOpen W)
    (t : (paramPart P W hW).Pts) : pin P W hW t ∈ W := by
  obtain ⟨x,hx,he⟩ := t.property
  rwa [show pin P W hW t = x from Subtype.ext he.symm]

private theorem pin_param (P : Parameter) (W : Set P.Pts) (hW : IsOpen W) :
    ParamHol (paramPart P W hW) P (pin P W hW) := by
  constructor
  · have h : Continuous (fun z : (paramPart P W hW).Pts => z.val) := continuous_subtype_val
    exact h.subtype_mk (fun z => (pin P W hW z).property)
  · intro x
    exact ⟨id,Eventually.of_forall (fun _ => differentiableAt_id),Eventually.of_forall fun _ => rfl⟩

variable (C : GeometricChart r)

/-- Parameter values in the chart are holomorphic on the entire open
inverse image of the chart. -/
theorem inverse_on_plot (hr : ParamStable r) {P : Parameter} {q : P.Pts → M}
    (hq : Saturated r P q) :
    let W := q ⁻¹' range C.c
    let hW := saturated_preimage_open C.open_range hq
    ∃ a : (paramPart P W hW).Pts → C.D.Pts,
      ParamHol (paramPart P W hW) C.D a ∧ ∀ t, C.c (a t) = q (pin P W hW t) := by
  intro W hW
  have h : ∀ t : (paramPart P W hW).Pts, ∃ p : C.D.Pts, C.c p = q (pin P W hW t) :=
    fun t => pin_inside P W hW t
  choose a ha using h
  refine ⟨a,(C.agrees hr _ a).mpr ?_,ha⟩
  rw [funext ha]
  exact Descent.stable r _ _ _ _ hq (pin_param P W hW)

variable (B : GeometricChart r)

/-- The overlap is expressed in the ambient vector space of C. -/
def overlap : Set (Coord C.D.dim) := Subtype.val '' (C.c ⁻¹' range B.c)

theorem open_overlap : IsOpen (C.overlap B) :=
  C.openD.isOpenMap_subtype_val _ (saturated_preimage_open B.open_range C.saturated)

/-- The coordinate change is defined by its inverse-chart identity on
the overlap. Values away from the overlap have no geometric meaning. -/
def transition (x : Coord C.D.dim) : Coord B.D.dim := by
  classical
  exact if h : ∃ y : B.D.Pts, ∃ a : C.D.Pts, a.val = x ∧ C.c a = B.c y
    then (Classical.choose h).val else 0

theorem transition_apply (x : C.D.Pts) (y : B.D.Pts) (h : C.c x = B.c y) :
    C.transition B x.val = y.val := by
  classical
  have hex : ∃ t : B.D.Pts, ∃ a : C.D.Pts, a.val = x.val ∧ C.c a = B.c t :=
    ⟨y,x,rfl,h⟩
  rw [transition,dite_eq_left hex]
  obtain ⟨a,ha,he⟩ := Classical.choose_spec hex
  have eq : a = x := Subtype.ext ha
  rw [eq] at he
  exact congrArg Subtype.val (B.inj (he.symm.trans h))

theorem transition_mem {x : Coord C.D.dim} (hx : x ∈ C.overlap B) :
    C.transition B x ∈ B.overlap C := by
  obtain ⟨a,⟨b,hb⟩,rfl⟩ := hx
  exact ⟨b,⟨a,hb.symm⟩,(C.transition_apply B a b hb.symm).symm⟩

theorem transition_inv {x : Coord C.D.dim} (hx : x ∈ C.overlap B) :
    B.transition C (C.transition B x) = x := by
  obtain ⟨a,⟨b,hb⟩,rfl⟩ := hx
  rw [C.transition_apply B a b hb.symm,B.transition_apply C b a hb]

theorem transition_cocycle (A : GeometricChart r) {x : Coord C.D.dim}
    (hB : x ∈ C.overlap B) (hA : x ∈ C.overlap A) :
    B.transition A (C.transition B x) = C.transition A x := by
  obtain ⟨a,⟨b,hb⟩,rfl⟩ := hB
  obtain ⟨p,⟨v,hv⟩,hp⟩ := hA
  have eq : p = a := Subtype.ext hp
  subst p
  rw [C.transition_apply B a b hb.symm,B.transition_apply A b v (hb.trans hv.symm),
    C.transition_apply A a v hv.symm]

/-- Holomorphy in the ordinary complex Fréchet sense, at each point
of the open overlap of the two charts. -/
theorem differentiableAt_transition (hr : ParamStable r)
    {x : Coord C.D.dim} (hx : x ∈ C.overlap B) :
    DifferentiableAt ℂ (C.transition B) x := by
  let W := C.c ⁻¹' range B.c
  have hW : IsOpen W := saturated_preimage_open B.open_range C.saturated
  let P := paramPart C.D W hW
  let p : P.Pts := ⟨x,hx⟩
  obtain ⟨a,ha,he⟩ := B.inverse_on_plot hr C.saturated
  obtain ⟨g,hg,eg⟩ := ha.2 p
  apply hg.self_of_nhds.congr_of_eventuallyEq
  obtain ⟨U,hu,ho,hp⟩ := _root_.mem_nhds_iff.mp eg
  have hmem : x ∈ Subtype.val '' U := ⟨p,hp,rfl⟩
  filter_upwards [((C.open_overlap B).isOpenMap_subtype_val U ho).mem_nhds hmem]
    with t ht
  obtain ⟨v,hv,rfl⟩ := ht
  exact (C.transition_apply B (pin C.D W hW v) (a v) (he v).symm).trans (hu hv).symm

end GeometricChart

/-- Local chart criterion for maps to the smooth part. This definition
only quantifies over geometric charts and holomorphic coordinate maps. -/
def ChartPlot (r : Plots M) : Plots M := fun P q =>
  ∀ x : P.Pts, ∃ (W : Set P.Pts) (hW : IsOpen W), x ∈ W ∧
    ∃ (C : GeometricChart r) (a : (paramPart P W hW).Pts → C.D.Pts),
      ParamHol (paramPart P W hW) C.D a ∧ ∀ t, C.c (a t) = q (pin P W hW t)

namespace ChartPlot

open GeometricChart

variable {P : Parameter} {q : P.Pts → M}

theorem regular (hq : ChartPlot r P q) (hr : ParamStable r) (x : P.Pts) :
    RegularPoint (Saturated r) (q x) := by
  obtain ⟨W,hW,hx,C,a,_,he⟩ := hq x
  let p : (paramPart P W hW).Pts := ⟨x.val,x,hx,rfl⟩
  exact C.regular hr ⟨a p,he p⟩

/-- Pull the local chart back along a parameter map without assuming
there is one chart valid on the entire parameter space. -/
theorem precomp (hq : ChartPlot r P q) {Q : Parameter}
    {k : Q.Pts → P.Pts} (hk : ParamHol Q P k) : ChartPlot r Q (fun t => q (k t)) := by
  intro x
  obtain ⟨W,hW,hx,C,a,ha,he⟩ := hq (k x)
  let V := k ⁻¹' W
  have hV : IsOpen V := hW.preimage hk.1
  let j := pin Q V hV
  let b : (paramPart Q V hV).Pts → (paramPart P W hW).Pts :=
    fun t => ⟨(k (j t)).val,k (j t),pin_inside Q V hV t,rfl⟩
  have hp : ParamHol (paramPart Q V hV) P (fun t => k (j t)) :=
    ParamHol.comp hk (pin_param Q V hV)
  have hb : ParamHol (paramPart Q V hV) (paramPart P W hW) b :=
    ⟨(continuous_subtype_val.comp hp.1).subtype_mk (fun t => (b t).property),hp.2⟩
  exact ⟨V,hV,hx,C,fun t => a (b t),ParamHol.comp ha hb,fun t => he (b t)⟩

/-- Locality for the chart criterion follows from descent of invariant
sections, including tests with auxiliary parameters. -/
theorem saturated (hq : ChartPlot r P q) : Saturated r P q := by
  intro Q k hk F nF sF dF u hu x v hx
  obtain ⟨W,hW,hxW,C,a,ha,he⟩ := hq.precomp hk x
  let E := paramPart Q W hW
  let j := pin Q W hW
  let p : E.Pts := ⟨x.val,x,hxW,rfl⟩
  have h : PartialHol E (fun t => u (j t) (q (k (j t)))) := by
    have eq : (fun t : E.Pts => u (j t) (q (k (j t)))) = fun t => u (j t) (C.c (a t)) :=
      funext fun t => congrArg (u (j t)) (he t).symm
    rw [eq]
    exact C.descend Q F u hu E j (pin_param Q W hW) a ha
  obtain ⟨g,hg,eg⟩ := h p v hx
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

theorem of_saturated (hr : ParamStable r) (hq : Saturated r P q)
    (h : ∀ x, RegularPoint (Saturated r) (q x)) : ChartPlot r P q := by
  intro x
  obtain ⟨C,hx⟩ := (geometricChart_iff_regular hr (q x)).mpr (h x)
  exact ⟨q ⁻¹' range C.c,saturated_preimage_open C.open_range hq,hx,C,C.inverse_on_plot hr hq⟩

/-- Any chart works, regardless of which charts first witnessed the
plot criterion. Its coordinate map is uniquely determined there. -/
theorem in_chart (hq : ChartPlot r P q) (hr : ParamStable r) (C : GeometricChart r) :
    ∃ hW : IsOpen (q ⁻¹' range C.c),
      ∃! a : (paramPart P (q ⁻¹' range C.c) hW).Pts → C.D.Pts,
        ParamHol (paramPart P (q ⁻¹' range C.c) hW) C.D a ∧
          ∀ t, C.c (a t) = q (pin P (q ⁻¹' range C.c) hW t) := by
  obtain ⟨a,ha,he⟩ := C.inverse_on_plot hr hq.saturated
  refine ⟨saturated_preimage_open C.open_range hq.saturated,a,⟨ha,he⟩,?_⟩
  intro b hb
  exact funext fun t => C.inj ((hb.2 t).trans (he t).symm)

end ChartPlot

theorem chartPlot_iff (hr : ParamStable r) (P : Parameter) (q : P.Pts → M) :
    ChartPlot r P q ↔ Saturated r P q ∧ ∀ t, RegularPoint (Saturated r) (q t) :=
  ⟨fun h => ⟨h.saturated,h.regular hr⟩,fun h => ChartPlot.of_saturated hr h.1 h.2⟩

theorem chartPlot_iff_saturated (hr : ParamStable r) (P : Parameter) (q : P.Pts → M)
    (h : ∀ t, RegularPoint (Saturated r) (q t)) : ChartPlot r P q ↔ Saturated r P q :=
  ⟨fun hq => hq.saturated,fun hq => ChartPlot.of_saturated hr hq h⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
