import ComplexFiberBundle.Geometry.HodgeVariation.RadialCurveTrivialization

/-
Complex parameter domains and the analytic quotient convention used for
flat bundles in Nonlinear harmonic bundles, before Lemma 6.31.
A partial scalar function has an open domain of definition. Testing such
functions with auxiliary complex parameters allows descent to a coarse
moduli space without requiring a universal bundle on that space.
-/

noncomputable section

open Set Filter
open scoped Topology
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

abbrev Coord (n : ℕ) := Fin n → ℂ

/-- A reduced complex analytic parameter space in local coordinates.
The zero equations allow singular parameter spaces as well as polydiscs. -/
def AnalyticLocus {n : ℕ} (U : Set (Coord n)) : Prop :=
  ∀ x ∈ U, ∃ V : Set (Coord n), IsOpen V ∧ x ∈ V ∧
    ∃ (m : ℕ) (g : Coord n → Coord m), DifferentiableOn ℂ g V ∧
      ∀ z ∈ V, z ∈ U ↔ g z = 0

theorem AnalyticLocus.part {n : ℕ} {U : Set (Coord n)} (hu : AnalyticLocus U)
    (W : Set ↥U) (hw : IsOpen W) : AnalyticLocus (Subtype.val '' W) := by
  obtain ⟨O,hO,he⟩ := isOpen_induced_iff.mp hw
  rw [← he]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨V,hV,hxV,m,g,hg,h⟩ := hu x.val x.property
  refine ⟨O ∩ V,hO.inter hV,⟨hx,hxV⟩,m,g,hg.mono (fun _ a => a.2),?_⟩
  intro z hz
  rw [← h z hz.2]
  constructor
  · rintro ⟨y,_,rfl⟩
    exact y.property
  · intro hzu
    exact ⟨⟨z,hzu⟩,hz.1,rfl⟩

structure Parameter where
  dim : ℕ
  region : Set (Coord dim)
  region_analytic : AnalyticLocus region

def Parameter.affine (n : ℕ) : Parameter where
  dim := n
  region := Set.univ
  region_analytic := by
    intro x _
    refine ⟨Set.univ,isOpen_univ,Set.mem_univ x,1,fun _ => 0,by fun_prop,?_⟩
    intro z _
    exact ⟨fun _ => rfl,fun _ => Set.mem_univ z⟩

abbrev Parameter.Pts (P : Parameter) := ↥P.region

def ParamAt (P : Parameter) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : P.Pts → E) (x : P.Pts) : Prop :=
  ∃ g : Coord P.dim → E, (∀ᶠ z in 𝓝 x.val, DifferentiableAt ℂ g z) ∧
    ∀ᶠ z in 𝓝 x, g z.val = u z

def ParamHol (P Q : Parameter) (k : P.Pts → Q.Pts) : Prop :=
  Continuous k ∧ ∀ x, ParamAt P (fun z => (k z).val) x

theorem ParamHol.ident (P : Parameter) : ParamHol P P id := by
  refine ⟨continuous_id, ?_⟩
  intro x
  exact ⟨fun z => z,Filter.Eventually.of_forall (fun _ => by fun_prop),
    Filter.Eventually.of_forall (fun _ => rfl)⟩

theorem ParamAt.precomp {P Q : Parameter} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {k : P.Pts → Q.Pts} {u : Q.Pts → E} (hk : ParamHol P Q k)
    (x : P.Pts) (hu : ParamAt Q u (k x)) :
    ParamAt P (fun z => u (k z)) x := by
  obtain ⟨g,hg,eg⟩ := hu
  obtain ⟨l,hl,el⟩ := hk.2 x
  have hg' : ∀ᶠ z in 𝓝 (l x.val), DifferentiableAt ℂ g z := by
    rw [el.self_of_nhds]
    exact hg
  have h : ∀ᶠ z in 𝓝 x.val, DifferentiableAt ℂ (g ∘ l) z := by
    filter_upwards [hl,hl.self_of_nhds.continuousAt.eventually hg'] with z hz hz'
    exact hz'.comp z hz
  refine ⟨g ∘ l,h,?_⟩
  have hc : ContinuousAt k x := hk.1.continuousAt
  exact (el.and (hc.eventually eg)).mono (fun z h => (congrArg g h.1).trans h.2)

theorem ParamHol.comp {P Q R : Parameter} {k : P.Pts → Q.Pts}
    {l : Q.Pts → R.Pts} (hl : ParamHol Q R l) (hk : ParamHol P Q k) :
    ParamHol P R (fun z => l (k z)) :=
  ⟨hl.1.comp hk.1, fun x => ParamAt.precomp hk x (hl.2 (k x))⟩

abbrev Plots (Y : Type*) := (P : Parameter) → (P.Pts → Y) → Prop

def ParamStable {Y : Type*} (p : Plots Y) : Prop :=
  ∀ (P Q : Parameter) (q : P.Pts → Y) (k : Q.Pts → P.Pts),
    p P q → ParamHol Q P k → p Q (fun x => q (k x))

def inducedPlots {Y Z : Type*} (p : Plots Y) (i : Z → Y) : Plots Z :=
  fun P q => p P (fun t => i (q t))

def PlotOpen {Y : Type*} (p : Plots Y) (V : Set Y) : Prop :=
  ∀ (P : Parameter) (q : P.Pts → Y), p P q → IsOpen (q ⁻¹' V)

/-- A section on an open subspace of a reduced analytic locus is locally
represented by a holomorphic function in the ambient coordinates. -/
def PartialHol (P : Parameter) {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (a : P.Pts → Option F) : Prop :=
  ∀ (x : P.Pts) (c : F), a x = some c →
    ∃ g : Coord P.dim → F, (∀ᶠ z in 𝓝 x.val, DifferentiableAt ℂ g z) ∧
      ∀ᶠ y in 𝓝 x, a y = some (g y.val)

def Invariant {Y : Type*} (r : Plots Y) (P : Parameter)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (u : P.Pts → Y → Option F) : Prop :=
  ∀ (Q : Parameter) (k : Q.Pts → P.Pts), ParamHol Q P k →
    ∀ q : Q.Pts → Y, r Q q → PartialHol Q (fun t => u (k t) (q t))

/-- Holomorphic parameters of the quotient, tested by all local invariant
scalar functions, including functions with auxiliary parameters. -/
def Saturated {Y : Type*} (r : Plots Y) : Plots Y := fun P q =>
  ∀ (Q : Parameter) (k : Q.Pts → P.Pts), ParamHol Q P k →
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F],
      ∀ u : Q.Pts → Y → Option F, Invariant r Q u →
        PartialHol Q (fun t => u t (q (k t)))

theorem Saturated.mapWith {Y Z : Type*} {r : Plots Y} {s : Plots Z}
    {P : Parameter} {q : P.Pts → Y} (hq : Saturated r P q)
    (m : P.Pts → Y → Z)
    (hm : ∀ (D : Parameter) (k : D.Pts → P.Pts), ParamHol D P k →
      ∀ d : D.Pts → Y, r D d → s D (fun x => m (k x) (d x))) :
    Saturated s P (fun t => m t (q t)) := by
  intro Q k hk F nF sF dF u hu
  refine hq Q k hk F (fun t y => u t (m (k t) y)) ?_
  intro D j hj d hd
  exact hu D j hj (fun x => m (k (j x)) (d x))
    (hm D (fun x => k (j x)) (ParamHol.comp hk hj) d hd)

def paramPart (P : Parameter) (W : Set P.Pts) (hW : IsOpen W) : Parameter where
  dim := P.dim
  region := Subtype.val '' W
  region_analytic := P.region_analytic.part W hW

def pin (P : Parameter) (W : Set P.Pts) (hW : IsOpen W)
    (z : (paramPart P W hW).Pts) : P.Pts := by
  refine ⟨z.val, ?_⟩
  obtain ⟨x,_,hx⟩ := z.property
  rw [← hx]
  exact x.property

private theorem pin_mem (P : Parameter) (W : Set P.Pts) (hW : IsOpen W)
    (z : (paramPart P W hW).Pts) : pin P W hW z ∈ W := by
  obtain ⟨x,hx,he⟩ := z.property
  have h : pin P W hW z = x := Subtype.ext he.symm
  rw [h]
  exact hx

private theorem pin_hol (P : Parameter) (W : Set P.Pts) (hW : IsOpen W) :
    ParamHol (paramPart P W hW) P (pin P W hW) := by
  constructor
  · have h : Continuous (fun z : (paramPart P W hW).Pts => z.val) :=
      continuous_subtype_val
    exact h.subtype_mk (fun z => (pin P W hW z).property)
  · intro x
    exact ⟨fun z => z,Filter.Eventually.of_forall (fun _ => by fun_prop),
      Filter.Eventually.of_forall (fun _ => rfl)⟩

private theorem pin_open (P : Parameter) (W : Set P.Pts) (hW : IsOpen W) :
    IsOpenMap (pin P W hW) := by
  intro B hB
  obtain ⟨O,hO,he⟩ := isOpen_induced_iff.mp hB
  have hi : pin P W hW '' B = W ∩ (fun x : P.Pts => x.val) ⁻¹' O := by
    rw [← he]
    apply Set.ext
    intro x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨pin_mem P W hW t,ht⟩
    · intro hx
      exact ⟨⟨x.val,x,hx.1,rfl⟩,hx.2,rfl⟩
  rw [hi]
  exact hW.inter (hO.preimage (show Continuous (fun x : P.Pts => x.val) from
    continuous_subtype_val))

private theorem extend_partial (P : Parameter) (W : Set P.Pts) (hW : IsOpen W)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (a : P.Pts → Option F) (hd : ∀ x c, a x = some c → x ∈ W)
    (ha : PartialHol (paramPart P W hW) (fun t => a (pin P W hW t))) :
    PartialHol P a := by
  intro x c hx
  let y : (paramPart P W hW).Pts := ⟨x.val,x,hd x c hx,rfl⟩
  obtain ⟨g,hg,he⟩ := ha y c hx
  refine ⟨g,hg,?_⟩
  have hm : {t : (paramPart P W hW).Pts |
      a (pin P W hW t) = some (g t.val)} ∈ 𝓝 y := he
  obtain ⟨B,hB,ho,hy⟩ := mem_nhds_iff.mp hm
  have hxB : x ∈ pin P W hW '' B := ⟨y,hy,rfl⟩
  refine ((pin_open P W hW B ho).eventually_mem hxB).mono ?_
  rintro z ⟨t,ht,hte⟩
  rw [← hte]
  exact hB ht

/-- Restricting an analytic parameter to an open part of a quotient is
legitimate even when it has no lift to a single family of objects. -/
theorem Saturated.restrict {Y : Type*} {r : Plots Y} {V : Set Y}
    {P : Parameter} {q : P.Pts → Y} (hs : ParamStable r) (ho : PlotOpen r V)
    (hq : Saturated r P q) (hv : ∀ t, q t ∈ V) :
    Saturated (inducedPlots r (fun z : ↥V => z.val)) P (fun t => ⟨q t,hv t⟩) := by
  classical
  intro Q k hk F nF sF dF u hu
  let H : Q.Pts → Y → Option F := fun t y =>
    if h : y ∈ V then u t ⟨y,h⟩ else none
  have hH : Invariant r Q H := by
    intro D j hj d hd
    let W : Set D.Pts := d ⁻¹' V
    have hw : IsOpen W := ho D d hd
    let E := paramPart D W hw
    let i := pin D W hw
    have hi : ParamHol E D i := pin_hol D W hw
    have hm : ∀ t : E.Pts, d (i t) ∈ V := pin_mem D W hw
    refine extend_partial D W hw (fun t => H (j t) (d t)) ?_ ?_
    · intro z b hz
      by_contra hn
      have hn' : d z ∉ V := hn
      have he : H (j z) (d z) = none := by simp only [H,dite_eq_right hn']
      rw [he] at hz
      cases hz
    · have he : (fun t : E.Pts => H (j (i t)) (d (i t))) =
          (fun t : E.Pts => u (j (i t)) ⟨d (i t),hm t⟩) := by
        funext t
        simp only [H,dite_eq_left (hm t)]
      change PartialHol E (fun t => H (j (i t)) (d (i t)))
      rw [he]
      exact hu E (fun t => j (i t)) (ParamHol.comp hj hi)
        (fun t => ⟨d (i t),hm t⟩) (hs D E d i hd hi)
  have h := hq Q k hk F H hH
  have he : (fun t => H t (q (k t))) = (fun t => u t ⟨q (k t),hv (k t)⟩) := by
    funext t
    simp only [H,dite_eq_left (hv (k t))]
  rw [he] at h
  exact h

/-- An analytic manifold point has an open complex coordinate chart.
The last condition expresses holomorphy in both coordinate directions. -/
def RegularPoint {Y : Type*} (p : Plots Y) (y : Y) : Prop :=
  ∃ (D : Parameter) (c : D.Pts → Y), IsOpen D.region ∧
    Function.Injective c ∧ y ∈ Set.range c ∧
    PlotOpen p (Set.range c) ∧ ∀ (P : Parameter) (k : P.Pts → D.Pts),
      ParamHol P D k ↔ p P (fun t => c (k t))

theorem RegularPoint.restrict {Y : Type*} {p : Plots Y} {V : Set Y}
    (ho : PlotOpen p V) (x : ↥V) (hx : RegularPoint p x.val) :
    RegularPoint (inducedPlots p (fun z : ↥V => z.val)) x := by
  obtain ⟨D,c,hD,hc,hx',hop,hm⟩ := hx
  have pc : p D c := (hm D id).mp (ParamHol.ident D)
  let W : Set D.Pts := c ⁻¹' V
  have hw : IsOpen W := ho D c pc
  let E := paramPart D W hw
  let i := pin D W hw
  let d : E.Pts → ↥V := fun z => ⟨c (i z),pin_mem D W hw z⟩
  have mem (z : ↥V) : z ∈ Set.range d ↔ z.val ∈ Set.range c := by
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨i t,congrArg Subtype.val ht⟩
    · rintro ⟨t,ht⟩
      have ht' : t ∈ W := by
        change c t ∈ V
        rw [ht]
        exact z.property
      exact ⟨(⟨t.val,t,ht',rfl⟩ : E.Pts),Subtype.ext ht⟩
  refine ⟨E,d,hD.isOpenMap_subtype_val W hw,?_,(mem x).mpr hx',?_,?_⟩
  · intro a b h
    have h' : i a = i b := hc (congrArg Subtype.val h)
    have hval := congrArg (fun t : D.Pts => t.val) h'
    exact Subtype.ext hval
  · intro P q hq
    have he : q ⁻¹' Set.range d = (fun t => (q t).val) ⁻¹' Set.range c :=
      Set.ext (fun t => mem (q t))
    rw [he]
    exact hop P (fun t => (q t).val) hq
  · intro P k
    change ParamHol P E k ↔ p P (fun t => c (i (k t)))
    constructor
    · intro hk
      exact (hm P (fun t => i (k t))).mp (ParamHol.comp (pin_hol D W hw) hk)
    · intro hk
      have hh := (hm P (fun t => i (k t))).mpr hk
      have hv : Continuous (fun z : D.Pts => z.val) := continuous_subtype_val
      have hv' : Continuous (fun t : P.Pts => (k t).val) := hv.comp hh.1
      exact ⟨hv'.subtype_mk (fun t => (k t).property),hh.2⟩

theorem RegularPoint.of_open {Y : Type*} {p : Plots Y} {V : Set Y}
    (hs : ParamStable p) (ho : PlotOpen p V) (x : ↥V)
    (hx : RegularPoint (inducedPlots p (fun z : ↥V => z.val)) x) :
    RegularPoint p x.val := by
  obtain ⟨D,c,hD,hc,⟨a,ha⟩,hop,hm⟩ := hx
  refine ⟨D,fun t => (c t).val,hD,?_,⟨a,congrArg Subtype.val ha⟩,?_,hm⟩
  · intro z w h
    exact hc (Subtype.ext h)
  · intro P q hq
    let W : Set P.Pts := q ⁻¹' V
    have hw : IsOpen W := ho P q hq
    let E := paramPart P W hw
    let i := pin P W hw
    let d : E.Pts → ↥V := fun t => ⟨q (i t),pin_mem P W hw t⟩
    have hd : inducedPlots p (fun z : ↥V => z.val) E d :=
      hs P E q i hq (pin_hol P W hw)
    have he : q ⁻¹' Set.range (fun t => (c t).val) = i '' (d ⁻¹' Set.range c) := by
      apply Set.ext
      intro t
      constructor
      · rintro ⟨b,hb⟩
        have ht : t ∈ W := by
          change q t ∈ V
          rw [← hb]
          exact (c b).property
        let z : E.Pts := ⟨t.val,t,ht,rfl⟩
        exact ⟨z,⟨b,Subtype.ext hb⟩,rfl⟩
      · rintro ⟨z,hz,hzt⟩
        obtain ⟨b,hb⟩ := hz
        rw [← hzt]
        exact ⟨b,congrArg Subtype.val hb⟩
    rw [he]
    exact pin_open P W hw _ (hop E d hd)

theorem RegularPoint.transfer {Y Z : Type*} {p : Plots Y} {r : Plots Z}
    (e : Y ≃ Z)
    (he : ∀ (P : Parameter) (q : P.Pts → Y), p P q → r P (fun t => e (q t)))
    (hi : ∀ (P : Parameter) (q : P.Pts → Z), r P q → p P (fun t => e.symm (q t)))
    {y : Y} (h : RegularPoint p y) : RegularPoint r (e y) := by
  obtain ⟨D,c,hD,hc,⟨a,ha⟩,ho,hm⟩ := h
  refine ⟨D,fun t => e (c t),hD,e.injective.comp hc,⟨a,congrArg e ha⟩,?_,?_⟩
  · intro P q hq
    have hset : q ⁻¹' Set.range (fun t => e (c t)) =
        (fun t => e.symm (q t)) ⁻¹' Set.range c := by
      apply Set.ext
      intro t
      change (∃ z, e (c z) = q t) ↔ ∃ z, c z = e.symm (q t)
      constructor
      · rintro ⟨z,hz⟩
        exact ⟨z,(e.symm_apply_apply (c z)).symm.trans (congrArg e.symm hz)⟩
      · rintro ⟨z,hz⟩
        exact ⟨z,(congrArg e hz).trans (e.apply_symm_apply (q t))⟩
    rw [hset]
    exact ho P _ (hi P q hq)
  · intro P k
    constructor
    · intro hk
      exact he P _ ((hm P k).mp hk)
    · intro hk
      apply (hm P k).mpr
      simpa only [e.symm_apply_apply] using hi P (fun t => e (c (k t))) hk

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] {f : X → S}

def BasePlot (A : SmoothProjectiveCurves f) : Plots S := fun P b =>
  Continuous b ∧ ∀ (x : P.Pts) (s : S), b x ∈ (A.localChart s).e.source →
    ParamAt P (fun t => (A.localChart s).e (b t)) x

theorem BasePlot.const (A : SmoothProjectiveCurves f) (P : Parameter) (s : S) :
    BasePlot A P (fun _ => s) := by
  refine ⟨continuous_const,?_⟩
  intro x t _
  exact ⟨fun _ => (A.localChart t).e s,
    Filter.Eventually.of_forall (fun _ => by fun_prop),
    Filter.Eventually.of_forall (fun _ => rfl)⟩

theorem BasePlot.precomp {A : SmoothProjectiveCurves f} {P Q : Parameter}
    {b : Q.Pts → S} {k : P.Pts → Q.Pts} (hb : BasePlot A Q b) (hk : ParamHol P Q k) :
    BasePlot A P (fun z => b (k z)) :=
  ⟨hb.1.comp hk.1,fun x s hs => ParamAt.precomp hk x (hb.2 (k x) s hs)⟩

def BaseMap (A : SmoothProjectiveCurves f) (V W : Set S) (c : ↥V → ↥W) : Prop :=
  ∀ (P : Parameter) (b : P.Pts → ↥V), BasePlot A P (fun t => (b t).val) →
    BasePlot A P (fun t => (c (b t)).val)

private def slide {n : ℕ} (e : OpenPartialHomeomorph S (Base n))
    (v : Base n) (z : S) : S := e.symm (e z + v)

private def patch {n : ℕ} (e : OpenPartialHomeomorph S (Base n))
    (v : Base n) (U : Set S) : Set S :=
  {z | z ∈ U ∧ e z + v ∈ e.target ∧ slide e v z ∈ U}

private theorem slide_open {n : ℕ} (e : OpenPartialHomeomorph S (Base n))
    (v : Base n) {U : Set S} (hu : IsOpen U) (hs : U ⊆ e.source) :
    IsOpen (patch e v U) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hc : ContinuousAt (fun _ : S => v) z := continuous_const.continuousAt
  have ha : ContinuousAt (fun t => e t + v) z := (e.continuousAt (hs hz.1)).add hc
  have hb : ContinuousAt (slide e v) z :=
    Filter.Tendsto.comp (e.symm.continuousAt hz.2.1) ha
  filter_upwards [hu.mem_nhds hz.1,ha.eventually (e.open_target.eventually_mem hz.2.1),
    hb.eventually (hu.eventually_mem hz.2.2)] with t ht ht' ht''
  exact ⟨ht,ht',ht''⟩

private theorem slide_back {n : ℕ} (e : OpenPartialHomeomorph S (Base n))
    (v : Base n) {U : Set S} (hs : U ⊆ e.source) {z : S} (hz : z ∈ patch e v U) :
    slide e v z ∈ patch e (-v) U ∧ slide e (-v) (slide e v z) = z := by
  have hk : e (slide e v z) + -v = e z := by
    change e (e.symm (e z + v)) + -v = e z
    rw [e.right_inv hz.2.1,add_assoc,add_neg_cancel,add_zero]
  have ht : slide e (-v) (slide e v z) = z := by
    change e.symm (e (slide e v z) + -v) = z
    rw [hk,e.left_inv (hs hz.1)]
  refine ⟨⟨hz.2.2,?_,?_⟩,ht⟩
  · rw [hk]
    exact e.map_source (hs hz.1)
  · rw [ht]
    exact hz.1

private theorem slide_hol (A : SmoothProjectiveCurves f) (s : S)
    (v : Base (A.baseDimension s)) {P : Parameter} {b : P.Pts → S}
    (hb : BasePlot A P b)
    (ha : ∀ x, b x ∈ (A.localChart s).e.source ∧
      (A.localChart s).e (b x) + v ∈ (A.localChart s).e.target) :
    BasePlot A P (fun x => slide (A.localChart s).e v (b x)) := by
  let e := (A.localChart s).e
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro x
    have hc : ContinuousAt (fun _ : P.Pts => v) x := continuous_const.continuousAt
    have h1 : ContinuousAt (fun t => e (b t)) x :=
      (e.continuousAt (ha x).1).comp hb.1.continuousAt
    have h2 : ContinuousAt (fun t => e (b t) + v) x := h1.add hc
    exact Filter.Tendsto.comp (e.symm.continuousAt (ha x).2) h2
  · intro x t hx
    let w := e (b x) + v
    let a := (A.localChart t).e
    have hw : w ∈ e.target := (ha x).2
    have hz : e.symm w ∈ a.source := hx
    have hmem : {z | z ∈ e.target ∧ e.symm z ∈ a.source} ∈ 𝓝 w := by
      filter_upwards [e.open_target.mem_nhds hw,
        (e.symm.continuousAt hw).eventually (a.open_source.eventually_mem hz)] with z h h'
      exact ⟨h,h'⟩
    have hd : ∀ᶠ z in 𝓝 w, DifferentiableAt ℂ (fun q => a (e.symm q)) z := by
      filter_upwards [hmem] with z h
      refine ((A.compatible s t).1 z h).differentiableAt ?_
      filter_upwards [e.open_target.mem_nhds h.1,
        (e.symm.continuousAt h.1).eventually (a.open_source.eventually_mem h.2)] with q hq hq'
      exact ⟨hq,hq'⟩
    obtain ⟨g,hg,he⟩ := hb.2 x s (ha x).1
    have hg' : ∀ᶠ z in 𝓝 x.val, DifferentiableAt ℂ (fun q => g q + v) z := by
      filter_upwards [hg] with z h
      exact h.add (show DifferentiableAt ℂ (fun _ : Coord P.dim => v) z from by fun_prop)
    have ht : Tendsto (fun z => g z + v) (𝓝 x.val) (𝓝 w) := by
      have ee : w = g x.val + v :=
        (congrArg (fun q => q + v) he.self_of_nhds).symm
      rw [ee]
      exact hg'.self_of_nhds.continuousAt
    refine ⟨(fun z => a (e.symm z)) ∘ (fun z => g z + v),?_,?_⟩
    · filter_upwards [hg',ht.eventually hd] with z hz1 hz2
      exact hz2.comp z hz1
    · exact he.mono (fun z h => congrArg (fun q => a (e.symm (q + v))) h)

/-- Small coordinate translations allow comparison of manifold points
in distinct fibers inside the same marked neighborhood. -/
theorem translatedPatches (A : SmoothProjectiveCurves f) (s : S) {U : Set S}
    (hu : IsOpen U) (hs : U ⊆ (A.localChart s).e.source) (x y : ↥U) :
    ∃ V W : Set S, IsOpen V ∧ V ⊆ U ∧ IsOpen W ∧ W ⊆ U ∧
      ∃ hx : x.val ∈ V, ∃ c : ↥V ≃ ↥W, (c ⟨x.val,hx⟩).val = y.val ∧
        BaseMap A V W c ∧ BaseMap A W V c.symm := by
  let e := (A.localChart s).e
  let v := e y.val - e x.val
  let V := patch e v U
  let W := patch e (-v) U
  have he : e x.val + v = e y.val := by
    dsimp only [v]
    rw [add_comm,sub_add_cancel]
  have he' : slide e v x.val = y.val := by
    change e.symm (e x.val + v) = y.val
    rw [he,e.left_inv (hs y.property)]
  have hx : x.val ∈ V := by
    refine ⟨x.property,?_,?_⟩
    · rw [he]
      exact e.map_source (hs y.property)
    · rw [he']
      exact y.property
  have hb (z : ↥W) : slide e (-v) z.val ∈ V ∧
      slide e v (slide e (-v) z.val) = z.val := by
    have h := slide_back e (-v) hs z.property
    rw [neg_neg] at h
    exact h
  let c : ↥V ≃ ↥W := {
    toFun := fun z => ⟨slide e v z.val,(slide_back e v hs z.property).1⟩
    invFun := fun z => ⟨slide e (-v) z.val,(hb z).1⟩
    left_inv := fun z => Subtype.ext (slide_back e v hs z.property).2
    right_inv := fun z => Subtype.ext (hb z).2 }
  refine ⟨V,W,slide_open e v hu hs,fun _ h => h.1,
    slide_open e (-v) hu hs,fun _ h => h.1,hx,c,he',?_,?_⟩
  · intro P b h
    exact slide_hol A s v h (fun z => ⟨hs (b z).property.1,(b z).property.2.1⟩)
  · intro P b h
    exact slide_hol A s (-v) h (fun z => ⟨hs (b z).property.1,(b z).property.2.1⟩)

/-- The topology detected by classifying families is unchanged by
passing to maps detected by invariant holomorphic functions. The partial
zero function on an open set detects its domain of definition. -/
theorem saturated_preimage_open {Y : Type*} {r : Plots Y} {V : Set Y}
    (ho : PlotOpen r V) {P : Parameter} {q : P.Pts → Y} (hq : Saturated r P q) :
    IsOpen (q ⁻¹' V) := by
  classical
  let u : P.Pts → Y → Option ℂ := fun _ y => if y ∈ V then some 0 else none
  have hu : Invariant r P u := by
    intro Q k _ d hd x c hx
    have hm : d x ∈ V := by
      by_contra hn
      simp only [u,ite_eq_right hn] at hx
      cases hx
    refine ⟨fun _ => 0,Filter.Eventually.of_forall (fun _ => by fun_prop),?_⟩
    filter_upwards [(ho Q d hd).eventually_mem (show x ∈ d ⁻¹' V from hm)] with y hy
    exact ite_eq_left (show d y ∈ V from hy)
  have hp := hq P id (ParamHol.ident P) ℂ u hu
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hm : q x ∈ V := hx
  obtain ⟨g,_,he⟩ := hp x 0 (by simp only [u,id_eq,ite_eq_left hm])
  filter_upwards [he] with y hy
  change q y ∈ V
  by_contra hn
  simp only [u,id_eq,ite_eq_right hn] at hy
  cases hy

/-- Local descent of a section supported on a coordinate neighborhood.
Restriction of a classifying family to the inverse image of this
neighborhood is the only localization used in the proof. -/
theorem invariant_of_coordinates {Y : Type*} {r : Plots Y}
    (hr : ParamStable r) {D : Parameter} {c : D.Pts → Y}
    (ho : PlotOpen r (Set.range c))
    (hi : ∀ (Q : Parameter) (a : Q.Pts → D.Pts),
      r Q (fun z => c (a z)) → ParamHol Q D a)
    {P : Parameter} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (u : P.Pts → Y → Option F)
    (hs : ∀ t y v, u t y = some v → y ∈ Set.range c)
    (hu : ∀ (Q : Parameter) (k : Q.Pts → P.Pts), ParamHol Q P k →
      ∀ a : Q.Pts → D.Pts, ParamHol Q D a →
        PartialHol Q (fun z => u (k z) (c (a z)))) : Invariant r P u := by
  intro Q k hk q hq
  let W := q ⁻¹' Set.range c
  have hw : IsOpen W := ho Q q hq
  let E := paramPart Q W hw
  let j := pin Q W hw
  have hj : ParamHol E Q j := pin_hol Q W hw
  have ha : ∀ z : E.Pts, ∃ a : D.Pts, c a = q (j z) := pin_mem Q W hw
  choose a ea using ha
  have hpa : ParamHol E D a := by
    apply hi
    rw [show (fun z => c (a z)) = (fun z => q (j z)) from funext ea]
    exact hr Q E q j hq hj
  refine extend_partial Q W hw (fun t => u (k t) (q t))
    (fun t v h => hs (k t) (q t) v h) ?_
  change PartialHol E (fun z => u (k (j z)) (q (j z)))
  have he : (fun z => u (k (j z)) (q (j z))) =
      (fun z => u (k (j z)) (c (a z))) := by
    funext z
    rw [ea z]
  rw [he]
  exact hu E (fun z => k (j z)) (ParamHol.comp hk hj) a hpa

/-- Inverse coordinate functions descend from the families to the
coarse analytic space. This also proves continuity of the inverse. -/
theorem coordinates_of_saturated {Y : Type*} {r : Plots Y}
    (hr : ParamStable r) {D : Parameter} {c : D.Pts → Y}
    (hc : Function.Injective c) (ho : PlotOpen r (Set.range c))
    (hi : ∀ (Q : Parameter) (a : Q.Pts → D.Pts),
      r Q (fun z => c (a z)) → ParamHol Q D a)
    {P : Parameter} (k : P.Pts → D.Pts)
    (hq : Saturated r P (fun t => c (k t))) : ParamHol P D k := by
  classical
  let b : Y → Option (Coord D.dim) := fun y =>
    if h : y ∈ Set.range c then some (Classical.choose h).val else none
  have hb (t : D.Pts) : b (c t) = some t.val := by
    have hm : c t ∈ Set.range c := ⟨t,rfl⟩
    have he : Classical.choose hm = t := hc (Classical.choose_spec hm)
    simp only [b,dite_eq_left hm,he]
  have hu : Invariant r P (fun _ y => b y) := by
    refine invariant_of_coordinates hr ho hi (fun _ : P.Pts => b) ?_ ?_
    · intro t y v h
      by_contra hn
      simp only [b,dite_eq_right hn] at h
      cases h
    · intro Q j _ a ha x v _
      obtain ⟨g,hg,eg⟩ := ha.2 x
      refine ⟨g,hg,?_⟩
      filter_upwards [eg] with z hz
      rw [hb,← hz]
  have ht := hq P id (ParamHol.ident P) (Coord D.dim) (fun _ y => b y) hu
  have hd (x : P.Pts) : ParamAt P (fun z => (k z).val) x := by
    obtain ⟨g,hg,eg⟩ := ht x (k x).val (hb (k x))
    refine ⟨g,hg,?_⟩
    filter_upwards [eg] with z hz
    change b (c (k z)) = some (g z.val) at hz
    rw [hb] at hz
    exact (Option.some.inj hz).symm
  have hcont : Continuous (fun z : P.Pts => (k z).val) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨g,hg,eg⟩ := hd x
    have h : ContinuousAt (fun z : P.Pts => g z.val) x :=
      hg.self_of_nhds.continuousAt.comp continuous_subtype_val.continuousAt
    exact h.congr eg
  exact ⟨hcont.subtype_mk (fun z => (k z).property),hd⟩

/-- The coordinate topology agrees with the quotient topology on every
open subset of a smooth quotient chart. -/
theorem coordinate_open_iff {Y : Type*} {r : Plots Y}
    (hr : ParamStable r) {D : Parameter} {c : D.Pts → Y}
    (hc : Function.Injective c) (ho : PlotOpen r (Set.range c))
    (hi : ∀ (Q : Parameter) (a : Q.Pts → D.Pts),
      r Q (fun z => c (a z)) → ParamHol Q D a)
    (hd : Saturated r D c) (W : Set D.Pts) :
    PlotOpen r (c '' W) ↔ IsOpen W := by
  constructor
  · intro h
    have hh := saturated_preimage_open h hd
    have he : c ⁻¹' (c '' W) = W := by
      apply Set.ext
      intro z
      constructor
      · rintro ⟨t,ht,he⟩
        exact (hc he) ▸ ht
      · exact fun hz => ⟨z,hz,rfl⟩
    rw [he] at hh
    exact hh
  · intro hW P q hq
    let V := q ⁻¹' Set.range c
    have hv : IsOpen V := ho P q hq
    let E := paramPart P V hv
    let j := pin P V hv
    have h : ∀ z : E.Pts, ∃ a : D.Pts, c a = q (j z) := pin_mem P V hv
    choose a ha using h
    have hpa : ParamHol E D a := by
      apply hi
      rw [show (fun z => c (a z)) = (fun z => q (j z)) from funext ha]
      exact hr P E q j hq (pin_hol P V hv)
    have he : q ⁻¹' (c '' W) = j '' (a ⁻¹' W) := by
      apply Set.ext
      intro t
      constructor
      · rintro ⟨b,hb,eb⟩
        have ht : t ∈ V := ⟨b,eb⟩
        let z : E.Pts := ⟨t.val,t,ht,rfl⟩
        have ez : a z = b := hc ((ha z).trans eb.symm)
        refine ⟨z,?_,rfl⟩
        change a z ∈ W
        rw [ez]
        exact hb
      · rintro ⟨z,hz,rfl⟩
        exact ⟨a z,hz,ha z⟩
    rw [he]
    exact pin_open P V hv _ (hW.preimage hpa.1)

/- The universal property of the reduced analytic geometric quotient.
A rule assigns a partial holomorphic function to every family, compatibly
with arbitrary changes of analytic parameter. The auxiliary parameter is
independent of the parameter of the family. Partial functions encode both
open domains and their structure sheaves. -/
namespace Descent

variable {M N : Type*} {r p : Plots M}

def Constants (r : Plots M) : Prop :=
  ∀ (P : Parameter) (x : M), r P (fun _ => x)

private theorem const_hol (P Q : Parameter) (x : Q.Pts) :
    ParamHol P Q (fun _ => x) := by
  refine ⟨continuous_const,fun _ => ⟨fun _ => x.val,?_,?_⟩⟩
  · exact Filter.Eventually.of_forall (fun _ => by fun_prop)
  · exact Filter.Eventually.of_forall (fun _ => rfl)

structure Rule (r : Plots M) (P : Parameter) (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℂ F] where
  app : ∀ Q : Parameter, (Q.Pts → P.Pts) → (Q.Pts → M) → Q.Pts → Option F
  hol : ∀ Q k q, ParamHol Q P k → r Q q → PartialHol Q (app Q k q)
  natural : ∀ Q k q, ParamHol Q P k → r Q q →
    ∀ (D : Parameter) (j : D.Pts → Q.Pts), ParamHol D Q j →
      ∀ t, app D (fun x => k (j x)) (fun x => q (j x)) t = app Q k q (j t)

/-- Corepresentation of open domains and holomorphic functions on products.
The first map is the classifying map on families, with the set of points
already labelled by isomorphism classes. The second condition is effective
and unique descent of natural operations on those families. -/
def Corepresents (r p : Plots M) : Prop :=
  (∀ P q, r P q → p P q) ∧
  ∀ (P : Parameter) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] (a : Rule r P F),
    ∃! u : P.Pts → M → Option F, Invariant p P u ∧
      ∀ Q k q, ParamHol Q P k → r Q q → ∀ t, u (k t) (q t) = a.app Q k q t

private def pt := Parameter.affine 0
private def origin : pt.Pts := ⟨0,Set.mem_univ _⟩

theorem family_map (hr : ParamStable r) (P : Parameter) (q : P.Pts → M)
    (h : r P q) : Saturated r P q := by
  intro Q k hk F nF sF dF u hu
  exact hu Q id (ParamHol.ident Q) _ (hr P Q q k h hk)

theorem stable (r : Plots M) : ParamStable (Saturated r) := by
  intro P Q q k h hk D j hj F nF sF dF u hu
  exact h D (fun t => k (j t)) (ParamHol.comp hk hj) F u hu

/-- A natural operation is determined pointwise by pullback to points.
Its descent is constructed first as a set function and then proved
holomorphic, including on parameters which have no family lift. -/
theorem effective (hr : ParamStable r) (hc : Constants r) :
    Corepresents r (Saturated r) := by
  refine ⟨family_map hr,?_⟩
  intro P F nF sF dF a
  let u : P.Pts → M → Option F := fun t y =>
    a.app pt (fun _ => t) (fun _ => y) origin
  have he (Q : Parameter) (k : Q.Pts → P.Pts) (q : Q.Pts → M)
      (hk : ParamHol Q P k) (hq : r Q q) (t : Q.Pts) :
      u (k t) (q t) = a.app Q k q t :=
    a.natural Q k q hk hq pt (fun _ => t) (const_hol pt Q t) origin
  have hi : Invariant r P u := by
    intro Q k hk q hq
    rw [funext (he Q k q hk hq)]
    exact a.hol Q k q hk hq
  refine ⟨u,⟨?_,he⟩,?_⟩
  · intro Q k hk q hq
    refine hq Q id (ParamHol.ident Q) F (fun t y => u (k t) y) ?_
    intro D j hj d hd
    exact hi D (fun t => k (j t)) (ParamHol.comp hk hj) d hd
  · intro v hv
    funext t y
    exact hv.2 pt (fun _ => t) (fun _ => y) (const_hol pt P t) (hc pt y) origin

/-- The universal mapping property recovers all invariant sections. -/
theorem sections (hc : Constants r) (h : Corepresents r p) (P : Parameter)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (u : P.Pts → M → Option F) : Invariant p P u ↔ Invariant r P u := by
  constructor
  · exact fun hu Q k hk q hq => hu Q k hk q (h.1 Q q hq)
  · intro hu
    let a : Rule r P F := {
      app := fun _ k q t => u (k t) (q t)
      hol := fun Q k q hk hq => hu Q k hk q hq
      natural := fun _ _ _ _ _ _ _ _ _ => rfl }
    obtain ⟨v,⟨hv,he⟩,_⟩ := h.2 P F a
    have e : v = u := by
      funext t y
      exact he pt (fun _ => t) (fun _ => y) (const_hol pt P t) (hc pt y) origin
    rw [← e]
    exact hv

/-- Locality and the usual atlas by reduced analytic loci. The coordinate
condition is imposed on all parameters landing in the chart. -/
def Local (p : Plots M) : Prop :=
  ∀ P q, (∀ (Q : Parameter) (k : Q.Pts → P.Pts), ParamHol Q P k →
    ∀ x : Q.Pts, ∃ W : Set Q.Pts, ∃ hW : IsOpen W, x ∈ W ∧
      p (paramPart Q W hW) (fun z => q (k (pin Q W hW z)))) → p P q

def ReducedSpace (p : Plots M) : Prop :=
  ParamStable p ∧ Local p ∧ ∀ y : M,
    ∃ (D : Parameter) (c : D.Pts → M), Function.Injective c ∧
      y ∈ Set.range c ∧ PlotOpen p (Set.range c) ∧
      ∀ (P : Parameter) (a : P.Pts → D.Pts),
        ParamHol P D a ↔ p P (fun t => c (a t))

private theorem local_sat (r : Plots M) : Local (Saturated r) := by
  intro P q h Q k hk F nF sF dF u hu x v hx
  obtain ⟨W,hW,hxW,hs⟩ := h Q k hk x
  let E := paramPart Q W hW
  let j := pin Q W hW
  let z : E.Pts := ⟨x.val,x,hxW,rfl⟩
  have hj : ParamHol E Q j := pin_hol Q W hW
  have hh : Invariant r E (fun t y => u (j t) y) := by
    intro D l hl d hd
    exact hu D (fun t => j (l t)) (ParamHol.comp hj hl) d hd
  obtain ⟨g,hg,eg⟩ := hs E id (ParamHol.ident E) F (fun t y => u (j t) y) hh z v hx
  refine ⟨g,hg,?_⟩
  have hm : {t : E.Pts | u (j t) (q (k (j t))) = some (g t.val)} ∈ 𝓝 z := eg
  obtain ⟨B,hB,ho,hz⟩ := mem_nhds_iff.mp hm
  have hxb : x ∈ j '' B := ⟨z,hz,rfl⟩
  refine ((pin_open Q W hW B ho).eventually_mem hxb).mono ?_
  rintro t ⟨a,ha,ea⟩
  rw [← ea]
  exact hB ha

/-- In an ordinary analytic space the coordinate functions detect all
holomorphic maps. This uses the atlas, without any quotient assumption. -/
theorem detected (hp : ReducedSpace p) (P : Parameter) (q : P.Pts → M)
    (hq : Saturated p P q) : p P q := by
  apply hp.2.1 P q
  intro Q k hk x
  obtain ⟨D,c,hc,hx,ho,hm⟩ := hp.2.2 (q (k x))
  have hs := stable p P Q q k hq hk
  let W := (fun t => q (k t)) ⁻¹' Set.range c
  have hW : IsOpen W := saturated_preimage_open ho hs
  let E := paramPart Q W hW
  let j := pin Q W hW
  have he : ∀ z : E.Pts, ∃ a : D.Pts, c a = q (k (j z)) := pin_mem Q W hW
  choose a ha using he
  refine ⟨W,hW,hx,?_⟩
  change p E (fun t => q (k (j t)))
  rw [← funext ha]
  apply (hm E a).mp
  apply coordinates_of_saturated hp.1 hc ho (fun R b hb => (hm R b).mpr hb) a
  rw [funext ha]
  exact stable p Q E _ j hs (pin_hol Q W hW)

/-- Invariant sections determine the same saturation on the families
and on any space corepresenting their natural operations. -/
theorem saturation_eq (hc : Constants r) (h : Corepresents r p) :
    Saturated p = Saturated r := by
  funext P q
  apply propext
  constructor
  · intro hq Q k hk F nF sF dF u hu
    exact hq Q k hk F u ((sections hc h Q u).mpr hu)
  · intro hq Q k hk F nF sF dF u hu
    exact hq Q k hk F u ((sections hc h Q u).mp hu)

/-- The analytic atlas detects the maps into a reduced coarse space.
Stability under holomorphic base change gives the other inclusion. -/
theorem identify (hc : Constants r) (h : Corepresents r p)
    (hp : ReducedSpace p) : p = Saturated r := by
  rw [← saturation_eq hc h]
  funext P q
  exact propext ⟨family_map hp.1 P q,detected hp P q⟩

/-- The regular locus of the quotient is open and carries the reduced
analytic atlas obtained by restricting its coordinate neighborhoods. -/
theorem regular_locus_reduced (r : Plots M) :
    ReducedSpace (inducedPlots (Saturated r)
      (fun z : Subtype (RegularPoint (Saturated r)) => z.val)) := by
  have ho : PlotOpen (Saturated r) {y : M | RegularPoint (Saturated r) y} := by
    intro P q hq
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change RegularPoint (Saturated r) (q x) at hx
    obtain ⟨D,c,hD,hc,hx',hop,hm⟩ := hx
    filter_upwards [(hop P q hq).mem_nhds
      (show x ∈ q ⁻¹' Set.range c from hx')] with t ht
    exact ⟨D,c,hD,hc,ht,hop,hm⟩
  refine ⟨?_,?_,?_⟩
  · intro P Q q k hq hk
    exact stable r P Q (fun t => (q t).val) k hq hk
  · intro P q hq
    exact local_sat r P (fun t => (q t).val) hq
  · intro x
    obtain ⟨D,c,_,hc,hx,hop,hm⟩ := RegularPoint.restrict ho x x.property
    exact ⟨D,c,hc,hx,hop,hm⟩

end Descent

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

end
