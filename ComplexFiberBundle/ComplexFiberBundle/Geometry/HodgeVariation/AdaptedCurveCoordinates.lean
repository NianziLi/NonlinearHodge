import ComplexFiberBundle.Geometry.HodgeVariation.FlatConnectionFamilies

noncomputable section

open Set Filter
open scoped Topology
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]

/-- Adapted coordinates on the actual base change by a reduced analytic
parameter space. Local representatives of transition functions are
defined on neighborhoods in the ambient complex vector space. -/
structure AdaptedSurface (f : X → S) (P : Parameter) (b : P.Pts → S) where
  chart : Incidence f P b → OpenPartialHomeomorph (Incidence f P b) (ℂ × P.Pts)
  mem : ∀ y, y ∈ (chart y).source
  center : ∀ y, chart y y = (0,y.val.1)
  snd : ∀ y u, (chart y u).2 = u.val.1
  symm_snd : ∀ y {w}, w ∈ (chart y).target → ((chart y).symm w).val.1 = w.2
  transition : ∀ y z {w}, w ∈ (chart y).target → (chart y).symm w ∈ (chart z).source →
    ∃ F : ℂ × Coord P.dim → ℂ, (∀ᶠ u in 𝓝 (w.1,w.2.val), DifferentiableAt ℂ F u) ∧
      ∀ᶠ t in 𝓝 w, (chart z ((chart y).symm t)).1 = F (t.1,t.2.val)

variable {f : X → S} {P : Parameter} {b : P.Pts → S} {A : SmoothProjectiveCurves f}

namespace SliceCoordinates
variable {s r : S} {d n d' n' : ℕ}
    (R : Presentation f s d n) (a : Slice (locus f R.e R.j))

def active : Set X := {x | f x ∈ R.e.source ∧ a.Rep (R.e (f x)) (R.j x)}

theorem active_iff (x : X) : x ∈ active R a ↔ InSlice R a x := by
  constructor
  · intro h
    exact ⟨h.1,a.k (R.j x),h.2⟩
  · rintro ⟨h,v,hv,he⟩
    have hk : a.k (R.j x) = v := by rw [← he,a.left _ hv]
    refine ⟨h,?_⟩
    rw [Slice.Rep,hk]
    exact ⟨hv,he⟩

theorem active_open (hf : Continuous f) : IsOpen (active R a) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hs := (R.e.open_source.preimage hf).mem_nhds (show x ∈ f ⁻¹' R.e.source from hx.1)
  have hc : ContinuousAt (fun y => (R.e (f y),R.j y)) x :=
    ((R.e.continuousAt hx.1).comp hf.continuousAt).prodMk (R.continuous_j.continuousAt hs)
  have h := a.around (R.e (f x),a.k (R.j x)) hx.2.1
  rw [hx.2.2] at h
  filter_upwards [hs,hc.eventually h] with y hy hy'
  exact ⟨hy,hy' ⟨y,hy,rfl,rfl⟩⟩

theorem coordinates_continuous (hf : Continuous f) {x : X} (hx : x ∈ active R a) :
    ContinuousAt (R.coordinates a) x := by
  have hs := (R.e.open_source.preimage hf).mem_nhds (show x ∈ f ⁻¹' R.e.source from hx.1)
  have hk := a.ck (R.e (f x),a.k (R.j x)) hx.2.1
  rw [hx.2.2] at hk
  have hc : ContinuousAt (fun y => a.k (R.j y)) x :=
    hk.continuousAt.comp (R.continuous_j.continuousAt hs)
  have hm : Continuous (fun z : Plane => Complex.mk z.1 z.2) := Complex.equivRealProdCLM.symm.continuous
  exact ((R.e.continuousAt hx.1).comp hf.continuousAt).prodMk (hm.continuousAt.comp hc)

def domain : Set (Base d × ℂ) := {w | realCoordinates w ∈ a.U}

theorem domain_open : IsOpen (domain R a) := by
  have h : Continuous (realCoordinates (d := d)) :=
    continuous_fst.prodMk ((Complex.continuous_re.comp continuous_snd).prodMk
      (Complex.continuous_im.comp continuous_snd))
  exact a.op.preimage h

theorem point_continuous : ContinuousOn (R.point a) (domain R a) := by
  have h : Continuous (realCoordinates (d := d)) :=
    continuous_fst.prodMk ((Complex.continuous_re.comp continuous_snd).prodMk
      (Complex.continuous_im.comp continuous_snd))
  have hc : ContinuousOn (fun w => (w.1,a.g (realCoordinates w))) (domain R a) :=
    continuous_fst.continuousOn.prodMk (a.cg.continuousOn.comp h.continuousOn (fun _ hw => hw))
  exact R.continuous_decode.comp hc (fun w hw => a.lands (realCoordinates w) hw)

theorem coordinate_mem {x : X} (hx : x ∈ active R a) :
    R.coordinates a x ∈ domain R a := hx.2.1

theorem inverse_point {x : X} (hx : x ∈ active R a) :
    R.point a (R.coordinates a x) = x := by
  change R.decode (R.e (f x),a.g (R.e (f x),a.k (R.j x))) = x
  rw [hx.2.2,R.recover x hx.1]

theorem point_spec {w : Base d × ℂ} (hw : w ∈ domain R a) :
    R.point a w ∈ active R a ∧ R.coordinates a (R.point a w) = w := by
  obtain ⟨x,hx,he,hj⟩ := a.lands (realCoordinates w) hw
  change R.e (f x) = w.1 at he
  change R.j x = a.g (realCoordinates w) at hj
  have hp : R.point a w = x := by
    unfold Presentation.point
    rw [← hj,← he,R.recover x hx]
  rw [hp]
  constructor
  · apply (active_iff R a x).mpr
    exact ⟨hx,(w.2.re,w.2.im),by rw [he]; exact hw,by rw [he]; exact hj.symm⟩
  · unfold Presentation.coordinates
    rw [he,hj,a.left _ hw]
    rfl

theorem point_base {t : S} {z : ℂ} (ht : t ∈ R.e.source)
    (hw : (R.e t,z) ∈ domain R a) :
    f (R.point a (R.e t,z)) = t := by
  obtain ⟨h,he⟩ := point_spec R a hw
  exact R.e.injOn h.1 ht (congrArg Prod.fst he)

theorem transition_near (hf : Continuous f) (Q : Presentation f r d' n')
    (c : Slice (locus f Q.e Q.j)) (hc : R.Compatible Q)
    (ha : a ∈ R.charts) (hc' : c ∈ Q.charts)
    {w : Base d × ℂ} (hw : w ∈ domain R a) (hz : R.point a w ∈ active Q c) :
    ∀ᶠ u in 𝓝 w, DifferentiableAt ℂ (fun t => Q.coordinates c (R.point a t)) u := by
  have h := hc.2 a ha c hc'
  have hopen : IsOpen (domain R a ∩ R.point a ⁻¹' active Q c) := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hd := (domain_open R a).mem_nhds hp.1
    exact inter_mem hd (((point_continuous R a).continuousAt hd)
      ((active_open Q c hf).mem_nhds hp.2))
  filter_upwards [hopen.mem_nhds ⟨hw,hz⟩] with t ht
  exact h.differentiableAt (hopen.mem_nhds ht)

def baseInput (b : P.Pts → S) (c : ℂ) (t : ℂ × P.Pts) : Base d × ℂ :=
  (R.e (b t.2),t.1 + c)

def area (b : P.Pts → S) (c : ℂ) : Set (ℂ × P.Pts) :=
  {t | b t.2 ∈ R.e.source ∧ baseInput R b c t ∈ domain R a}

theorem input_continuous (hb : Continuous b) (c : ℂ) {t : ℂ × P.Pts}
    (ht : b t.2 ∈ R.e.source) : ContinuousAt (baseInput R b c) t :=
  ((R.e.continuousAt ht).comp (f := b ∘ (Prod.snd : ℂ × P.Pts → _)) (hb.comp continuous_snd).continuousAt).prodMk
    (continuous_fst.continuousAt.add continuousAt_const)

theorem area_open (hb : Continuous b) (c : ℂ) : IsOpen (area R a b c) := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  have hs : ∀ᶠ w : ℂ × P.Pts in 𝓝 t, b w.2 ∈ R.e.source :=
    ((hb.comp continuous_snd).continuousAt (R.e.open_source.mem_nhds ht.1))
  have hd : ∀ᶠ w in 𝓝 t, baseInput R b c w ∈ domain R a :=
    input_continuous R hb c ht.1 ((domain_open R a).mem_nhds ht.2)
  exact hs.and hd

def forward (c : ℂ) (y : Incidence f P b) : ℂ × P.Pts :=
  ((R.coordinates a y.val.2).2 - c,y.val.1)

theorem input_forward (c : ℂ) (y : Incidence f P b) :
    baseInput R b c (forward R a c y) = R.coordinates a y.val.2 := by
  change (R.e (b y.val.1),(R.coordinates a y.val.2).2 - c + c) = _
  rw [sub_add_cancel,← y.property]
  rfl

theorem forward_mem (c : ℂ) (y : Incidence f P b) (hy : y.val.2 ∈ active R a) :
    forward R a c y ∈ area R a b c := by
  refine ⟨?_,?_⟩
  · change b y.val.1 ∈ R.e.source
    rw [← y.property]
    exact hy.1
  · rw [input_forward]
    exact coordinate_mem R a hy

open Classical in
def backward (c : ℂ) (y : Incidence f P b) (t : ℂ × P.Pts) : Incidence f P b :=
  if h : t ∈ area R a b c then
    ⟨(t.2, R.point a (baseInput R b c t)), point_base R a h.1 h.2⟩
  else y

theorem backward_val (c : ℂ) (y : Incidence f P b) {t : ℂ × P.Pts} (ht : t ∈ area R a b c) :
    (backward R a c y t).val = (t.2, R.point a (baseInput R b c t)) := by
  simp only [backward,dite_eq_left ht]

theorem backward_continuous (hb : Continuous b) (c : ℂ) (y : Incidence f P b) :
    ContinuousOn (backward R a c y) (area R a b c) := by
  let U := area R a b c
  have hc : ContinuousOn (fun t => R.point a (baseInput R b c t)) U :=
    (point_continuous R a).comp
      (fun t ht => (input_continuous R hb c ht.1).continuousWithinAt) (fun _ ht => ht.2)
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hh : Continuous (fun t : U => (backward R a c y t.val).val) := by
    have he : (fun t : U => (backward R a c y t.val).val) =
        fun t : U => (t.val.2,R.point a (baseInput R b c t.val)) :=
      funext (fun t => backward_val R a c y t.property)
    rw [he]
    exact continuous_subtype_val.snd.prodMk (continuousOn_iff_continuous_domRestrict.mp hc)
  exact hh.subtype_mk _

def chart (hf : Continuous f) (hb : Continuous b) (c : ℂ) (y : Incidence f P b) :
    OpenPartialHomeomorph (Incidence f P b) (ℂ × P.Pts) where
  toFun := forward R a c
  invFun := backward R a c y
  source := {x | x.val.2 ∈ active R a}
  target := area R a b c
  map_source' x hx := forward_mem R a c x hx
  map_target' t ht := by
    change (backward R a c y t).val.2 ∈ active R a
    rw [backward_val R a c y ht]
    exact (point_spec R a ht.2).1
  left_inv' x hx := by
    apply Subtype.ext
    rw [backward_val R a c y (forward_mem R a c x hx),input_forward,inverse_point R a hx]
    rfl
  right_inv' t ht := by
    have h := (point_spec R a ht.2).2
    unfold forward
    rw [backward_val R a c y ht]
    change ((R.coordinates a (R.point a (baseInput R b c t))).2 - c,t.2) = t
    rw [h]
    exact Prod.ext (add_sub_cancel_right _ _) rfl
  open_source := (active_open R a hf).preimage continuous_subtype_val.snd
  open_target := area_open R a hb c
  continuousOn_toFun := by
    intro x hx
    have h : ContinuousAt (fun x : Incidence f P b => R.coordinates a x.val.2) x :=
      (coordinates_continuous R a hf hx).comp (f := fun x : Incidence f P b => x.val.2)
        continuous_subtype_val.snd.continuousAt
    exact ((h.snd.sub continuousAt_const).prodMk
      continuous_subtype_val.fst.continuousAt).continuousWithinAt
  continuousOn_invFun := backward_continuous R a hb c y

end SliceCoordinates


open SliceCoordinates

variable (C : CurveCoordinates A) (hb : BasePlot A P b)

private def offset (x : X) : ℂ := ((A.localChart (f x)).coordinates (C.atPoint x).val x).2

def adaptedChart (y : Incidence f P b) :
    OpenPartialHomeomorph (Incidence f P b) (ℂ × P.Pts) :=
  SliceCoordinates.chart (A.localChart (f y.val.2)) (C.atPoint y.val.2).val A.continuous hb.1
    (offset C y.val.2) y

theorem adaptedChart_mem (y : Incidence f P b) : y ∈ (adaptedChart C hb y).source :=
  (active_iff _ _ _).2 (C.atPoint y.val.2).property.2

theorem adaptedChart_center (y : Incidence f P b) :
    adaptedChart C hb y y = (0,y.val.1) := Prod.ext (sub_self _) rfl

theorem adaptedChart_snd (y u : Incidence f P b) :
    (adaptedChart C hb y u).2 = u.val.1 := rfl

theorem adaptedChart_symm_snd (y : Incidence f P b) {w : ℂ × P.Pts}
    (hw : w ∈ (adaptedChart C hb y).target) :
    ((adaptedChart C hb y).symm w).val.1 = w.2 :=
  congrArg Prod.snd ((adaptedChart C hb y).right_inv hw)

/-- On any overlap the parameter is fixed, and the new fiber coordinate
extends holomorphically to an open neighborhood in the ambient product. -/
theorem adaptedTransition (y z : Incidence f P b) {w : ℂ × P.Pts}
    (hw : w ∈ (adaptedChart C hb y).target)
    (hz : (adaptedChart C hb y).symm w ∈ (adaptedChart C hb z).source) :
    ∃ F : ℂ × Coord P.dim → ℂ, (∀ᶠ u in 𝓝 (w.1,w.2.val), DifferentiableAt ℂ F u) ∧
      ∀ᶠ t in 𝓝 w, (adaptedChart C hb z ((adaptedChart C hb y).symm t)).1 = F (t.1,t.2.val) := by
  let R := A.localChart (f y.val.2)
  let a := (C.atPoint y.val.2).val
  let c := offset C y.val.2
  let Q := A.localChart (f z.val.2)
  let a' := (C.atPoint z.val.2).val
  let c' := offset C z.val.2
  change w ∈ area R a b c at hw
  change (backward R a c y w).val.2 ∈ active Q a' at hz
  rw [backward_val R a c y hw] at hz
  have hnear := transition_near R a A.continuous Q a' (A.compatible _ _)
    (C.atPoint y.val.2).property.1 (C.atPoint z.val.2).property.1 hw.2 hz
  obtain ⟨g,hg,eg⟩ := hb.2 w.2 (f y.val.2) hw.1
  let H := fun u : ℂ × Coord P.dim => (g u.2,u.1+c)
  have hd : ∀ᶠ u in 𝓝 (w.1,w.2.val), DifferentiableAt ℂ H u := by
    have hh : ∀ᶠ u in 𝓝 (w.1,w.2.val), DifferentiableAt ℂ g u.2 :=
      continuous_snd.continuousAt.eventually hg
    filter_upwards [hh] with u hu
    exact (hu.comp u differentiableAt_snd).prodMk (differentiableAt_fst.add_const _)
  have he : H (w.1,w.2.val) = baseInput R b c w := Prod.ext eg.self_of_nhds rfl
  have ht : Tendsto H (𝓝 (w.1,w.2.val)) (𝓝 (baseInput R b c w)) := by
    rw [← he]
    exact hd.self_of_nhds.continuousAt
  refine ⟨fun u => (Q.coordinates a' (R.point a (H u))).2 - c',?_,?_⟩
  · filter_upwards [hd,ht.eventually hnear] with u hu ho
    exact (ho.comp u hu).snd.sub_const _
  · have hg' : ∀ᶠ t in 𝓝 w, g t.2.val = R.e (b t.2) :=
      continuous_snd.continuousAt.eventually eg
    filter_upwards [(area_open R a hb.1 c).mem_nhds hw,hg'] with t ht he'
    change (Q.coordinates a' (backward R a c y t).val.2).2 - c' = _
    have he'' : H (t.1,t.2.val) = baseInput R b c t := Prod.ext he' rfl
    rw [backward_val R a c y ht,he'']

def surface : AdaptedSurface f P b where
  chart := adaptedChart C hb
  mem := adaptedChart_mem C hb
  center := adaptedChart_center C hb
  snd := adaptedChart_snd C hb
  symm_snd := adaptedChart_symm_snd C hb
  transition := adaptedTransition C hb
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end
