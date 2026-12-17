import ComplexFiberBundle.Geometry.HodgeVariation.NormalizedDeRhamChart
import ComplexFiberBundle.Geometry.HodgeVariation.TransportInFamilyQuotients
import ComplexFiberBundle.Geometry.HodgeVariation.GeometricHiggsHamiltonian

noncomputable section

open Set Filter
open scoped Topology
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.Common

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
  {f : X → S} {A : SmoothProjectiveCurves f}

open SliceCoordinates

def lin (d : ℕ) : Base d ≃L[ℂ] Coord d := EuclideanSpace.equiv (Fin d) ℂ

theorem base_change (A : SmoothProjectiveCurves f) (s r : S)
    {v : Base (A.baseDimension s)} (hv : v ∈ (A.localChart s).e.target)
    (hr : (A.localChart s).e.symm v ∈ (A.localChart r).e.source) :
    DifferentiableAt ℂ (fun w => (A.localChart r).e ((A.localChart s).e.symm w)) v := by
  have h := (A.compatible s r).1 v ⟨hv,hr⟩
  exact h.differentiableAt (((A.localChart s).e.symm.isOpen_inter_preimage
    (A.localChart r).e.open_source).mem_nhds ⟨hv,hr⟩)

/-- Base of the stable Higgs family quotient in the original projective
presentations. The finite-dimensional linear equivalence converts
Euclidean coordinates to function coordinates. -/
def base (A : SmoothProjectiveCurves f) : ComplexBase S where
  dim := A.baseDimension
  c s := (A.localChart s).e.transHomeomorph (lin _).toHomeomorph
  mem s := (A.localChart s).mem
  change s t x hx ht := by
    have h := base_change A s t (v := (lin _).symm x) hx ht
    exact (lin _).differentiable.differentiableAt.comp x
      (h.comp x ((lin _).symm.differentiable x))

theorem plots_eq (A : SmoothProjectiveCurves f) : (base A).plots = BasePlot A := by
  funext P b
  apply propext
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro x s hx
    obtain ⟨g,hg,eg⟩ := h.2 x s hx
    let E := lin (A.baseDimension s)
    refine ⟨fun y => E.symm (g y),?_,?_⟩
    · filter_upwards [hg] with y hy
      exact (E.symm.differentiable _).comp y hy
    · filter_upwards [eg] with y hy
      rw [hy]
      exact E.symm_apply_apply _
  · intro h
    refine ⟨h.1,?_⟩
    intro x s hx
    obtain ⟨g,hg,eg⟩ := h.2 x s hx
    let E := lin (A.baseDimension s)
    refine ⟨fun y => E (g y),?_,?_⟩
    · filter_upwards [hg] with y hy
      exact (E.differentiable _).comp y hy
    · filter_upwards [eg] with y hy
      exact congrArg E hy

section Disc

variable {s : S} {d n : ℕ} (R : Presentation f s d n)
    (a : Slice (locus f R.e R.j)) (c : ℂ)

def input (p : S × ℂ) : Base d × ℂ := (R.e p.1,p.2 + c)

def region : Set (S × ℂ) := {p | p.1 ∈ R.e.source ∧ input R c p ∈ domain R a}

theorem input_cont {p : S × ℂ} (h : p.1 ∈ R.e.source) :
    ContinuousAt (input R c) p :=
  ((R.e.continuousAt h).comp continuousAt_fst).prodMk
    (continuousAt_snd.add continuousAt_const)

theorem region_open : IsOpen (region R a c) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have h₁ : ∀ᶠ q : S × ℂ in 𝓝 p, q.1 ∈ R.e.source :=
    continuousAt_fst (R.e.open_source.mem_nhds hp.1)
  have h₂ : ∀ᶠ q in 𝓝 p, input R c q ∈ domain R a :=
    input_cont R c hp.1 ((domain_open R a).mem_nhds hp.2)
  exact h₁.and h₂

def read (t : S) (x : CurveFiber f t) : ℂ := (R.coordinates a x.val).2 - c

theorem read_input {t : S} (x : CurveFiber f t) :
    input R c (t,read R a c t x) = R.coordinates a x.val := by
  change (R.e t,(R.coordinates a x.val).2 - c + c) = _
  rw [sub_add_cancel]
  exact Prod.ext (congrArg R.e x.property.symm) rfl

theorem read_region {t : S} (x : CurveFiber f t) (hx : x.val ∈ active R a) :
    (t,read R a c t x) ∈ region R a c := by
  refine ⟨?_,?_⟩
  · change t ∈ R.e.source
    rw [← x.property]
    exact hx.1
  · rw [read_input]
    exact coordinate_mem R a hx

variable (hn : ∀ t, Nonempty (CurveFiber f t))

open Classical in
def inverse (t : S) (z : ℂ) : CurveFiber f t :=
  if h : (t,z) ∈ region R a c then
    ⟨R.point a (input R c (t,z)),point_base R a h.1 h.2⟩
  else choice (hn t)

theorem inverse_val {t : S} {z : ℂ} (hz : (t,z) ∈ region R a c) :
    (inverse R a c hn t z).val = R.point a (input R c (t,z)) := by
  simp only [inverse,dite_eq_left hz]

/-- The slice in a fixed curve uses the same scalar coordinate and
the same centering as the relative connection charts. -/
def disc (hf : Continuous f) (t : S) : OpenPartialHomeomorph (CurveFiber f t) ℂ where
  toFun := read R a c t
  invFun := inverse R a c hn t
  source := {x | x.val ∈ active R a}
  target := {z | (t,z) ∈ region R a c}
  map_source' x hx := read_region R a c x hx
  map_target' z hz := by
    change (inverse R a c hn t z).val ∈ active R a
    rw [inverse_val R a c hn hz]
    exact (point_spec R a hz.2).1
  left_inv' x hx := by
    apply Subtype.ext
    rw [inverse_val R a c hn (read_region R a c x hx),read_input,inverse_point R a hx]
  right_inv' z hz := by
    have he := (point_spec R a (w := input R c (t,z)) hz.2).2
    unfold read
    rw [inverse_val R a c hn hz,he]
    exact add_sub_cancel_right _ _
  open_source := (active_open R a hf).preimage continuous_subtype_val
  open_target := (region_open R a c).preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun := by
    intro x hx
    have h : ContinuousAt (fun y : CurveFiber f t => R.coordinates a y.val) x :=
      (coordinates_continuous R a hf hx).comp continuous_subtype_val.continuousAt
    exact (h.snd.sub continuousAt_const).continuousWithinAt
  continuousOn_invFun := by
    let U := {z : ℂ | (t,z) ∈ region R a c}
    have hi : Continuous (fun z : ℂ => input R c (t,z)) :=
      by change Continuous (fun z : ℂ => (R.e t,z+c)); fun_prop
    have hc : ContinuousOn (fun z : ℂ => R.point a (input R c (t,z))) U :=
      (point_continuous R a).comp hi.continuousOn (fun _ hz => hz.2)
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hh : Continuous (fun z : U => (inverse R a c hn t z.val).val) := by
      rw [show (fun z : U => (inverse R a c hn t z.val).val) =
          fun z : U => R.point a (input R c (t,z.val)) from
        funext fun z => inverse_val R a c hn z.property]
      exact continuousOn_iff_continuous_domRestrict.mp hc
    exact hh.subtype_mk _

variable {r : S} {d' n' : ℕ} (Q : Presentation f r d' n')
    (b : Slice (locus f Q.e Q.j)) (c' : ℂ)

theorem overlap_open (hf : Continuous f) :
    IsOpen {p : S × ℂ | p.2 ∈ (disc R a c hn hf p.1).target ∧
      (disc R a c hn hf p.1).symm p.2 ∈ (disc Q b c' hn hf p.1).source} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have ht : p ∈ region R a c := hp.1
  have hx : (inverse R a c hn p.1 p.2).val ∈ active Q b := hp.2
  rw [inverse_val R a c hn ht] at hx
  have hc : ContinuousAt (fun u => R.point a (input R c u)) p :=
    ((point_continuous R a).continuousAt ((domain_open R a).mem_nhds ht.2)).comp
      (input_cont R c ht.1)
  filter_upwards [(region_open R a c).mem_nhds ht,
    hc.eventually ((active_open Q b hf).eventually_mem hx)] with q hq hq'
  refine ⟨hq,?_⟩
  change (inverse R a c hn q.1 q.2).val ∈ active Q b
  rw [inverse_val R a c hn hq]
  exact hq'

theorem overlap_hol (hf : Continuous f) (h : R.Compatible Q)
    (ha : a ∈ R.charts) (hb : b ∈ Q.charts)
    {m : ℕ} (k : Coord m → S) {w : Coord m × ℂ}
    (hk : ContinuousAt k w.1)
    (hd : DifferentiableAt ℂ (fun t => R.e (k t)) w.1)
    (ht : w.2 ∈ (disc R a c hn hf (k w.1)).target)
    (hx : (disc R a c hn hf (k w.1)).symm w.2 ∈ (disc Q b c' hn hf (k w.1)).source) :
    DifferentiableAt ℂ (fun z : Coord m × ℂ =>
      disc Q b c' hn hf (k z.1) ((disc R a c hn hf (k z.1)).symm z.2)) w := by
  let p := fun z : Coord m × ℂ => (k z.1,z.2)
  have hc : ContinuousAt p w := (hk.comp continuousAt_fst).prodMk continuousAt_snd
  have hi : DifferentiableAt ℂ (fun z => input R c (p z)) w :=
    (hd.comp w differentiableAt_fst).prodMk (differentiableAt_snd.add_const c)
  have hw : p w ∈ region R a c := ht
  change (inverse R a c hn (k w.1) w.2).val ∈ active Q b at hx
  rw [inverse_val R a c hn hw] at hx
  have h₁ := (transition_near R a hf Q b h ha hb (w := input R c (p w))
    hw.2 hx).self_of_nhds
  apply ((h₁.comp w hi).snd.sub_const c').congr_of_eventuallyEq
  filter_upwards [hc.eventually ((region_open R a c).eventually_mem hw)] with z hz
  change (Q.coordinates b (inverse R a c hn (k z.1) z.2).val).2 - c' = _
  rw [inverse_val R a c hn hz]
  rfl

end Disc

variable (C : CurveCoordinates A) (hn : ∀ t, Nonempty (CurveFiber f t))

def center (i : X) : ℂ := ((A.localChart (f i)).coordinates (C.atPoint i).val i).2

def chart (s : S) (i : X) : OpenPartialHomeomorph (CurveFiber f s) ℂ :=
  disc (A.localChart (f i)) (C.atPoint i).val (center C i) hn A.continuous s

theorem chart_mem (s : S) (x : CurveFiber f s) :
    x ∈ (chart C hn s x.val).source :=
  (active_iff _ _ _).mpr (C.atPoint x.val).property.2

theorem chart_zero (s : S) (x : CurveFiber f s) :
    chart C hn s x.val x = 0 := sub_self _

theorem relative : RelativeCoordinates (base A) (chart C hn) := by
  refine ⟨fun s x => ⟨_,chart_mem C hn s x⟩,?_,?_,?_⟩
  · intro i
    exact region_open (A.localChart (f i)) (C.atPoint i).val (center C i)
  · intro i j
    exact overlap_open _ _ _ _ _ _ _ A.continuous
  · intro s i j z hz hi hj
    let e := (A.localChart s).e
    let E := lin (A.baseDimension s)
    let k := fun t => e.symm (E.symm t)
    have hz' : E.symm z.1 ∈ e.target := hz
    have hi' : k z.1 ∈ (A.localChart (f i)).e.source := hi.1
    have hk : ContinuousAt k z.1 :=
      (e.symm.continuousAt hz').comp E.symm.continuous.continuousAt
    have hd : DifferentiableAt ℂ (fun t => (A.localChart (f i)).e (k t)) z.1 :=
      (base_change A s (f i) hz' hi').comp _ (E.symm.differentiable _)
    exact overlap_hol _ _ _ hn _ _ _ A.continuous (A.compatible _ _)
      (C.atPoint i).property.1 (C.atPoint j).property.1 k (w := z) hk hd hi hj

def atlas (s : S) : CurveAtlas (CurveFiber f s) X where
  e := chart C hn s
  cover := fun x => ⟨_,chart_mem C hn s x⟩
  compatible i j x hi hj := by
    let p : Coord 0 × ℂ := (0,chart C hn s i x)
    have ht := (chart C hn s i).map_source hi
    have h : (chart C hn s i).symm (chart C hn s i x) ∈ (chart C hn s j).source := by
      rwa [(chart C hn s i).left_inv hi]
    have hd := overlap_hol _ _ (center C i) hn _ _ (center C j) A.continuous
      (A.compatible (f i) (f j)) (C.atPoint i).property.1 (C.atPoint j).property.1
      (fun _ : Coord 0 => s) (w := p) continuousAt_const (differentiableAt_const _) ht h
    exact hd.comp (f := fun z : ℂ => ((0 : Coord 0),z)) _
      ((differentiableAt_const _).prodMk differentiableAt_id)

variable {P : Parameter} {b : P.Pts → S}

def Compatible (hb : BasePlot A P b) (y : Incidence f P b) : Prop :=
  let e := adaptedChart C hb y
  let t := fun p : P.Pts => chart C hn (b p) y.val.2
  (∀ z, z ∈ e.source ↔ fiberPoint f P b z ∈ (t z.val.1).source) ∧
  (∀ z, e z = (t z.val.1 (fiberPoint f P b z),z.val.1)) ∧
  (∀ w : ℂ × P.Pts, w ∈ e.target ↔ w.1 ∈ (t w.2).target) ∧
  ∀ w ∈ e.target, e.symm w = place f P b w.2 ((t w.2).symm w.1)

/-- Agreement is exact, including the domain, inverse, and the offset
chosen by the chart at the center of each incidence neighborhood. -/
theorem compatible (hb : BasePlot A P b) (y : Incidence f P b) :
    Compatible C hn hb y := by
  let R := A.localChart (f y.val.2)
  let a := (C.atPoint y.val.2).val
  let c := center C y.val.2
  refine ⟨fun _ => Iff.rfl,fun _ => rfl,fun _ => Iff.rfl,?_⟩
  intro w hw
  apply Subtype.ext
  change (backward R a c y w).val = (w.2,(inverse R a c hn (b w.2) w.1).val)
  rw [backward_val R a c y hw, inverse_val R a c hn hw]
  rfl

/-- Joint holomorphy for every pair of labels, including ones whose
centers lie outside the image of the parameter map. -/
theorem overlap_joint (hb : BasePlot A P b) (i j : X) (w : ℂ × P.Pts)
    (hw : w.1 ∈ (chart C hn (b w.2) i).target)
    (hv : (chart C hn (b w.2) i).symm w.1 ∈ (chart C hn (b w.2) j).source) :
    jointAt (D := P) (fun t => (transition (D := P) (X := fun p => CurveFiber f (b p))
      (fun p => chart C hn (b p)) i j t).1) w := by
  let R := A.localChart (f i)
  let a := (C.atPoint i).val
  let c := center C i
  let Q := A.localChart (f j)
  let a' := (C.atPoint j).val
  let c' := center C j
  change w ∈ area R a b c at hw
  change (inverse R a c hn (b w.2) w.1).val ∈ active Q a' at hv
  rw [inverse_val R a c hn hw] at hv
  have hnear := transition_near R a A.continuous Q a' (A.compatible _ _)
    (C.atPoint i).property.1 (C.atPoint j).property.1 (w := baseInput R b c w) hw.2 hv
  obtain ⟨g,hg,eg⟩ := hb.2 w.2 (f i) hw.1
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
    change (Q.coordinates a' (inverse R a c hn (b t.2) t.1).val).2 - c' = _
    have he'' : H (t.1,t.2.val) = input R c (b t.2,t.1) := Prod.ext he' rfl
    rw [inverse_val R a c hn ht,he'']

omit [TopologicalSpace S] in
theorem fiber_nonempty (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g) :
    ∀ t, Nonempty (CurveFiber f t) := by
  intro t
  have : ConnectedSpace (CurveFiber f t) := (genus t).choose_spec.2.1
  infer_instance

/-- Common curve coordinates for the proof of Lemma 6.31.
This identifies the base plots, relative curve charts and their parameter
extensions. The construction of the nonabelian Hodge maps and their
regularity on the moduli spaces is a separate step. -/
theorem commonCurveCoordinates (f : X → S) (A : SmoothProjectiveCurves f)
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g) :
    let C := curveCoordinates A
    let hn := fiber_nonempty genus
    let J := atlas C hn
    (base A).plots = BasePlot A ∧
    RelativeCoordinates (base A) (fun s => (J s).e) ∧
    (∀ s (x : CurveFiber f s), x ∈ ((J s).e x.val).source ∧ (J s).e x.val x = 0) ∧
    ∀ (P : Parameter) (b : P.Pts → S) (hb : BasePlot A P b),
      (∀ y : Incidence f P b, Compatible C hn hb y) ∧
      ∀ (i j : X) (w : ℂ × P.Pts), w.1 ∈ ((J (b w.2)).e i).target →
        ((J (b w.2)).e i).symm w.1 ∈ ((J (b w.2)).e j).source →
        jointAt (D := P) (fun t => (transition (D := P) (X := fun p => CurveFiber f (b p))
          (fun p => (J (b p)).e) i j t).1) w := by
  intro C hn J
  exact ⟨plots_eq A,relative C hn,fun s x => ⟨chart_mem C hn s x,chart_zero C hn s x⟩,
    fun P b hb => ⟨compatible C hn hb,overlap_joint C hn hb⟩⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.Common
end
