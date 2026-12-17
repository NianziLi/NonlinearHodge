import ComplexFiberBundle.Geometry.HodgeVariation.FlatConnectionFamilies
import ComplexFiberBundle.Geometry.PeriodMaps.GenusFreeRadialMarking

/-
Nonlinear harmonic bundles, local marking of the projective curve family.
The radial curve theorem supplies a marking of every point of every
fiber over one common neighborhood. We extract its continuity on the
original spaces and transport the horizontal frames of flat connections.
-/

noncomputable section

open Set Filter
open scoped Topology
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]

structure Marking (f : X → S) (s : S) (U : Set S) where
  chart : (↥U × CurveFiber f s) ≃ {x : X // f x ∈ U}
  over : ∀ z, f (chart z).val = z.1.val
  back : ∀ y, (chart.symm y).1.val = f y.val
  forward : Continuous (fun z => (chart z).val)
  inverse : Continuous (fun y => (chart.symm y).2)

variable {f : X → S} {s : S} {U : Set S}

private def includeFiber (f : X → S) {U : Set S} (u : ↥U)
    (x : CurveFiber f u.val) : {y : X // f y ∈ U} := by
  refine ⟨x.val,?_⟩
  rw [x.property]
  exact u.property

def Marking.fiber (M : Marking f s U) (u : ↥U) :
    CurveFiber f s ≃ₜ CurveFiber f u.val where
  toFun x := ⟨(M.chart (u,x)).val,M.over (u,x)⟩
  invFun y := (M.chart.symm (includeFiber f u y)).2
  left_inv := by
    intro x
    exact congrArg Prod.snd (M.chart.symm_apply_apply (u,x))
  right_inv := by
    intro y
    let z := includeFiber f u y
    have he : (M.chart.symm z).1 = u := Subtype.ext ((M.back z).trans y.property)
    have hp : (u,(M.chart.symm z).2) = M.chart.symm z := Prod.ext he.symm rfl
    apply Subtype.ext
    have hchart := (congrArg M.chart hp).trans (M.chart.apply_symm_apply z)
    have hval := congrArg Subtype.val hchart
    exact hval
  continuous_toFun := by
    have hc : Continuous (fun x : CurveFiber f s => (u,x)) :=
      continuous_const.prodMk continuous_id
    exact (M.forward.comp hc).subtype_mk (fun x => M.over (u,x))
  continuous_invFun := by
    have hc : Continuous (fun x : CurveFiber f u.val => x.val) := continuous_subtype_val
    have hi : Continuous (includeFiber f u) :=
      hc.subtype_mk (fun x => (includeFiber f u x).property)
    have hcomp := M.inverse.comp hi
    exact hcomp

/-- Change a marking from one actual fiber to another. -/
def Marking.between (M : Marking f s U) (a b : ↥U) :
    CurveFiber f a.val ≃ₜ CurveFiber f b.val :=
  (M.fiber a).symm.trans (M.fiber b)

theorem Marking.roundTrip (M : Marking f s U) (a b : ↥U) (x : CurveFiber f a.val) :
    M.between b a (M.between a b x) = x := by
  change M.fiber a ((M.fiber b).symm (M.fiber b ((M.fiber a).symm x))) = x
  rw [(M.fiber b).symm_apply_apply,(M.fiber a).apply_symm_apply]

/-- Joint continuity is needed for changes of horizontal frames in a
family. Pointwise continuity of each individual fiber map would not suffice. -/
theorem Marking.continuous_along (M : Marking f s U) (P : Parameter)
    (a b : P.Pts → ↥U) (hb : Continuous (fun t => (b t).val)) :
    Continuous (along f P (fun t => (a t).val) (fun t => (b t).val)
      (fun t => M.between (a t) (b t))) := by
  let Y := Incidence f P (fun t => (a t).val)
  have hc : Continuous (fun z : Y => z.val) := continuous_subtype_val
  have hm (z : Y) : f z.val.2 ∈ U := by
    rw [z.property]
    exact (a z.val.1).property
  have hd : Continuous (fun z : Y => (⟨z.val.2,hm z⟩ : {x : X // f x ∈ U})) :=
    hc.snd.subtype_mk hm
  have hb' : Continuous b := hb.subtype_mk (fun t => (b t).property)
  have hf := M.forward.comp ((hb'.comp hc.fst).prodMk (M.inverse.comp hd))
  exact (hc.fst.prodMk hf).subtype_mk
    (fun z => M.over (b z.val.1,(M.chart.symm ⟨z.val.2,hm z⟩).2))

private theorem post_on {B C D : Type*} [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace D] {V : Set C} {g : C → D} {u : B → C}
    (hg : ContinuousOn g V) (hu : Continuous u) (hm : ∀ x, u x ∈ V) :
    Continuous (fun x => g (u x)) := by
  have hcomp := (continuousOn_iff_continuous_domRestrict.mp hg).comp (hu.subtype_mk hm)
  exact hcomp

private theorem radialMarking (A : SmoothProjectiveCurves f) {d n : ℕ}
    (P : Presentation f s d n) {r : ℝ} (hs : s ∈ P.neighborhood r)
    (T : ProductChart P.charts r)
    (F : (↥(P.neighborhood r) × CurveFiber f s) ≃ {x : X // f x ∈ P.neighborhood r})
    (h : P.Realizes hs T F) : Nonempty (Marking f s (P.neighborhood r)) := by
  let V := P.neighborhood r
  let Y := {x : X // f x ∈ V}
  let D := ↥V × CurveFiber f s
  obtain ⟨over,_,forward,base,back⟩ := h
  have point (x : CurveFiber f s) : (0,P.j x.val) ∈ locus f P.e P.j := by
    refine ⟨x.val,?_,?_,rfl⟩
    · rw [x.property]
      exact P.mem
    · change P.e (f x.val) = 0
      rw [x.property,P.center]
  have hu : Continuous (fun z : D => z.1.val) := continuous_subtype_val.comp continuous_fst
  have hx : Continuous (fun z : D => z.2.val) := continuous_subtype_val.comp continuous_snd
  have hb : Continuous (fun z : D => P.e z.1.val) :=
    post_on P.e.continuousOn hu (fun z => z.1.property.1)
  have hj : Continuous (fun z : D => P.j z.2.val) := by
    refine post_on P.continuous_j hx ?_
    intro z
    change f z.2.val ∈ P.e.source
    rw [z.2.property]
    exact P.mem
  have hf : Continuous (fun z : D => P.j (F z).val) := by
    have he : (fun z : D => P.j (F z).val) =
        (fun z : D => T.F (P.e z.1.val,P.j z.2.val)) := funext forward
    rw [he]
    exact post_on T.smooth.continuousOn (hb.prodMk hj)
      (fun z => ⟨z.1.property.2,point z.2⟩)
  have hout : Continuous (fun z : D => (F z).val) := by
    have hh : Continuous (fun z : D => P.decode (P.e z.1.val,P.j (F z).val)) :=
      post_on P.continuous_decode (hb.prodMk hf)
        (fun z => ⟨(F z).val,(F z).property.1,congrArg P.e (over z),rfl⟩)
    have he : (fun z : D => (F z).val) =
        (fun z : D => P.decode (P.e z.1.val,P.j (F z).val)) := by
      funext z
      rw [← over z]
      exact (P.recover _ (F z).property.1).symm
    rw [he]
    exact hh
  have hy : Continuous (fun y : Y => y.val) := continuous_subtype_val
  have hq : Continuous (fun y : Y => P.e (f y.val)) :=
    post_on P.e.continuousOn (A.continuous.comp hy) (fun y => y.property.1)
  have hJ : Continuous (fun y : Y => P.j y.val) :=
    post_on P.continuous_j hy (fun y => y.property.1)
  have hg : Continuous (fun y : Y => P.j (F.symm y).2.val) := by
    have he : (fun y : Y => P.j (F.symm y).2.val) =
        (fun y : Y => T.G (P.e (f y.val),P.j y.val)) := funext back
    rw [he]
    exact post_on T.inverseSmooth.continuousOn (hq.prodMk hJ)
      (fun y => ⟨y.property.2,y.val,y.property.1,rfl,rfl⟩)
  have hin : Continuous (fun y : Y => (F.symm y).2.val) := by
    have hzero : Continuous (fun _ : Y => (0 : Base d)) := continuous_const
    have hh : Continuous (fun y : Y => P.decode (0,P.j (F.symm y).2.val)) :=
      post_on P.continuous_decode (hzero.prodMk hg) (fun y => point (F.symm y).2)
    have he : (fun y : Y => (F.symm y).2.val) =
        (fun y : Y => P.decode (0,P.j (F.symm y).2.val)) := by
      funext y
      let x := (F.symm y).2
      have hx' : f x.val ∈ P.e.source := by
        rw [x.property]
        exact P.mem
      have hr := P.recover x.val hx'
      rw [x.property,P.center] at hr
      exact hr.symm
    rw [he]
    exact hh
  exact ⟨⟨F,over,base,hout,hin.subtype_mk (fun y => (F.symm y).2.property)⟩⟩

theorem marking_exists (f : X → S) (A : SmoothProjectiveCurves f)
    (s : S) :
    ∃ U : Set S, IsOpen U ∧ s ∈ U ∧ U ⊆ (A.localChart s).e.source ∧
      Nonempty (Marking f s U) := by
  obtain ⟨r,_,_,hu,hs,T,F,hF⟩ := smoothRadialAnyGenus f A s
  exact ⟨(A.localChart s).neighborhood r,hu,hs,fun _ h => h.1,
    radialMarking A (A.localChart s) hs T F hF⟩

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Pull back to the chosen model fiber, then undo the coordinate on the
new fiber. This is the fiber coordinate correction C_v⁻¹ composed with C. -/
def move (L : LieCharts G) (M : Marking f s U) (z : Moduli L f)
    (h : z.1 ∈ U) (v : ↥U) : Moduli L f :=
  ⟨v.val,pullClass L (M.between v ⟨z.1,h⟩) z.2⟩

theorem move_back (L : LieCharts G) (M : Marking f s U) (z : Moduli L f)
    (h : z.1 ∈ U) (v : ↥U) :
    move L M (move L M z h v) v.property ⟨z.1,h⟩ = z := by
  let a : ↥U := ⟨z.1,h⟩
  have he := pullClass_cancel L (M.between v a) (M.between a v) (M.roundTrip a v) z.2
  exact congrArg (fun q : FlatClass L (CurveFiber f z.1) => (⟨z.1,q⟩ : Moduli L f)) he

theorem move_fixed (L : LieCharts G) (M : Marking f s U) (z : Moduli L f)
    (h : z.1 ∈ U) : move L M z h ⟨z.1,h⟩ = z := by
  let a : ↥U := ⟨z.1,h⟩
  have he := pullClass_self L (M.between a a) (fun x => (M.fiber a).apply_symm_apply x) z.2
  exact congrArg (fun q : FlatClass L (CurveFiber f z.1) => (⟨z.1,q⟩ : Moduli L f)) he

/-- Holomorphic dependence of marked flat classes on both the original
class and the new base point. The auxiliary parameter in the invariant
function test is what permits the new base point to vary. -/
theorem move_analytic (L : LieCharts G) (A : SmoothProjectiveCurves f)
    (M : Marking f s U) (hU : IsOpen U) (P : Parameter) (q : P.Pts → Moduli L f)
    (hq : AnalyticPlots L A P q) (h : ∀ t, (q t).1 ∈ U) (v : P.Pts → ↥U)
    (hv : BasePlot A P (fun t => (v t).val)) :
    AnalyticPlots L A P (fun t => move L M (q t) (h t) (v t)) := by
  have ho : PlotOpen (Families L A) {z : Moduli L f | z.1 ∈ U} :=
    fun _ _ hd => hU.preimage hd.1.1
  have hsub := Saturated.restrict (families_stable L A) ho hq.2 h
  refine ⟨hv,?_⟩
  refine Saturated.mapWith (s := Families L A) hsub
    (fun t z => move L M z.val z.property (v t)) ?_
  intro D k hk d hd
  refine ⟨BasePlot.precomp hv hk,?_⟩
  intro E j hj
  let a : E.Pts → ↥U := fun t => v (k (j t))
  let b : E.Pts → ↥U := fun t => ⟨(d (j t)).val.1,(d (j t)).property⟩
  have hb := hd.1.1.comp hj.1
  exact pullFamily L f E (fun t => (a t).val) (fun t => (b t).val)
    (fun t => M.between (a t) (b t))
    (M.continuous_along E a b hb)
    (fun t => (d (j t)).val.2) (hd.2 E j hj)

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

end

/-
Nonlinear harmonic bundles, line 2841, the local de Rham chart used in
the proof of Lemma 6.31. The relative analytic comparison is performed
in horizontal frames. After taking the smooth locus we use the inverse
of the distinguished fiber coordinate to normalize the product chart.
-/

noncomputable section

open Set
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
  [Group G] [TopologicalSpace G]

section Construction

variable {f : X → S} {s : S} {U V W : Set S}

abbrev Over (L : LieCharts G) (f : X → S) (V : Set S) :=
  {z : Moduli L f // z.1 ∈ V}

abbrev patchPlots (L : LieCharts G) (A : SmoothProjectiveCurves f) (V : Set S) :=
  inducedPlots (AnalyticPlots L A) (fun z : Over L f V => z.val)

private def mapPatch (L : LieCharts G) (M : Marking f s U)
    (hV : V ⊆ U) (hW : W ⊆ U) (c : ↥V → ↥W) (z : Over L f V) : Over L f W :=
  let w := c ⟨z.val.1,z.property⟩
  ⟨move L M z.val (hV z.property) ⟨w.val,hW w.property⟩,w.property⟩

private theorem mapPatch_cancel (L : LieCharts G) (M : Marking f s U)
    (hV : V ⊆ U) (hW : W ⊆ U) (c : ↥V → ↥W) (d : ↥W → ↥V)
    (h : ∀ a, d (c a) = a) (z : Over L f V) :
    mapPatch L M hW hV d (mapPatch L M hV hW c z) = z := by
  let a : ↥V := ⟨z.val.1,z.property⟩
  let b : ↥U := ⟨(c a).val,hW (c a).property⟩
  let i : ↥V → ↥U := fun t => ⟨t.val,hV t.property⟩
  apply Subtype.ext
  change move L M (move L M z.val (hV z.property) b) b.property (i (d (c a))) = z.val
  rw [h a]
  exact move_back L M z.val (hV z.property) b

private theorem mapPatch_analytic (L : LieCharts G) (A : SmoothProjectiveCurves f)
    (M : Marking f s U) (hU : IsOpen U) (hV : V ⊆ U) (hW : W ⊆ U)
    (c : ↥V → ↥W) (hc : BaseMap A V W c) :
    ∀ (P : Parameter) (q : P.Pts → Over L f V), patchPlots L A V P q →
      patchPlots L A W P (fun t => mapPatch L M hV hW c (q t)) := by
  intro P q hq
  let a : P.Pts → ↥V := fun t => ⟨(q t).val.1,(q t).property⟩
  let b : P.Pts → ↥U := fun t => ⟨(c (a t)).val,hW (c (a t)).property⟩
  exact move_analytic L A M hU P (fun t => (q t).val) hq
    (fun t => hV (q t).property) b (hc P a hq.1)

/-- Regularity is preserved by change of fiber. We translate the base in
a coordinate neighborhood and use the induced analytic equivalence of
open parts of the full moduli. This proves preservation of the actual
smooth locus before restricting the product chart. -/
theorem move_regular (L : LieCharts G) (A : SmoothProjectiveCurves f)
    (M : Marking f s U) (hU : IsOpen U) (hs : U ⊆ (A.localChart s).e.source)
    (z : Moduli L f) (hz : z.1 ∈ U) (v : ↥U)
    (hr : RegularPoint (AnalyticPlots L A) z) :
    RegularPoint (AnalyticPlots L A) (move L M z hz v) := by
  obtain ⟨V,W,hV,hVU,hW,hWU,hzV,c,hc,hf,hb⟩ :=
    translatedPatches A s hU hs ⟨z.1,hz⟩ v
  let E : Over L f V ≃ Over L f W := {
    toFun := mapPatch L M hVU hWU c
    invFun := mapPatch L M hWU hVU c.symm
    left_inv := mapPatch_cancel L M hVU hWU c c.symm c.symm_apply_apply
    right_inv := mapPatch_cancel L M hWU hVU c.symm c c.apply_symm_apply }
  have ov : PlotOpen (AnalyticPlots L A) {q : Moduli L f | q.1 ∈ V} :=
    fun _ _ h => hV.preimage h.1.1
  have ow : PlotOpen (AnalyticPlots L A) {q : Moduli L f | q.1 ∈ W} :=
    fun _ _ h => hW.preimage h.1.1
  let zv : Over L f V := ⟨z,hzV⟩
  have hv : RegularPoint (patchPlots L A V) zv := RegularPoint.restrict ov zv hr
  have hw : RegularPoint (patchPlots L A W) (E zv) :=
    RegularPoint.transfer E (mapPatch_analytic L A M hU hVU hWU c hf)
      (mapPatch_analytic L A M hU hWU hVU c.symm hb) hv
  have ht := RegularPoint.of_open (analytic_stable L A) ow (E zv) hw
  let w : ↥U := ⟨(c ⟨z.1,hzV⟩).val,hWU (c ⟨z.1,hzV⟩).property⟩
  have he : (E zv).val = move L M z hz v :=
    congrArg (move L M z hz) (show w = v from Subtype.ext hc)
  rw [he] at ht
  exact ht

abbrev LocalPart (L : LieCharts G) (A : SmoothProjectiveCurves f) (U : Set S) :=
  {z : DeRham L A // deRhamProjection L A z ∈ U}

abbrev ActualFiber (L : LieCharts G) (A : SmoothProjectiveCurves f) (s : S) :=
  {z : DeRham L A // deRhamProjection L A z = s}

def fiberIn (L : LieCharts G) (A : SmoothProjectiveCurves f) (hs : s ∈ U)
    (y : ActualFiber L A s) : LocalPart L A U := by
  refine ⟨y.val,?_⟩
  rw [y.property]
  exact hs

/-- Biholomorphy in analytic parameters. The source and fiber have their
induced analytic structures and a parameter in the product is a pair of
holomorphic parameters. Both maps of the equivalence are tested. -/
def Biholomorphic (L : LieCharts G) (A : SmoothProjectiveCurves f) (U : Set S) (s : S)
    (B : LocalPart L A U ≃ (↥U × ActualFiber L A s)) : Prop :=
  (∀ (P : Parameter) (q : P.Pts → LocalPart L A U),
    AnalyticPlots L A P (fun t => (q t).val.val) →
      BasePlot A P (fun t => (B (q t)).1.val) ∧
      AnalyticPlots L A P (fun t => (B (q t)).2.val.val)) ∧
  ∀ (P : Parameter) (b : P.Pts → ↥U) (q : P.Pts → ActualFiber L A s),
    BasePlot A P (fun t => (b t).val) →
    AnalyticPlots L A P (fun t => (q t).val.val) →
    AnalyticPlots L A P (fun t => (B.symm (b t,q t)).val.val)

structure MarkedNeighborhood (A : SmoothProjectiveCurves f) (s : S) where
  domain : Set S
  isOpen : IsOpen domain
  mem : s ∈ domain
  source : domain ⊆ (A.localChart s).e.source
  marking : Marking f s domain

variable {A : SmoothProjectiveCurves f}

private def shiftPoint (L : LieCharts G) (N : MarkedNeighborhood A s)
    (z : DeRham L A) (h : deRhamProjection L A z ∈ N.domain) (v : ↥N.domain) :
    DeRham L A :=
  ⟨move L N.marking z.val h v,
    move_regular L A N.marking N.isOpen N.source z.val h v z.property⟩

/-- The correction by the inverse central coordinate is included in
`move`. Consequently the target is the actual distinguished fiber. -/
private def normalized (L : LieCharts G) (N : MarkedNeighborhood A s) :
    LocalPart L A N.domain ≃ (↥N.domain × ActualFiber L A s) where
  toFun z := (⟨deRhamProjection L A z.val,z.property⟩,
    ⟨shiftPoint L N z.val z.property ⟨s,N.mem⟩,rfl⟩)
  invFun p := ⟨shiftPoint L N p.2.val (fiberIn L A N.mem p.2).property p.1,p.1.property⟩
  left_inv := by
    intro z
    apply Subtype.ext
    apply Subtype.ext
    exact move_back L N.marking z.val.val z.property ⟨s,N.mem⟩
  right_inv := by
    rintro ⟨u,y⟩
    apply Prod.ext
    · exact Subtype.ext rfl
    · apply Subtype.ext
      apply Subtype.ext
      let h := (fiberIn L A N.mem y).property
      have he : (⟨s,N.mem⟩ : ↥N.domain) = ⟨y.val.val.1,h⟩ := Subtype.ext y.property.symm
      change move L N.marking (move L N.marking y.val.val h u) u.property ⟨s,N.mem⟩ =
        y.val.val
      rw [he]
      exact move_back L N.marking y.val.val h u

private theorem normalized_hol (L : LieCharts G) (N : MarkedNeighborhood A s) :
    Biholomorphic L A N.domain s (normalized L N) := by
  constructor
  · intro P q hq
    refine ⟨hq.1,?_⟩
    exact move_analytic L A N.marking N.isOpen P (fun t => (q t).val.val) hq
      (fun t => (q t).property) (fun _ => ⟨s,N.mem⟩) (BasePlot.const A P s)
  · intro P b q hb hq
    exact move_analytic L A N.marking N.isOpen P (fun t => (q t).val.val) hq
      (fun t => (fiberIn L A N.mem (q t)).property) b hb

private theorem normalized_fixed (L : LieCharts G) (N : MarkedNeighborhood A s)
    (y : ActualFiber L A s) :
    normalized L N (fiberIn L A N.mem y) = (⟨s,N.mem⟩,y) := by
  apply Prod.ext
  · exact Subtype.ext y.property
  · apply Subtype.ext
    apply Subtype.ext
    let h := (fiberIn L A N.mem y).property
    have he : (⟨s,N.mem⟩ : ↥N.domain) = ⟨y.val.val.1,h⟩ := Subtype.ext y.property.symm
    change move L N.marking y.val.val h ⟨s,N.mem⟩ = y.val.val
    rw [he]
    exact move_fixed L N.marking y.val.val h

end Construction

/-- The local holomorphic de Rham trivialization in the proof of Lemma
6.31, normalized on the entire fiber over the specified point. The
marking acts on flat connections for any structure group with the given
complex Lie charts, so the semisimplicity hypothesis is retained without
being needed in the marking argument. -/
theorem normalizedInFrames (f : X → S) (A : SmoothProjectiveCurves f)
    (_genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    [T2Space G] [ConnectedSpace G] (L : LieCharts G) (_hsemi : SemisimpleGroup G)
    (s : S) :
    ∃ U : Set S, IsOpen U ∧ ∃ hs : s ∈ U,
      ∃ B : LocalPart L A U ≃ (↥U × ActualFiber L A s),
        Biholomorphic L A U s B ∧
        (∀ z : LocalPart L A U, (B z).1.val = deRhamProjection L A z.val) ∧
        ∀ y : ActualFiber L A s, B (fiberIn L A hs y) = (⟨s,hs⟩,y) := by
  obtain ⟨U,hU,hs,hsource,⟨M⟩⟩ := marking_exists f A s
  let N : MarkedNeighborhood A s := ⟨U,hU,hs,hsource,M⟩
  exact ⟨N.domain,N.isOpen,N.mem,normalized L N,normalized_hol L N,
    fun _ => rfl,normalized_fixed L N⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end
