import ComplexFiberBundle.Geometry.HodgeVariation.SliceOrbifoldRegular

noncomputable section
open Set Filter
open scoped Topology Classical ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal.FiniteSlices
open Marked Marked.FamilyParam
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u
variable {X : Type*} (O : FiniteSlices.{u} X)

open private pin_mem pin_open pin_hol from ComplexFiberBundle.Geometry.HodgeVariation.AnalyticParameters

section Restriction

variable (V : ∀ i, Set (O.dom i).Pts) (hV : ∀ i, IsOpen (V i))
  (hz : ∀ i, O.center i ∈ V i) (ht : ∀ i g x, x ∈ V i → O.act i g x ∈ V i)

include hV in
private theorem part_open (i : O.I) :
    IsOpen (Subtype.val '' V i : Set (Coord (O.d i))) :=
  (O.op i).isOpenMap_subtype_val (V i) (hV i)

private abbrev D (i : O.I) := paramPart (O.dom i) (V i) (hV i)

private abbrev incl (i : O.I) := pin (O.dom i) (V i) (hV i)

private def restrictAct (i : O.I) (g : O.Γ i) (x : (O.D V hV i).Pts) :
    (O.D V hV i).Pts :=
  ⟨(O.act i g (O.incl V hV i x)).val,_,ht i g _ (pin_mem _ _ (hV i) x),rfl⟩

private theorem act_hol (i : O.I) (g : O.Γ i) :
    ParamHol (O.D V hV i) (O.D V hV i) (O.restrictAct V hV ht i g) := by
  have h := ParamHol.comp (O.hol i g) (pin_hol (O.dom i) (V i) (hV i))
  refine ⟨?_,h.2⟩
  exact (continuous_subtype_val.comp h.1).subtype_mk
    (fun x => (O.restrictAct V hV ht i g x).property)

private theorem overlaps_part (i j : O.I) (W : Set (O.D V hV i).Pts) (hW : IsOpen W) :
    IsOpen {x : (O.D V hV j).Pts |
      ∃ y ∈ W, O.label i y.val = O.label j x.val} := by
  have h := O.overlaps i j (O.incl V hV i '' W) (pin_open _ _ (hV i) W hW)
  have h' := h.preimage (pin_hol (O.dom j) (V j) (hV j)).1
  convert h' using 1
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    exact ⟨_,⟨y,hy,rfl⟩,he⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,he⟩
    exact ⟨y,hy,he⟩

/-- Restrict the atlas to invariant open subsets without changing the group,
indices, ambient coordinates or labels. -/
def restrict : FiniteSlices.{u} X where
  I := O.I
  d := O.d
  U i := Subtype.val '' V i
  op i := O.part_open V hV i
  label := O.label
  zero i := ⟨O.center i,hz i,rfl⟩
  Γ := O.Γ
  grp := O.grp
  finite := O.finite
  act := O.restrictAct V hV ht
  identity i x := Subtype.ext (congrArg (fun z : (O.dom i).Pts => z.val) (O.identity i (O.incl V hV i x)))
  composition i g h x :=
    Subtype.ext (congrArg (fun z : (O.dom i).Pts => z.val) (O.composition i g h (O.incl V hV i x)))
  hol := O.act_hol V hV ht
  origin i g := Subtype.ext (congrArg (fun z : (O.dom i).Pts => z.val) (O.origin i g))
  orbits i x y := by
    rw [show O.label i x.val = O.label i y.val ↔ _ from
      O.orbits i (O.incl V hV i x) (O.incl V hV i y)]
    constructor
    · rintro ⟨g,hg⟩
      exact ⟨g,Subtype.ext (congrArg (fun z : (O.dom i).Pts => z.val) hg)⟩
    · rintro ⟨g,hg⟩
      exact ⟨g,Subtype.ext (congrArg (fun z : (O.D V hV i).Pts => z.val) hg)⟩
  overlaps := O.overlaps_part V hV

end Restriction

section Invariant

variable (W : ∀ i, Set (Coord (O.d i))) (ho : ∀ i, IsOpen (W i)) (hz : ∀ i, 0 ∈ W i)

/-- The invariant part of a collection of neighborhoods of the centers. -/
def kernel (i : O.I) : Set (O.dom i).Pts :=
  ⋂ g : O.Γ i, O.act i g ⁻¹' (Subtype.val ⁻¹' W i)

include ho in
theorem kernel_open (i : O.I) : IsOpen (O.kernel W i) := by
  let _ := O.finite i
  exact isOpen_iInter_of_finite fun g =>
    ((ho i).preimage continuous_subtype_val).preimage (O.hol i g).1

include hz in
theorem kernel_zero (i : O.I) : O.center i ∈ O.kernel W i := by
  refine mem_iInter.mpr fun g => ?_
  change (O.act i g (O.center i)).val ∈ W i
  unfold center
  rw [O.origin i g]
  exact hz i

theorem kernel_stable (i : O.I) (g : O.Γ i) (x) (hx : x ∈ O.kernel W i) :
    O.act i g x ∈ O.kernel W i := by
  let _ := O.grp i
  refine mem_iInter.mpr fun h => ?_
  change (O.act i h (O.act i g x)).val ∈ W i
  rw [← O.composition i h g x]
  exact mem_iInter.mp hx (h * g)

/-- Shrinking uses every translate of each prescribed open neighborhood. -/
def shrink : FiniteSlices.{u} X :=
  O.restrict (O.kernel W) (O.kernel_open W ho) (O.kernel_zero W hz) (O.kernel_stable W)

theorem shrink_sub (i : O.I) : (O.shrink W ho hz).U i ⊆ W i := by
  let _ := O.grp i
  rintro _ ⟨x,hx,rfl⟩
  have h : (O.act i 1 x).val ∈ W i := mem_iInter.mp hx 1
  rwa [O.identity i x] at h

theorem shrink_sub_dom (i : O.I) : (O.shrink W ho hz).U i ⊆ O.U i := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

/-- The ordinary coordinate inclusion of each shrunken uniformizer. -/
def inclusion (i : O.I) (x : ((O.shrink W ho hz).dom i).Pts) : (O.dom i).Pts :=
  ⟨x.val,O.shrink_sub_dom W ho hz i x.property⟩

theorem inclusion_hol (i : O.I) :
    ParamHol ((O.shrink W ho hz).dom i) (O.dom i) (O.inclusion W ho hz i) :=
  pin_hol (O.dom i) (O.kernel W i) (O.kernel_open W ho i)

theorem shrink_maps {T : Parameter} {q : T.Pts → X}
    (hq : (O.shrink W ho hz).maps T q) : O.maps T q := by
  obtain ⟨i,a,ha,rfl⟩ := hq
  exact ⟨i,_,(O.inclusion_hol W ho hz i).comp ha,rfl⟩

theorem shrink_families (r : Plots X) (hr : ParamStable r)
    (h : ∀ i, r (openParam (W i) (ho i)) (fun t => O.label i t.val)) (i : O.I) :
    r ((O.shrink W ho hz).dom i) ((O.shrink W ho hz).w i) := by
  let P := (O.shrink W ho hz).dom i
  let Q := openParam (W i) (ho i)
  let a : P.Pts → Q.Pts := fun x => ⟨x.val,O.shrink_sub W ho hz i x.property⟩
  have ha : ParamHol P Q a := by
    refine ⟨continuous_subtype_val.subtype_mk (fun x => (a x).property), ?_⟩
    intro x
    exact ⟨id,Eventually.of_forall (fun _ => differentiableAt_id),
      Eventually.of_forall (fun _ => rfl)⟩
  exact hr Q P _ a (h i) ha

/-- The transition germs restrict by continuity at their specified points. -/
theorem shrink_overlap (h : O.OverlapHol) : (O.shrink W ho hz).OverlapHol := by
  intro i j p q he
  let R := O.shrink W ho hz
  let inc := O.inclusion W ho hz
  obtain ⟨a,ha,ea,hwa⟩ := h i j (inc i p) (inc j q) he
  let b : (R.dom i).Pts → (O.dom j).Pts := a ∘ inc i
  have hb : ParamAt (R.dom i) (fun t => (b t).val) p :=
    ParamAt.precomp (O.inclusion_hol W ho hz i) p ha
  obtain ⟨g,hg,eg⟩ := hb
  have hp : (b p).val ∈ R.U j := by
    change (a (inc i p)).val ∈ R.U j
    rw [ea]
    exact q.property
  have hc : ContinuousAt (fun t : (R.dom i).Pts => (b t).val) p :=
    (hg.self_of_nhds.continuousAt.comp continuous_subtype_val.continuousAt).congr eg
  let l : (R.dom i).Pts → (R.dom j).Pts :=
    fun t => if h : (b t).val ∈ R.U j then ⟨(b t).val,h⟩ else q
  have el : ∀ᶠ t in 𝓝 p, (l t).val = (b t).val := by
    filter_upwards [hc.eventually ((R.op j).eventually_mem hp)] with t ht
    dsimp only [l]
    split
    · rfl
    · contradiction
  refine ⟨l,⟨g,hg,?_⟩,Subtype.ext (el.self_of_nhds.trans (congrArg (fun z : (O.dom j).Pts => z.val) ea)),?_⟩
  · filter_upwards [eg,el] with t ht hl using ht.trans hl.symm
  · filter_upwards [el,(O.inclusion_hol W ho hz i).1.continuousAt.eventually hwa]
      with t ht hw
    exact (congrArg (O.label j) ht).trans hw

end Invariant

/-- Uniformizers which are genuine families near the centers can be
simultaneously shrunk to an atlas of genuine families. Each remains a
basic plot of the original atlas, and every original center is retained. -/
theorem shrink_uniformizers (r : Plots X) (hr : ParamStable r)
    (h : ∀ i, ∃ W : Set (Coord (O.d i)), ∃ hW : IsOpen W,
      0 ∈ W ∧ W ⊆ O.U i ∧ r (openParam W hW) (fun t => O.label i t.val)) :
    ∃ R : FiniteSlices.{u} X,
      (∀ i, r (R.dom i) (R.w i)) ∧
      (∀ i, ∃ (j : O.I) (a : (R.dom i).Pts → (O.dom j).Pts),
        ParamHol (R.dom i) (O.dom j) a ∧ R.w i = O.w j ∘ a) ∧
      (∀ i, ∃ j, R.label j 0 = O.label i 0) ∧
      (∀ i, ∃ j, R.label j 0 = O.label i 0 ∧
        ∃ W : Set (Coord (O.d i)), ∃ hW : IsOpen W,
          0 ∈ W ∧ W ⊆ O.U i ∧ R.maps (openParam W hW) (fun t => O.label i t.val)) := by
  choose W ho hz _ hf using h
  let R := O.shrink W ho hz
  refine ⟨R,O.shrink_families W ho hz r hr hf,?_,fun i => ⟨i,rfl⟩,?_⟩
  · exact fun i => ⟨i,O.inclusion W ho hz i,O.inclusion_hol W ho hz i,rfl⟩
  · exact fun i => ⟨i,rfl,R.U i,R.op i,R.zero i,O.shrink_sub_dom W ho hz i,R.uniformizer i⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal.FiniteSlices
end
