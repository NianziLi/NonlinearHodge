import ComplexFiberBundle.Geometry.ParallelTransport.CompleteFromHorizontalProducts
import ComplexFiberBundle.Geometry.Suspension.SuspensionAtlasLifts

/-! # The standard differential connection on a holomorphic suspension -/

noncomputable section
set_option quotPrecheck false

open CategoryTheory Set Filter Topology
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.Suspension.DeckAtlas

open FlatCharts

universe u
variable {B Y : ComplexManifold.{u}} {E Γ : Type u}
  [TopologicalSpace E] [Group Γ] [MulAction Γ E] [MulAction Γ Y.carrier]
  [TopologicalSpace Γ] [DiscreteTopology Γ] [ContinuousConstSMul Γ Y.carrier] [Nonempty Y.carrier]
  {p : E → B.carrier} {inv : ∀ a : Γ, ∀ e : E, p (a • e) = p e}
  (D : DeckAtlas p inv) (hp : Continuous p)
  (hol : ∀ a : Γ, ContMDiff 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) ⊤ (fun y : Y.carrier => a • y))

local notation "T" => Total Γ E Y.carrier
local notation "π" => project (Y := Y.carrier) p inv
local notation "IB" => 𝓘(ℂ,B.model)
local notation "IP" => ModelWithCorners.prod IB 𝓘(ℂ,Y.model)
local notation "IT" => 𝓘(ℂ,B.model × Y.model)
local notation "SM" => D.complexManifold (M := B) (N := Y) p inv hp hol
local notation "tr(" i ")" => trivialization (Y := Y.carrier) p inv
    (D.chart i) hp (D.domain i).isOpen ⟨i,D.mem i⟩

include hol in
/-- The deck trivializations are holomorphic on their sources. -/
theorem mdifferentiableAt_trivialization (i : B.carrier) (x : T) (hx : x ∈ (tr(i)).source) :
    letI : ChartedSpace (B.model × Y.model) T := D.complexChartedSpace p inv hp
    MDifferentiableAt IT IP (tr(i)) x := by
  letI : ChartedSpace (B.model × Y.model) T := D.complexChartedSpace p inv hp
  rw [modelWithCornersSelf_prod]
  letI : ChartedSpace (ModelProd B.model Y.model) T := D.complexChartedSpace p inv hp
  let j := π x
  let e := tr(i)
  let d := tr(j)
  have hj : x ∈ d.source := d.mem_source.mpr (D.mem j)
  let c := d.toOpenPartialHomeomorph.symm.trans e.toOpenPartialHomeomorph
  have hd : MDifferentiableAt IP IP d x :=
    (D.contMDiffAt_productChart (B := B.model) (V := Y.model) p inv hp x).mdifferentiableAt (by simp)
  have hc : d x ∈ c.source := ⟨d.toOpenPartialHomeomorph.map_source hj,by
    change d.toOpenPartialHomeomorph.symm (d x) ∈ e.source
    exact (show d.toOpenPartialHomeomorph.symm (d x) = x from
      d.toOpenPartialHomeomorph.left_inv hj).symm ▸ hx⟩
  have h := (contMDiffOn_changeChart (B := B.model) (V := Y.model) p inv (D.chart i) (D.chart j) hp
    ⟨i,D.mem i⟩ ⟨j,D.mem j⟩ hol).contMDiffAt (c.open_source.mem_nhds hc)
  apply ((h.mdifferentiableAt (by simp)).comp x hd).congr_of_eventuallyEq
  filter_upwards [d.open_source.mem_nhds hj] with z hz
  change e z = e (d.toOpenPartialHomeomorph.symm (d z))
  exact congrArg e (show d.toOpenPartialHomeomorph.symm (d z) = z from
    d.toOpenPartialHomeomorph.left_inv hz).symm

include hol in
/-- The inverses of deck trivializations are holomorphic on their targets. -/
theorem mdifferentiableAt_trivialization_symm (i : B.carrier) (w : B.carrier × Y.carrier)
    (hw : w ∈ (tr(i)).target) :
    letI : ChartedSpace (B.model × Y.model) T := D.complexChartedSpace p inv hp
    MDifferentiableAt IP IT (tr(i)).toOpenPartialHomeomorph.symm w := by
  letI : ChartedSpace (B.model × Y.model) T := D.complexChartedSpace p inv hp
  rw [modelWithCornersSelf_prod]
  letI : ChartedSpace (ModelProd B.model Y.model) T := D.complexChartedSpace p inv hp
  let e := tr(i)
  let x := e.toOpenPartialHomeomorph.symm w
  let j := π x
  let d := tr(j)
  have hj : x ∈ d.source := d.mem_source.mpr (D.mem j)
  let c := e.toOpenPartialHomeomorph.symm.trans d.toOpenPartialHomeomorph
  have hc : w ∈ c.source := ⟨hw,hj⟩
  have hd : MDifferentiableAt IP IP d.toOpenPartialHomeomorph.symm (c w) :=
    (D.contMDiffAt_productChart_symm (B := B.model) (V := Y.model) p inv hp x).mdifferentiableAt (by simp)
  have h := (contMDiffOn_changeChart (B := B.model) (V := Y.model) p inv (D.chart j) (D.chart i) hp
    ⟨j,D.mem j⟩ ⟨i,D.mem i⟩ hol).contMDiffAt (c.open_source.mem_nhds hc)
  apply (hd.comp w (h.mdifferentiableAt (by simp))).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hc] with z hz
  exact (d.toOpenPartialHomeomorph.left_inv hz.2).symm

/-- In the suspension, the horizontal lift is the derivative at the base
point of the section with constant deck-chart fiber coordinate. -/
def suspensionLift (x : (SM).carrier) :
    letI : ChartedSpace (B.model × Y.model) T := D.complexChartedSpace p inv hp
    TangentSequence.HorizontalLift (E := B.model × Y.model) (B := B.model) π x := by
  letI : ChartedSpace (B.model × Y.model) T := D.complexChartedSpace p inv hp
  let b := π x
  let e := tr(b)
  have h₀ : b ∈ e.baseSet := D.mem b
  have hx : x ∈ e.source := e.mem_source.mpr h₀
  let s (r : B.carrier) := e.toOpenPartialHomeomorph.symm (r,(e x).2)
  have hf := (D.holomorphicProjection (M := B) (N := Y) p inv hp hol).holomorphic x
  refine TangentSequence.splittingOfLocalSection ⟨s,e.symm_apply_mk_proj hx,?_,?_⟩ hf
  · exact (D.mdifferentiableAt_trivialization_symm hp hol b (b,(e x).2) (e.mem_target.mpr h₀)).comp b
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  · filter_upwards [e.open_baseSet.mem_nhds h₀] with r hr
    exact e.proj_symm_apply' hr

/-- Every deck chart computes the same lift, because the deck change is
locally constant in the base. -/
def suspensionHorizontalProducts :
    HorizontalProducts SM B Y π (D.suspensionLift hp hol) B.carrier where
  chart i := tr(i)
  indexAt := id
  covers := D.mem
  forward := D.mdifferentiableAt_trivialization hp hol
  inverse := D.mdifferentiableAt_trivialization_symm hp hol
  horizontal i b hb y v := by
    letI : ChartedSpace (B.model × Y.model) T := D.complexChartedSpace p inv hp
    let e := tr(i)
    let d := tr(b)
    let x := e.toOpenPartialHomeomorph.symm (b,y)
    have proj : π x = b := e.proj_symm_apply' hb
    let q : B.carrier → T := fun r => e.toOpenPartialHomeomorph.symm (r,y)
    let s : B.carrier → T := fun r => d.toOpenPartialHomeomorph.symm (r,(d x).2)
    have h : mfderiv IB IT s b v = (D.suspensionLift hp hol x).val v := by
      unfold suspensionLift
      simp only [TangentSequence.splittingOfLocalSection]
      change mfderiv IB IT s b v = mfderiv IB IT
        (fun r => (tr(π x)).toOpenPartialHomeomorph.symm (r,((tr(π x)) x).2)) (π x) v
      rw [proj]
    let W := D.domain b ⊓ D.domain i
    let z : W := ⟨b,D.mem b,hb⟩
    let a := deckTransition p inv (D.chart b) (D.chart i) z
    let U : Set W := (deckTransition p inv (D.chart b) (D.chart i)) ⁻¹' {a}
    have oU : IsOpen U := (isOpen_discrete _).preimage
      (continuous_deckTransition p inv (D.chart b) (D.chart i))
    have o : IsOpen (Subtype.val '' U) := W.isOpen.isOpenEmbedding_subtypeVal.isOpenMap U oU
    have near : ∀ᶠ r in 𝓝 b, r ∈ Subtype.val '' U := o.mem_nhds ⟨z,rfl,rfl⟩
    have baseLabel : (d x).2 = a⁻¹ • y :=
      congrArg Prod.snd (changeChart_apply p inv (D.chart b) (D.chart i) hp
        ⟨b,D.mem b⟩ ⟨i,D.mem i⟩ z y)
    have germ : q =ᶠ[𝓝 b] s := by
      filter_upwards [near] with r hr
      obtain ⟨w,hw,rfl⟩ := hr
      have eq := changeChart_apply p inv (D.chart b) (D.chart i) hp
        ⟨b,D.mem b⟩ ⟨i,D.mem i⟩ w y
      have hw' : deckTransition p inv (D.chart b) (D.chart i) w = a := hw
      change d (q w.val) = (w.val, (deckTransition p inv (D.chart b) (D.chart i) w)⁻¹ • y) at eq
      rw [hw',← baseLabel] at eq
      have src : q w.val ∈ d.source := d.mem_source.mpr (by
        change π (q w.val) ∈ D.domain b
        rw [show π (q w.val) = w.val from e.proj_symm_apply' w.property.2]
        exact w.property.1)
      exact (d.toOpenPartialHomeomorph.left_inv src).symm.trans (congrArg d.toOpenPartialHomeomorph.symm eq)
    change mfderiv IB IT q b v = _
    rw [germ.mfderiv_eq]
    exact h

/-- The holonomy suspension is a complete geometric flat bundle. -/
def completeSuspension : CompleteBundle B :=
  (D.suspensionHorizontalProducts hp hol).toCompleteBundle
    (D.holomorphicProjection (M := B) (N := Y) p inv hp hol).holomorphic

end NonlinearHodge.PaperGeometry.Suspension.DeckAtlas
