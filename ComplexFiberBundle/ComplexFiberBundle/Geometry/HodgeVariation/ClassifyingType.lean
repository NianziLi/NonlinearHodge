import ComplexFiberBundle.Geometry.HodgeVariation.ActualSmoothTypes
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedActualTypes
import ComplexFiberBundle.Geometry.HodgeVariation.CompactBundleTypes
import ComplexFiberBundle.Geometry.HodgeVariation.FamilyTypeFrames

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
set_option maxHeartbeats 2400000
variable {S G Z κ η : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w
variable {E : Type v} {ι : Type w} {α F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Parameter} {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {V : T.Pts → Type u} [∀ t, TopologicalSpace (V t)]
    {A : ∀ t, Atlas (V t) E S G ι} {c : T.Pts → α → OpenPartialHomeomorph S ℂ}

def toModel {X : Type*} [TopologicalSpace X] {B : Atlas X E S G ι} (h : Principal B D H) :
    Model D H := ⟨X,E,ι,B,h⟩

/-- The smooth trivialization of the underlying marked family of curves
is used only to read the local relative coordinates continuously on the
product and smoothly in each fiber. -/
structure Marking (T : Parameter) (D : Charts S (Fin 2 → ℝ) κ)
    (c : T.Pts → α → OpenPartialHomeomorph S ℂ) : Prop where
  cover : ∀ t x, ∃ i, x ∈ (c t i).source
  op : ∀ i, IsOpen {p : S × T.Pts | p.1 ∈ (c p.2 i).source}
  cont : ∀ i (p : S × T.Pts), p.1 ∈ (c p.2 i).source →
    ContinuousAt (fun q : S × T.Pts => c q.2 i q.1) p
  smooth : ∀ t i j x, x ∈ (c t i).source → x ∈ (D.c j).source →
    ContDiffAt ℝ ∞ ((c t i) ∘ (D.c j).symm) (D.c j x)

variable [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [T2Space S] [CompactSpace S]
    {q : ∀ t, stableClasses (A t) (c t) H e F}

/-- The local constancy is derived from actual frames in the definition
of a classifying family. No labeling or constancy is part of that definition. -/
theorem label_locally_constant (hg : ComplexSemisimple H e)
    (h : ∀ t, Principal (A t) D H) (hc : Marking T D c)
    (hq : Marked.represents (D := T) (X := fun _ => S) F A c H e q) (t₀ : T.Pts) :
    ∀ᶠ t in 𝓝 t₀, Model.label hg (toModel (h t)) = Model.label hg (toModel (h t₀)) := by
  obtain ⟨u,_,fr,hf⟩ := hq
  obtain ⟨B⟩ := family_of_frames h (fun t => (u t).property.1) hf
    hc.cover hc.op hc.cont hc.smooth t₀
  filter_upwards [B.locally_constant hg] with t ht
  exact Subtype.ext ht

theorem type_component_open (hg : ComplexSemisimple H e)
    (h : ∀ t, Principal (A t) D H) (hc : Marking T D c)
    (hq : Marked.represents (D := T) (X := fun _ => S) F A c H e q)
    (δ : Model.Index D hg) :
    IsOpen {t : T.Pts | Model.label hg (toModel (h t)) = δ} := by
  apply isOpen_iff_mem_nhds.mpr
  intro t₀ ht₀
  filter_upwards [label_locally_constant hg h hc hq t₀] with t ht
  exact ht.trans ht₀

/-- The classifying family need not have a prescribed topological type.
The marking transports the labels bijectively. The components and the
compatible isomorphism type are consequences of the family of frames. -/
theorem smoothTypeClassification {Δ Y : Type*} [TopologicalSpace Y]
    (a : Y ≃ₜ S) (hg : ComplexSemisimple H e)
    (R : Δ → Model.{u,v,w} D H) (h : ∀ t, Principal (A t) D H)
    (hc : Marking T D c)
    (hq : Marked.represents (D := T) (X := fun _ => S) F A c H e q) :
    (∀ P : Model.{u,v,w} D H, ∃! δ : Model.Index.{u,v,w} D hg,
      SmoothIsom P.A (Model.representative δ).A) ∧
    (Function.Bijective (fun i => Model.label hg (R i)) ↔
      (∀ i j, SmoothIsom (R i).A (R j).A → i = j) ∧
      (∀ P : Model.{u,v,w} D H, ∃ i, SmoothIsom (R i).A P.A)) ∧
    (∀ P : Model.{u,v,w} D H, markedIndexEquiv a D hg (Model.label hg P) =
      Model.label hg (pullModel a P)) ∧
    (∀ t₀ : T.Pts, ∀ᶠ t in 𝓝 t₀, SmoothIsom (A t) (A t₀) ∧
      Model.label hg (toModel (h t)) = Model.label hg (toModel (h t₀))) ∧
    (∀ δ : Model.Index.{u,v,w} D hg,
      IsOpen {t : T.Pts | Model.label hg (toModel (h t)) = δ}) ∧
    (∀ δ : Model.Index.{u,v,w} (markedSurface a D) hg,
      IsOpen {t : T.Pts | Model.label hg (pullModel a (toModel (h t))) = δ}) := by
  refine ⟨Model.unique_representative hg,Model.labels_iff hg R,markedIndexEquiv_label a hg,
    ?_,type_component_open hg h hc hq,?_⟩
  · intro t₀
    filter_upwards [label_locally_constant hg h hc hq t₀] with t ht
    exact ⟨(Model.label_iff_isom hg _ _).1 ht,ht⟩
  intro δ
  have he :
      {t : T.Pts | Model.label hg (pullModel a (toModel (h t))) = δ} =
      {t : T.Pts | Model.label hg (toModel (h t)) = (markedIndexEquiv a D hg).symm δ} := by
    ext t
    simp only [mem_ofPred_eq,← markedIndexEquiv_label]
    constructor
    · intro hy
      apply (markedIndexEquiv a D hg).injective
      rw [Equiv.apply_symm_apply,hy]
    · intro hy
      rw [hy,Equiv.apply_symm_apply]
  rw [he]
  exact type_component_open hg h hc hq _

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
end
