import ComplexFiberBundle.Geometry.HodgeVariation.SmoothPrincipalGauge

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
set_option maxHeartbeats 2400000
variable {S G Z κ η : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]

open Presentation
universe u v w

/-- Actual smooth principal bundles, without a fixed total space,
a fixed atlas of the total space, or a fixed numbering of its charts. -/
structure Model (D : Charts S (Fin 2 → ℝ) κ) (H : Charts G Z η) where
  Total : Type u
  E : Type v
  Idx : Type w
  [top : TopologicalSpace Total]
  [norm : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  A : Atlas Total E S G Idx
  pr : Principal A D H

section
variable {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η}
instance (P : Model D H) : TopologicalSpace P.Total := P.top
instance (P : Model D H) : NormedAddCommGroup P.E := P.norm
instance (P : Model D H) : NormedSpace ℝ P.E := P.space
end

variable {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
  [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

namespace Model

def classOf (hg : ComplexSemisimple H e) (P : Model.{u,v,w} D H) : BundleType D hg :=
  typeOf hg (ofPrincipal P.pr)

/-- Only classes of actual principal bundles occur. -/
abbrev Index (D : Charts S (Fin 2 → ℝ) κ) (hg : ComplexSemisimple H e) :=
  ↥(Set.range (classOf.{u,v,w} (D := D) hg))

def label (hg : ComplexSemisimple H e) (P : Model.{u,v,w} D H) : Index.{u,v,w} D hg :=
  ⟨classOf hg P,P,rfl⟩

def representative {hg : ComplexSemisimple H e} (δ : Index.{u,v,w} D hg) : Model.{u,v,w} D H :=
  Classical.choose δ.property

theorem label_representative (hg : ComplexSemisimple H e) (δ : Index.{u,v,w} D hg) :
    label hg (representative δ) = δ :=
  Subtype.ext (Classical.choose_spec δ.property)

theorem label_eq_iff (hg : ComplexSemisimple H e) (P Q : Model.{u,v,w} D H) :
    label hg P = label hg Q ↔ (ofPrincipal P.pr).Related (ofPrincipal Q.pr) := by
  exact Subtype.ext_iff.trans (typeOf_eq_iff hg)

end Model

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
set_option maxHeartbeats 2400000
variable {S G Z κ η : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]

universe u v w
variable {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
  [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

namespace Model

theorem label_iff_isom (hg : ComplexSemisimple H e) (P Q : Model.{u,v,w} D H) :
    label hg P = label hg Q ↔ SmoothIsom P.A Q.A :=
  (label_eq_iff hg P Q).trans (related_iff_smoothIsom hg P.pr Q.pr)

/-- Every actual smooth bundle is isomorphic to the chosen representative
for exactly one label. -/
theorem unique_representative (hg : ComplexSemisimple H e) (P : Model.{u,v,w} D H) :
    ∃! δ : Index.{u,v,w} D hg, SmoothIsom P.A (representative δ).A := by
  refine ⟨label hg P,(label_iff_isom hg _ _).mp (label_representative hg _).symm,?_⟩
  intro δ h
  exact ((label_iff_isom hg _ _).mpr h |>.trans (label_representative hg δ)).symm

/-- For an externally supplied list, bijectivity is equivalent to
exhaustivity and absence of duplicates up to actual smooth isomorphism. -/
theorem labels_iff {Δ : Type*} (hg : ComplexSemisimple H e)
    (R : Δ → Model.{u,v,w} D H) :
    Function.Bijective (fun i => label hg (R i)) ↔
      (∀ i j, SmoothIsom (R i).A (R j).A → i = j) ∧
      (∀ P : Model.{u,v,w} D H, ∃ i, SmoothIsom (R i).A P.A) := by
  constructor
  · rintro ⟨hi,hs⟩
    refine ⟨fun i j h => hi ((label_iff_isom hg _ _).2 h),fun P => ?_⟩
    obtain ⟨i,h⟩ := hs (label hg P)
    exact ⟨i,(label_iff_isom hg _ _).1 h⟩
  · rintro ⟨hi,hs⟩
    refine ⟨fun i j h => hi i j ((label_iff_isom hg _ _).1 h),fun δ => ?_⟩
    obtain ⟨i,h⟩ := hs (representative δ)
    exact ⟨i,((label_iff_isom hg _ _).2 h).trans (label_representative hg δ)⟩

theorem no_duplicates (hg : ComplexSemisimple H e) (i j : Index.{u,v,w} D hg) :
    SmoothIsom (representative i).A (representative j).A ↔ i = j := by
  rw [← label_iff_isom hg,label_representative,label_representative]

end Model

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
end
