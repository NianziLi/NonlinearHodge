import ComplexFiberBundle.Geometry.HodgeVariation.ClassifyingType

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
open Marked
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S G Z κ η Δ E ι α B : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace B]
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {V : Δ → Type*} [∀ i, TopologicalSpace (V i)]


universe u

/-- All the actual smooth models using the same chart space and index
type. The total space and its topology are not fixed. -/
structure SmoothModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ι : Type*) (D : Charts S (Fin 2 → ℝ) κ) (H : Charts G Z η) where
  Total : Type u
  [top : TopologicalSpace Total]
  A : Atlas Total E S G ι
  pr : Principal A D H

namespace SmoothModel

instance (P : SmoothModel E ι D H) : TopologicalSpace P.Total := P.top

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

abbrev Labels (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ι : Type*) (D : Charts S (Fin 2 → ℝ) κ) (hg : ComplexSemisimple H e) :=
  ↥(Set.range (fun p : SmoothModel.{u} E ι D H => Model.label hg (toModel p.pr)))

def rep {hg : ComplexSemisimple H e} (δ : Labels.{u} E ι D hg) : SmoothModel.{u} E ι D H :=
  Classical.choose δ.property

theorem rep_class {hg : ComplexSemisimple H e} (δ : Labels.{u} E ι D hg) :
    Model.label hg (toModel (rep δ).pr) = δ.val := Classical.choose_spec δ.property

theorem separated {hg : ComplexSemisimple H e} (δ δ' : Labels.{u} E ι D hg)
    (hi : SmoothIsom (rep δ).A (rep δ').A) : δ = δ' := by
  apply Subtype.ext
  exact (rep_class δ).symm.trans (((Model.label_iff_isom hg _ _).2 hi).trans (rep_class δ'))

theorem exhaustive (hg : ComplexSemisimple H e) (P : SmoothModel.{u} E ι D H) :
    ∃! δ : Labels.{u} E ι D hg, SmoothIsom P.A (rep δ).A := by
  let δ : Labels.{u} E ι D hg := ⟨Model.label hg (toModel P.pr),P,rfl⟩
  refine ⟨δ,(Model.label_iff_isom hg (toModel P.pr) (toModel (rep δ).pr)).1
    (rep_class δ).symm,?_⟩
  intro i hi
  exact Subtype.ext ((rep_class i).symm.trans
    ((Model.label_iff_isom hg (toModel P.pr) (toModel (rep i).pr)).2 hi).symm)

end SmoothModel

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
end
