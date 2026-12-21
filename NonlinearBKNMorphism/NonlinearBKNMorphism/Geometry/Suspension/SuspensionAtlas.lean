import NonlinearBKNMorphism.Geometry.Suspension.SuspensionManifold

/-! # The suspension quotient as a complex manifold -/

open Set Topology TopologicalSpace
open scoped Manifold
noncomputable section

namespace NonlinearHodge.PaperGeometry.Suspension

variable {S E Γ Y : Type*} [Group Γ] [MulAction Γ E] [MulAction Γ Y]
  [TopologicalSpace S] [TopologicalSpace E] [TopologicalSpace Y]
  [TopologicalSpace Γ] [DiscreteTopology Γ] [ContinuousConstSMul Γ Y] [Nonempty Y]
  (p : E → S) (preserve : ∀ g : Γ, ∀ e : E, p (g • e) = p e)

/-- One deck-coordinate chart through each base point. -/
structure DeckAtlas where
  domain : S → Opens S
  mem : ∀ s, s ∈ domain s
  chart : ∀ s, DeckChart p preserve (domain s)

def deckAtlasOfRegularCovering [ContinuousConstSMul Γ E] (cov : IsCoveringMap p)
    (onto : Function.Surjective p) (free : ∀ (a : E) (g h : Γ), g • a = h • a → g = h)
    (transitive : ∀ a b : E, p a = p b → ∃ g : Γ, g • a = b) : DeckAtlas p preserve := by
  have h := exists_deckChart_of_covering p preserve cov onto free transitive
  exact ⟨fun s => ⟨(h s).choose,(h s).choose_spec.2.1⟩,
    fun s => (h s).choose_spec.1, fun s => (h s).choose_spec.2.2.some⟩

variable (hp : Continuous p) (A : DeckAtlas p preserve)
local notation "T" => Total Γ E Y

def DeckAtlas.productChart (s : S) : OpenPartialHomeomorph T (S × Y) :=
  (trivialization p preserve (A.chart s) hp (A.domain s).isOpen ⟨s,A.mem s⟩).toOpenPartialHomeomorph

def DeckAtlas.productChartedSpace : ChartedSpace (S × Y) T where
  atlas := range (A.productChart (Y := Y) p preserve hp)
  chartAt z := A.productChart p preserve hp (project p preserve z)
  mem_chart_source z := by
    apply (trivialization p preserve (A.chart (project p preserve z)) hp _ _).mem_source.mpr
    exact A.mem _
  chart_mem_atlas z := ⟨_, rfl⟩

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [ChartedSpace B S] [ChartedSpace V Y]
local notation "I" => ModelWithCorners.prod 𝓘(ℂ,B) 𝓘(ℂ,V)

def DeckAtlas.complexChartedSpace : ChartedSpace (ModelProd B V) T :=
  letI := A.productChartedSpace (Y := Y) p preserve hp
  ChartedSpace.comp (ModelProd B V) (S × Y) T

private def holomorphicChanges : Pregroupoid (S × Y) where
  property f s := ContMDiffOn I I ⊤ f s
  comp hf hg _ _ _ := hg.comp (hf.mono inter_subset_left) (fun _ h => h.2)
  id_mem := contMDiff_id.contMDiffOn
  locality _ h := contMDiffOn_of_locally_contMDiffOn h
  congr _ e hf := hf.congr e

variable [IsManifold 𝓘(ℂ,B) ⊤ S] [IsManifold 𝓘(ℂ,V) ⊤ Y]

set_option maxHeartbeats 1400000 in
/-- The holomorphic action on the fiber and the discrete deck action on
the covering give the complex manifold atlas on the diagonal orbit space. -/
theorem DeckAtlas.isManifold
    (hol : ∀ g : Γ, ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) ⊤ (fun y : Y => g • y)) :
    letI : ChartedSpace (ModelProd B V) T := A.complexChartedSpace (Y := Y) p preserve hp
    IsManifold I ⊤ T := by
  letI := A.productChartedSpace (Y := Y) p preserve hp
  let G := (holomorphicChanges (S := S) (Y := Y) (B := B) (V := V)).groupoid
  letI : @HasGroupoid (S × Y) _ T _ (A.productChartedSpace p preserve hp) G := by
    constructor
    intro e e' he he'
    change e ∈ range (A.productChart (Y := Y) p preserve hp) at he
    change e' ∈ range (A.productChart (Y := Y) p preserve hp) at he'
    obtain ⟨s, rfl⟩ := he
    obtain ⟨t, rfl⟩ := he'
    exact ⟨contMDiffOn_changeChart p preserve (A.chart t) (A.chart s) hp
        ⟨t,A.mem t⟩ ⟨s,A.mem s⟩ hol,
      contMDiffOn_changeChart p preserve (A.chart s) (A.chart t) hp
        ⟨s,A.mem s⟩ ⟨t,A.mem t⟩ hol⟩
  letI : ChartedSpace (ModelProd B V) T := ChartedSpace.comp (ModelProd B V) (S × Y) T
  refine { StructureGroupoid.HasGroupoid.comp (G₁ := contDiffGroupoid ⊤ I) (H₃ := T) G ?_ with }
  intro e he
  rw [isLocalStructomorphOn_contDiffGroupoid_iff]
  exact he

end NonlinearHodge.PaperGeometry.Suspension
