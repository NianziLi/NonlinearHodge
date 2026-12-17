import ComplexFiberBundle.Geometry.HodgeVariation.OpenHiggsRestriction

noncomputable section
open Set
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.OpenRestriction

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u

/-- A total space and its principal atlas, bundled to allow the total
space itself to be chosen separately on the two sides of a set. -/
structure Model (E S G ι : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace S] where
  Total : Type u
  [top : TopologicalSpace Total]
  A : Atlas Total E S G ι

instance {E S G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace S] (P : Model E S G ι) : TopologicalSpace P.Total := P.top

structure Presentation (E S G ι κ Δ : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace S] where
  bundles : Δ → Model.{u} E S G ι
  c : κ → OpenPartialHomeomorph S ℂ

namespace Presentation

variable {E G ι κ Δ B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : B → Type*} [∀ b, TopologicalSpace (X b)]

def ofAtlas {V : Δ → B → Type u} [∀ d b, TopologicalSpace (V d b)]
    (J : ∀ d b, Atlas (V d b) E (X b) G ι)
    (c : ∀ b, κ → OpenPartialHomeomorph (X b) ℂ)
    (b : B) : Presentation.{u} E (X b) G ι κ Δ where
  bundles d := ⟨V d b,J d b⟩
  c := c b

abbrev atlas (r : ∀ b, Presentation.{u} E (X b) G ι κ Δ) (d : Δ) (b : B) :=
  ((r b).bundles d).A

abbrev charts (r : ∀ b, Presentation.{u} E (X b) G ι κ Δ) (b : B) := (r b).c

variable {U : Set B}
  (i : ∀ t : ↥U, Presentation.{u} E (X t.val) G ι κ Δ)
  (o : ∀ t : ↥(Uᶜ), Presentation.{u} E (X t.val) G ι κ Δ)

/-- Assemble the given local presentation with an arbitrary family of
presentations over the complement. No local constancy is required of the
representatives, and the complement need not be open. -/
def extend (b : B) : Presentation.{u} E (X b) G ι κ Δ := by
  classical
  exact if h : b ∈ U then i ⟨b,h⟩ else o ⟨b,h⟩

theorem extend_inside (t : ↥U) : extend i o t.val = i t := by
  simp [extend,t.property]

theorem extend_outside (t : ↥(Uᶜ)) : extend i o t.val = o t := by
  have h : t.val ∉ U := t.property
  simp [extend,h]

variable [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {Z η : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  (K : Charts G Z η) (k : η) {M : ComplexBase ↥U} {N : ComplexBase B}
  (hU : IsOpen U) (hM : ∀ P (p : P.Pts → ↥U),
    M.plots P p ↔ N.plots P (fun t => (p t).val))

local notation "W" => (Total (atlas i) (charts i) K k)
local notation "R" => (totalPlots (atlas i) (charts i) K k M)

include hU hM in
theorem over_open (g : ∀ b, Presentation.{u} E (X b) G ι κ Δ)
    (hg : ∀ t : ↥U, g t.val = i t) :
    letI := familyTopology R
    letI := familyTopology (totalPlots (atlas g) (charts g) K k N)
    ∃ e : W ≃ₜ {z : Total (atlas g) (charts g) K k // z.2.1 ∈ U},
      (∀ z, (e z).val.1 = z.1 ∧ (e z).val.2.1 = z.2.1.val) ∧
      ∀ P (q : P.Pts → W), R P q ↔
        totalPlots (atlas g) (charts g) K k N P (fun t => (e (q t)).val) := by
  have he : (fun t : ↥U => g t.val) = i := funext hg
  subst i
  exact ⟨homeomorph (atlas g) (charts g) K k hU hM, fun _ => ⟨rfl,rfl⟩,
    plots_iff (atlas g) (charts g) K k hU hM⟩

include hU hM in
/-- Changing every model outside U still gives the prescribed local
space with the actual subspace topology and the same quotient plots.
The statement uses the given label type, with no assertion of a
classification of the models on the complement. -/
theorem extended_homeomorph :
    let g := extend i o
    letI := familyTopology R
    letI := familyTopology (totalPlots (atlas g) (charts g) K k N)
    ∃ e : W ≃ₜ {z : Total (atlas g) (charts g) K k // z.2.1 ∈ U},
      (∀ z, (e z).val.1 = z.1 ∧ (e z).val.2.1 = z.2.1.val) ∧
      ∀ P (q : P.Pts → W), R P q ↔
        totalPlots (atlas g) (charts g) K k N P (fun t => (e (q t)).val) :=
  over_open i K k hU hM (extend i o) (extend_inside i o)

end Presentation

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.OpenRestriction
end
