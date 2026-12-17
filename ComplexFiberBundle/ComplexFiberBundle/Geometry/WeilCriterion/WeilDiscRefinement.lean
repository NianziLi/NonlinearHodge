import ComplexFiberBundle.Geometry.WeilCriterion.WeilCurveAtlas
import ComplexFiberBundle.Geometry.WeilCriterion.WeilRefinement
import ComplexFiberBundle.Geometry.WeilCriterion.RefineDiscs

noncomputable section
open TopologicalSpace
open scoped Manifold
open ComplexFiberBundle.Geometry.WeilCriterion

namespace NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry

section Compatible
variable {X B G : ComplexManifold.{0}} [Group G.carrier] (P : PrincipalGeometry X B G)
    [ChartedSpace ℂ B.carrier] [IsManifold 𝓘(ℂ,ℂ) ⊤ B.carrier] [CompactSpace B.carrier]

/-- The chosen coordinate discs refine actual principal trivializations.
No triviality assumption on a prescribed good cover is necessary. -/
theorem refineDiscs :
    ∃ (t : Finset B.carrier) (O : t → Opens B.carrier)
      (J : t → t → B.carrier → ℂ →L[ℂ] ℂ),
      Nonempty (GoodDiscs O J) ∧ Nonempty (P.Refinement O) := by
  obtain ⟨t,O,J,⟨D⟩,small⟩ := Disc.good_discs_exist P.baseOpens P.baseOpens_cover
  exact ⟨t,O,J,⟨D⟩,P.refinement_exists O D.covers small⟩

end Compatible

local notation "IC" => 𝓘(ℂ,ℂ)
local notation "J(" M ")" => 𝓘(ℂ,ComplexManifold.model M)

variable {X B G : ComplexManifold.{0}} [Group G.carrier]

theorem Refinement.hol_scalar [ChartedSpace ℂ B.carrier]
    {P : PrincipalGeometry X B G} {κ : Type} {O : κ → Opens B.carrier}
    (R : P.Refinement O) (hb : MDifferentiable IC J(B) (id : B.carrier → B.carrier)) (i j : κ) :
    MDifferentiableOn IC J(G) (R.transition i j) (O i ∩ O j) := by
  intro s hs
  have ht := (R.hol i j).mdifferentiableAt
    (((O i).isOpen.inter (O j).isOpen).mem_nhds hs)
  exact (ht.comp s (hb s)).mdifferentiableWithinAt

/-- A compact complex curve and its principal bundle have compatible
scalar and principal charts on one and the same finite disc cover.
The point-indexed principal transitions are literally the corresponding
disc-indexed transitions. -/
theorem refineCompactCurve (P : PrincipalGeometry X B G) [CompactSpace B.carrier]
    (h : Module.finrank ℂ B.model = 1) :
    ∃ _ : ChartedSpace ℂ B.carrier, IsManifold IC ⊤ B.carrier ∧
      MDifferentiable IC J(B) (id : B.carrier → B.carrier) ∧
      MDifferentiable J(B) IC (id : B.carrier → B.carrier) ∧
    ∃ (t : Finset B.carrier) (O : t → Opens B.carrier)
      (L : t → t → B.carrier → ℂ →L[ℂ] ℂ) (_ : GoodDiscs O L) (R : P.Refinement O),
      R.bundle.projection = P.projection ∧ R.bundle.right = P.right ∧
      (∀ s, (R.bundle.chart s).baseSet = (O (R.index s) : Set B.carrier)) ∧
      (∀ s b, R.bundle.frameTransition s b = R.transition (R.index s) (R.index b)) ∧
      (∀ i j, MDifferentiableOn IC J(G) (R.transition i j) (O i ∩ O j)) ∧
      ∀ i j k s, s ∈ O i → s ∈ O j → s ∈ O k →
        R.transition j k s * R.transition i j s = R.transition i k s := by
  obtain ⟨C,hm,hb,hb'⟩ := scalarCharts B h
  let : ChartedSpace ℂ B.carrier := C
  let : IsManifold IC ⊤ B.carrier := hm
  obtain ⟨t,O,L,⟨D⟩,⟨R⟩⟩ := P.refineDiscs
  exact ⟨C,hm,hb,hb',t,O,L,D,R,R.projection_eq,R.action_eq,R.base,
    R.transition_index,R.hol_scalar hb,R.cocycle⟩

end NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry
