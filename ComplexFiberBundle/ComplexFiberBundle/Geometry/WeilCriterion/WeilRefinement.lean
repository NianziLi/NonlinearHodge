import ComplexFiberBundle.Geometry.PrincipalBundles.PrincipalFormsTangent

/-! Restrictions of principal trivializations to a chosen finer cover. -/

noncomputable section
open TopologicalSpace
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry

variable {X B G : ComplexManifold.{0}} [Group G.carrier] (P : PrincipalGeometry X B G)
    {κ : Type}

def baseOpens (s : B.carrier) : Opens B.carrier :=
  ⟨(P.chart s).baseSet,(P.chart s).open_baseSet⟩

theorem baseOpens_cover (s : B.carrier) : ∃ b, s ∈ P.baseOpens b := ⟨s,P.covers s⟩

/-- Each small set has one chosen original principal chart. The index
function just adapts this family to atlases indexed by base points. -/
structure Refinement (O : κ → Opens B.carrier) where
  origin : κ → B.carrier
  inside : ∀ i, (O i : Set B.carrier) ⊆ (P.chart (origin i)).baseSet
  index : B.carrier → κ
  contains : ∀ s, s ∈ O (index s)

theorem refinement_exists (O : κ → Opens B.carrier)
    (covers : ∀ s, ∃ i, s ∈ O i) (small : ∀ i, ∃ j, O i ≤ P.baseOpens j) :
    Nonempty (P.Refinement O) := by
  choose origin inside using small
  choose index contains using covers
  exact ⟨⟨origin,inside,index,contains⟩⟩

namespace Refinement
variable {P} {O : κ → Opens B.carrier} (R : P.Refinement O)
local notation "J(" M ")" => 𝓘(ℂ,ComplexManifold.model M)

/-- Restrict a whole-fiber principal chart. In particular, both ambient
coordinate functions still agree with the original ones everywhere. -/
def chart (i : κ) : Bundle.Trivialization G.carrier P.projection.toFun :=
  (P.chart (R.origin i)).restrOpen (O i) (O i).isOpen

theorem chart_base (i : κ) : (R.chart i).baseSet = (O i : Set B.carrier) :=
  Set.inter_eq_self_of_subset_right (R.inside i)

theorem chart_eq (i : κ) (x : X.carrier) :
    R.chart i x = P.chart (R.origin i) x := rfl

theorem chart_inverse (i : κ) (p : B.carrier × G.carrier) :
    (R.chart i).toOpenPartialHomeomorph.symm p =
      (P.chart (R.origin i)).toOpenPartialHomeomorph.symm p := rfl

/-- The projection, action and holomorphic maps are unchanged. Only
the domains and indexing of local product coordinates are replaced. -/
def bundle : PrincipalGeometry X B G where
  projection := P.projection
  chart s := R.chart (R.index s)
  covers s := by rw [R.chart_base]; exact R.contains s
  forward s x hx := P.forward (R.origin (R.index s)) x hx.1
  inverse s p hp := P.inverse (R.origin (R.index s)) p hp.1
  right := P.right
  right_over := P.right_over
  right_label s x hx := P.right_label (R.origin (R.index s)) x hx.1
  mul_hol := P.mul_hol
  inv_hol := P.inv_hol

theorem projection_eq : R.bundle.projection = P.projection := rfl
theorem action_eq : R.bundle.right = P.right := rfl

theorem base (s : B.carrier) :
    (R.bundle.chart s).baseSet = (O (R.index s) : Set B.carrier) :=
  R.chart_base _

theorem mem (s b : B.carrier) (hb : b ∈ (R.bundle.chart s).baseSet) :
    b ∈ O (R.index s) := by rwa [R.base] at hb

theorem same_chart {s b : B.carrier} (h : R.index s = R.index b) :
    R.bundle.chart s = R.bundle.chart b := congrArg R.chart h

/-- Transition functions on the whole finer cover, including indices
not chosen by the base-point selector. -/
def transition (i j : κ) : B.carrier → G.carrier :=
  P.frameTransition (R.origin i) (R.origin j)

theorem transition_index (i j : B.carrier) :
    R.bundle.frameTransition i j = R.transition (R.index i) (R.index j) := rfl

theorem hol (i j : κ) :
    MDifferentiableOn J(B) J(G) (R.transition i j) (O i ∩ O j) :=
  fun _ hs => (P.frameTransition_holomorphic
    (R.inside i hs.1) (R.inside j hs.2)).mdifferentiableWithinAt

theorem cocycle (i j k : κ) (s : B.carrier)
    (hi : s ∈ O i) (hj : s ∈ O j) (hk : s ∈ O k) :
    R.transition j k s * R.transition i j s = R.transition i k s := by
  let z := (P.chart (R.origin i)).toOpenPartialHomeomorph.symm (s,(1 : G.carrier))
  have hp : P.projection.toFun z = s := (P.chart (R.origin i)).proj_symm_apply' (R.inside i hi)
  have hj' : z ∈ (P.chart (R.origin j)).source :=
    (P.chart (R.origin j)).mem_source.mpr (hp.symm ▸ R.inside j hj)
  have hk' : z ∈ (P.chart (R.origin k)).source :=
    (P.chart (R.origin k)).mem_source.mpr (hp.symm ▸ R.inside k hk)
  have h := congrArg Prod.snd (P.chart_transition hj' hk')
  change (P.chart (R.origin k) z).2 =
    P.frameTransition (R.origin j) (R.origin k) (P.chart (R.origin j) z).1 *
      (P.chart (R.origin j) z).2 at h
  have hproj : (P.chart (R.origin j) z).1 = s :=
    ((P.chart (R.origin j)).proj_toFun z hj').trans hp
  rw [hproj] at h
  exact h.symm

theorem self (i : κ) (s : B.carrier) (hi : s ∈ O i) :
    R.transition i i s = 1 := by
  have h := R.cocycle i i i s hi hi hi
  exact mul_right_cancel (h.trans (one_mul _).symm)

end Refinement
end NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry
