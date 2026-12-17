import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilCechFrames
import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilRefinedLogs

/-! # Refinement of the surface cover in the nonlinear Weil criterion

Test the principal obstruction on both covers using the same characters.
The finer cycle need not be matched to the coarser one at chain level.
-/

noncomputable section

open TopologicalSpace Topology ContinuousMonoidHom
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil

local notation "IC" => 𝓘(ℂ, ℂ)

variable {S ι κ G L : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [Fintype κ] [Fintype ι] [Group G] [TopologicalSpace G] [LocallyPathConnectedSpace G]
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  {O : κ → Opens S} {V : ι → Opens S}
  {J : κ → κ → S → ℂ →L[ℂ] ℂ} {J' : ι → ι → S → ℂ →L[ℂ] ℂ}
  {g : κ → κ → S → G} {h : ι → ι → S → G}

namespace LiftedTransitions

section General

variable {p : L →* G} (A : LiftedTransitions p O g)
  (r : ι → κ) (sub : ∀ i, V i ≤ O (r i))

/-- Restrict the lifts and their actual transition functions. -/
def refineCover : LiftedTransitions p V (fun i j => g (r i) (r j)) where
  lift i j := A.lift (r i) (r j)
  continuous i j := (A.continuous _ _).mono (Set.inter_subset_inter (sub i) (sub j))
  projects i j s hi hj := A.projects _ _ s (sub i hi) (sub j hj)
  cocycle i j k s hi hj hk := A.cocycle _ _ _ s (sub i hi) (sub j hj) (sub k hk)

variable [SimplyConnectedSpace L] (cover : IsCoveringMap p) (onto : Function.Surjective p)
  (F : CurveCover O J) (F' : CurveCover V J')

omit [Fintype κ] [LocallyPathConnectedSpace G] in
/-- Arbitrary continuous changes of the restricted frames can be made
on the refined cover before evaluating the lifting obstruction. -/
theorem refinement_frame_eq (B : LiftedTransitions p V h)
    (a : ι → S → G) (cont : ∀ i, ContinuousOn (a i) (V i))
    (law : ∀ i j s, s ∈ V i → s ∈ V j → h i j s = a j s * g (r i) (r j) s * (a i s)⁻¹) :
    B.cechCharacteristic cover onto F'.trace =
      (A.refineCover r sub).cechCharacteristic cover onto F'.trace := by
  letI : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  choose u hu proj using fun i => exists_on_overlap cover onto
    ((V i).isOpen.inter (V i).isOpen) (F'.doubles i i) ((cont i).mono Set.inter_subset_left)
  apply (A.refineCover r sub).cechCharacteristic_reframe B u cover onto F'.trace F'.pair
    (fun i => (hu i).mono (fun _ hs => ⟨hs,hs⟩))
  intro i j s hi hj
  rw [proj i s ⟨hi,hi⟩, proj j s ⟨hj,hj⟩, law i j s hi hj]

theorem winding_zero_iff_refinement (hodge : HodgeProjectionSurjective V)
    (χ : G →ₜ* ℂˣ)
    (hol : ∀ i j, MDifferentiableOn IC IC (fun s => (χ (g i j s) : ℂ)) (O i ∩ O j)) :
    characterWindingHom p cover onto χ (Additive.ofMul (A.cechCharacteristic cover onto F.trace)) = 0 ↔
    characterWindingHom p cover onto χ
      (Additive.ofMul ((A.refineCover r sub).cechCharacteristic cover onto F'.trace)) = 0 := by
  let hol' := fun i j => (hol (r i) (r j)).mono (Set.inter_subset_inter (sub i) (sub j))
  let Z := A.characterLogs cover χ hol
  let Z' := (A.refineCover r sub).characterLogs cover χ hol'
  rw [← A.degree_eq_characterWinding cover onto F.trace χ hol,
    ← (A.refineCover r sub).degree_eq_characterWinding cover onto F'.trace χ hol',
    LineTransitionLogs.degree_eq_zero_iff _ _ F.triples,
    LineTransitionLogs.degree_eq_zero_iff _ _ F'.triples]
  change Z.ChernExact ↔ Z'.ChernExact
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨fun i j => c (r i) (r j),fun i j k s hi hj hk => ?_⟩
    rw [← hc _ _ _ s (sub i hi) (sub j hj) (sub k hk)]
    apply mul_left_injective₀ LineTransitionLogs.period_ne_zero
    exact (Z'.period_mul_chernCocycle i j k s hi hj hk).trans
      (Z.period_mul_chernCocycle _ _ _ s (sub i hi) (sub j hj) (sub k hk)).symm
  · intro exact'
    exact Z.chernExact_of_refinement F r sub F'.covers (Z'.splitLogs_of_chernExact hodge exact')

end General

variable {T K : Type} [Group K] [TopologicalSpace K]
  [SimplyConnectedSpace (Multiplicative (T → ℂ) × L)]

/-- Torsion is invariant under refinement and simultaneous change of
frames, provided the finer cover has surjective Hodge projection. -/
theorem torsion_iff_refinement
    (p : Multiplicative (T → ℂ) × L →* G)
    (cover : IsCoveringMap p) (onto : Function.Surjective p)
    [Finite (p.comp (MonoidHom.inr (Multiplicative (T → ℂ)) L)).ker]
    (q : ((T → ℂˣ) × K) →* G) (quotient : IsQuotientMap q) [Finite q.ker]
    (u : L →* K)
    (formula : ∀ x, p x =
      q ((centralExponential (H := K) (Multiplicative.toAdd x.1)).1, u x.2))
    (A : LiftedTransitions p O g) (B : LiftedTransitions p V h)
    (F : CurveCover O J) (F' : CurveCover V J')
    (r : ι → κ) (sub : ∀ i, V i ≤ O (r i))
    (a : ι → S → G) (cont : ∀ i, ContinuousOn (a i) (V i))
    (law : ∀ i j s, s ∈ V i → s ∈ V j → h i j s = a j s * g (r i) (r j) s * (a i s)⁻¹)
    (hodge : HodgeProjectionSurjective V)
    (hol : ∀ l i j, MDifferentiableOn IC IC
      (fun s => (continuousTorusQuotientCharacter q quotient l (g i j s) : ℂ)) (O i ∩ O j)) :
    IsOfFinOrder (A.cechCharacteristic cover onto F.trace) ↔
      IsOfFinOrder (B.cechCharacteristic cover onto F'.trace) := by
  rw [A.refinement_frame_eq r sub cover onto F' B a cont law,
    isOfFinOrder_iff_torusCharacterWinding_zero q quotient u p cover onto formula,
    isOfFinOrder_iff_torusCharacterWinding_zero q quotient u p cover onto formula]
  exact forall_congr' (fun l => A.winding_zero_iff_refinement r sub cover onto F F'
    hodge (continuousTorusQuotientCharacter q quotient l) (hol l))

end LiftedTransitions

end NonlinearHodge.PaperGeometry.Weil
