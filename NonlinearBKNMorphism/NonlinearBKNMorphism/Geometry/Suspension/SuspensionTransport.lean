import NonlinearBKNMorphism.Geometry.Coverings.CoverPathLifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-! # Parallel transport in the fibers of a flat suspension -/

noncomputable section
open CategoryTheory Topology

namespace NonlinearHodge.PaperGeometry.Suspension

variable {E S : Type*} [TopologicalSpace E] [TopologicalSpace S]
  {p : E → S} (cover : IsCoveringMap p)

abbrev CoverFiber (p : E → S) (s : S) := {a : E // p a = s}

/-- Endpoint of parallel transport in the covering space. -/
def coverEndpoint {s t : S} (γ : Path s t) (a : CoverFiber p s) : CoverFiber p t :=
  let e := cover.liftPath γ.toContinuousMap a.val (γ.source.trans a.property.symm)
  ⟨e 1, (congrFun (cover.liftPath_lifts γ.toContinuousMap a.val
    (γ.source.trans a.property.symm)) 1).trans γ.target⟩

def coverLift {s t : S} (γ : Path s t) (a : CoverFiber p s) :
    Path a.val (coverEndpoint cover γ a).val :=
  ⟨cover.liftPath γ.toContinuousMap a.val (γ.source.trans a.property.symm),
    cover.liftPath_zero .., rfl⟩

theorem projects_coverLift {s t : S} (γ : Path s t) (a : CoverFiber p s) (u : unitInterval) :
    p (coverLift cover γ a u) = γ u :=
  congrFun (cover.liftPath_lifts γ.toContinuousMap a.val (γ.source.trans a.property.symm)) u

theorem coverEndpoint_of_lift {s t : S} (γ : Path s t) (a : CoverFiber p s) {b : E}
    (η : Path a.val b) (h : ∀ u, p (η u) = γ u) : (coverEndpoint cover γ a).val = b := by
  have eq := (cover.eq_liftPath_iff (γ := γ.toContinuousMap) (e := a.val)
    (γ.source.trans a.property.symm) (Γ := η)).2 ⟨η.continuous, funext h, η.source⟩
  exact (congrFun eq (1 : unitInterval)).symm.trans η.target

theorem coverEndpoint_refl {s : S} (a : CoverFiber p s) :
    coverEndpoint cover (Path.refl s) a = a :=
  Subtype.ext (coverEndpoint_of_lift cover _ a (Path.refl a.val) (fun _ => a.property))

theorem coverEndpoint_trans {s t u : S} (γ : Path s t) (δ : Path t u) (a : CoverFiber p s) :
    coverEndpoint cover (γ.trans δ) a = coverEndpoint cover δ (coverEndpoint cover γ a) := by
  apply Subtype.ext
  apply coverEndpoint_of_lift cover (γ.trans δ) a
    ((coverLift cover γ a).trans (coverLift cover δ (coverEndpoint cover γ a)))
  intro v
  simp only [Path.trans_apply]
  split <;> apply projects_coverLift

theorem coverEndpoint_homotopic {s t : S} {γ δ : Path s t} (h : γ.Homotopic δ)
    (a : CoverFiber p s) : coverEndpoint cover γ a = coverEndpoint cover δ a :=
  Subtype.ext (cover.liftPath_apply_one_eq_of_homotopicRel h a.val _ _)

variable {Γ Y : Type*} [Group Γ] [MulAction Γ E] [MulAction Γ Y]
  [ContinuousConstSMul Γ E] (invariant : ∀ g : Γ, ∀ z : E, p (g • z) = p z)

def deckOnFiber {s : S} (g : Γ) (a : CoverFiber p s) : CoverFiber p s :=
  ⟨g • a.val, (invariant g _).trans a.property⟩

theorem coverEndpoint_equivariant {s t : S} (γ : Path s t) (g : Γ) (a : CoverFiber p s) :
    coverEndpoint cover γ (deckOnFiber invariant g a) =
      deckOnFiber invariant g (coverEndpoint cover γ a) := by
  apply Subtype.ext
  apply coverEndpoint_of_lift cover γ _ ((coverLift cover γ a).map (continuous_const_smul g))
  exact fun u => (invariant g _).trans (projects_coverLift cover γ a u)


abbrev Fiber (s : S) := {q : Total Γ E Y // project p invariant q = s}

def fiberRep {s : S} (a : CoverFiber p s) (y : Y) : Fiber (Y := Y) invariant s :=
  ⟨quotientMap (a.val, y), a.property⟩

omit [TopologicalSpace E] [TopologicalSpace S] [ContinuousConstSMul Γ E] in
theorem fiberRep_exists {s : S} (q : Fiber (Y := Y) invariant s) :
    ∃ (a : CoverFiber p s) (y : Y), fiberRep invariant a y = q := by
  rcases q with ⟨q, hq⟩
  induction q using Quotient.inductionOn with
  | h v => exact ⟨⟨v.1, hq⟩, v.2, rfl⟩

theorem fiberRep_transport_eq {s t : S} (γ : Path s t) (a b : CoverFiber p s)
    (y w : Y) (h : fiberRep invariant a y = fiberRep invariant b w) :
    fiberRep invariant (coverEndpoint cover γ a) y =
      fiberRep invariant (coverEndpoint cover γ b) w := by
  obtain ⟨g, hg⟩ := Quotient.exact (congrArg Subtype.val h)
  change g • (b.val, w) = (a.val, y) at hg
  have ha : deckOnFiber invariant g b = a := Subtype.ext (congrArg Prod.fst hg)
  have hy : g • w = y := congrArg Prod.snd hg
  apply Subtype.ext
  apply Quotient.sound
  refine ⟨g, Prod.ext ?_ hy⟩
  exact congrArg Subtype.val ((coverEndpoint_equivariant cover invariant γ g b).symm.trans
    (congrArg (coverEndpoint cover γ) ha))

/-- Endpoint transport in the actual quotient fiber. The formula on
representatives follows from uniqueness of covering lifts under deck maps. -/
def pathTransport {s t : S} (γ : Path s t) (q : Fiber (Y := Y) invariant s) :
    Fiber (Y := Y) invariant t :=
  let witness := fiberRep_exists invariant q
  fiberRep invariant (coverEndpoint cover γ witness.choose) witness.choose_spec.choose

theorem pathTransport_onRep {s t : S} (γ : Path s t) (a : CoverFiber p s) (y : Y) :
    pathTransport cover invariant γ (fiberRep invariant a y) =
      fiberRep invariant (coverEndpoint cover γ a) y := by
  let witness := fiberRep_exists invariant (fiberRep invariant a y)
  exact fiberRep_transport_eq cover invariant γ _ _ _ _ witness.choose_spec.choose_spec

theorem pathTransport_refl {s : S} (q : Fiber (Y := Y) invariant s) :
    pathTransport cover invariant (Path.refl s) q = q := by
  obtain ⟨a,y,rfl⟩ := fiberRep_exists invariant q
  rw [pathTransport_onRep, coverEndpoint_refl]

theorem pathTransport_trans {s t u : S} (γ : Path s t) (δ : Path t u)
    (q : Fiber (Y := Y) invariant s) :
    pathTransport cover invariant (γ.trans δ) q =
      pathTransport cover invariant δ (pathTransport cover invariant γ q) := by
  obtain ⟨a,y,rfl⟩ := fiberRep_exists invariant q
  rw [pathTransport_onRep, pathTransport_onRep, pathTransport_onRep, coverEndpoint_trans]

theorem pathTransport_homotopic {s t : S} {γ δ : Path s t} (h : γ.Homotopic δ)
    (q : Fiber (Y := Y) invariant s) :
    pathTransport cover invariant γ q = pathTransport cover invariant δ q := by
  obtain ⟨a,y,rfl⟩ := fiberRep_exists invariant q
  rw [pathTransport_onRep, pathTransport_onRep, coverEndpoint_homotopic cover h]

/-- The fundamental groupoid acts on the underlying fibers of the suspension. -/
def transportFunctor : FundamentalGroupoid S ⥤ Type _ where
  obj s := Fiber (Y := Y) invariant s.as
  map {s t} γ := TypeCat.ofHom <| Quotient.lift (fun η : Path s.as t.as => pathTransport cover invariant η)
    (fun _ _ h => funext (pathTransport_homotopic cover invariant h)) γ
  map_id s := ConcreteCategory.hom_ext _ _ (pathTransport_refl cover invariant)
  map_comp γ δ := by
    induction γ using Quotient.inductionOn with
    | h η =>
      induction δ using Quotient.inductionOn with
      | h θ => exact ConcreteCategory.hom_ext _ _ (pathTransport_trans cover invariant η θ)


omit [TopologicalSpace E] [TopologicalSpace S] [ContinuousConstSMul Γ E] in
theorem fiberRep_translate {s : S} (a : CoverFiber p s) (g : Γ) (y : Y) :
    fiberRep invariant (deckOnFiber invariant g a) y = fiberRep invariant a (g⁻¹ • y) := by
  apply Subtype.ext
  apply Quotient.sound
  exact ⟨g, Prod.ext rfl (by simp [smul_smul])⟩

/-- Choosing a lift of a basepoint identifies its suspension fiber with the
original fiber type, provided the deck action is free and fiberwise transitive. -/
def fiberRepEquiv {s : S} (a : CoverFiber p s)
    (free : ∀ g : Γ, g • a.val = a.val → g = 1)
    (transitive : ∀ b : CoverFiber p s, ∃ g : Γ, g • a.val = b.val) :
    Y ≃ Fiber (Y := Y) invariant s :=
  Equiv.ofBijective (fiberRep invariant a) ⟨by
    intro y z h
    obtain ⟨g,hg⟩ := Quotient.exact (congrArg Subtype.val h)
    change g • (a.val, z) = (a.val, y) at hg
    have hg' := free g (congrArg Prod.fst hg)
    subst g
    simpa using (congrArg Prod.snd hg).symm, by
    intro q
    obtain ⟨b,y,rfl⟩ := fiberRep_exists invariant q
    obtain ⟨g,hg⟩ := transitive b
    have hb : deckOnFiber invariant g a = b := Subtype.ext hg
    refine ⟨g⁻¹ • y, ?_⟩
    rw [← hb, fiberRep_translate]⟩

/-- The transport along every morphism of the fundamental groupoid is an
equivalence of fibers. Inverting the path class gives inverse transport. -/
def transportEquiv {s t : FundamentalGroupoid S} (γ : s ⟶ t) :
    Fiber (Y := Y) invariant s.as ≃ Fiber (Y := Y) invariant t.as :=
  ((transportFunctor (Y := Y) cover invariant).mapIso (asIso γ)).toEquiv

/-- Evaluation of the groupoid functor on a loop reproduces the inverse
of its covering endpoint deck transformation in model-fiber coordinates. -/
theorem transport_loop_onRep {s : S} (γ : Path s s) (a : CoverFiber p s) (y : Y) (g : Γ)
    (last : (coverEndpoint cover γ a).val = g • a.val) :
    (transportFunctor (Y := Y) cover invariant).map
      (show FundamentalGroupoid.mk s ⟶ FundamentalGroupoid.mk s from ⟦γ⟧)
      (fiberRep invariant a y) = fiberRep invariant a (g⁻¹ • y) := by
  change pathTransport cover invariant γ (fiberRep invariant a y) = _
  rw [pathTransport_onRep, show coverEndpoint cover γ a = deckOnFiber invariant g a from Subtype.ext last,
    fiberRep_translate]

/-- Based monodromy in the original model-fiber coordinates. -/
def basedAction {s : S} (a : CoverFiber p s)
    (free : ∀ g : Γ, g • a.val = a.val → g = 1)
    (transitive : ∀ b : CoverFiber p s, ∃ g : Γ, g • a.val = b.val) :
    FundamentalGroup S s →* Equiv.Perm Y where
  toFun γ := let e := fiberRepEquiv (Y := Y) invariant a free transitive
             (e.trans ((transportFunctor (Y := Y) cover invariant).mapIso (asIso γ.asHom)).toEquiv).trans e.symm
  map_one' := by
    ext y
    change (fiberRepEquiv invariant a free transitive).symm
      ((transportFunctor (Y := Y) cover invariant).map (𝟙 _) (fiberRep invariant a y)) = y
    rw [CategoryTheory.Functor.map_id]
    exact (fiberRepEquiv (Y := Y) invariant a free transitive).symm_apply_apply y
  map_mul' γ δ := by
    ext y
    let e := fiberRepEquiv (Y := Y) invariant a free transitive
    let F := transportFunctor (Y := Y) cover invariant
    change e.symm (F.map (δ.asHom ≫ γ.asHom) (e y)) =
      e.symm (F.map γ.asHom (e (e.symm (F.map δ.asHom (e y)))))
    rw [CategoryTheory.Functor.map_comp]
    exact congrArg (fun z => e.symm (F.map γ.asHom z))
      (e.apply_symm_apply (F.map δ.asHom (e y))).symm

theorem basedAction_loop {s : S} (γ : Path s s) (a : CoverFiber p s)
    (free : ∀ g : Γ, g • a.val = a.val → g = 1)
    (transitive : ∀ b : CoverFiber p s, ∃ g : Γ, g • a.val = b.val)
    (g : Γ) (last : (coverEndpoint cover γ a).val = g • a.val) (y : Y) :
    basedAction cover invariant a free transitive
      (End.of (show FundamentalGroupoid.mk s ⟶ FundamentalGroupoid.mk s from ⟦γ⟧)) y = g⁻¹ • y := by
  let e := fiberRepEquiv (Y := Y) invariant a free transitive
  apply e.injective
  change e (e.symm (pathTransport cover invariant γ (fiberRep invariant a y))) = _
  rw [e.apply_symm_apply]
  exact transport_loop_onRep cover invariant γ a y g last

end NonlinearHodge.PaperGeometry.Suspension
