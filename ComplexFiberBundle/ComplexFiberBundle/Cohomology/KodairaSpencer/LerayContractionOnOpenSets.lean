import ComplexFiberBundle.Cohomology.KodairaSpencer.LerayEdgeSheafification
import Mathlib.Tactic.Abel

/-!
Li–Sheng, arXiv:2602.13838v3, §3.1, proof of Lemma 3.6, line 1228.

We use the ringed-space and resolution conventions of LerayEdgeSheafification.
The argument works for any finite locally free T and coefficient sheaf F.
In the paper T is TS, F is T_{X/S}, and p is the underlying map of complex
ringed spaces of the holomorphic fibration. We use the Hom description of
both dual tensor products. The projection morphism is characterized by its
components in local frames. The final assertion concerns arbitrary classes.
-/

noncomputable section

namespace NzLean.HolomorphicConnections.LerayContraction

open TopologicalSpace
open NzLean.HolomorphicConnections.LerayEdge
open scoped BigOperators

universe u

variable {X S : Type u} [TopologicalSpace X] [TopologicalSpace S]
  {O : Rings X} {D : Rings S}

/-- A section represented by its germs, extended by zero outside the open. -/
structure FieldSection (T : Coeff D) (V : Opens S) where
  val : (s : S) → T.E s
  reg : ∀ s ∈ V, val ∈ T.charts.ok s
  outside : ∀ s : S, s ∉ V → val s = 0

/-- A finite local frame, with regular coordinates on every smaller open. -/
structure Frame (T : Coeff D) (U : Opens S) where
  rank : ℕ
  vec : Fin rank → FieldSection T U
  basis : ∀ s ∈ U, Function.Bijective
    (fun a : Fin rank → D.R s => ∑ i, a i • (vec i).val s)
  coordinates : ∀ (V W : Opens S), W ≤ V → W ≤ U →
    ∀ v : FieldSection T V, ∃ r : Fin rank → D.Sections W,
      ∀ s ∈ W, v.val s = ∑ i, (r i).1 s • (vec i).val s

/-- A finite locally free module sheaf on the base. -/
structure VectorSheaf (D : Rings S) where
  sheaf : Coeff D
  cover : ∀ s : S, ∃ U : Opens S, s ∈ U ∧ Nonempty (Frame sheaf U)

/-- By extension of scalars these are the O_X-linear maps from the stalk
of the pullback of T to the stalk of F. -/
abbrev HomStalk (p : RingedMap O D) (T : VectorSheaf D) (F : Coeff O) (x : X) :=
  {l : T.sheaf.E (p.base x) →+ F.E x //
    ∀ (r : D.R (p.base x)) (v : T.sheaf.E (p.base x)),
      l (r • v) = p.pull x r • l v}

/-- A coefficient-sheaf presentation of p* (T dual) tensor F.
The stalks, operations and regularity test specify the sheaf
Hom_{O_X}(p* T,F). Finite local freeness identifies this with the
indicated tensor product. -/
structure DualTensor (p : RingedMap O D) (T : VectorSheaf D) (F : Coeff O) where
  coeff : Coeff O
  stalk : ∀ x : X, coeff.E x ≃ HomStalk p T F x
  stalk_add : ∀ (x : X) (a b : coeff.E x) (v : T.sheaf.E (p.base x)),
    (stalk x (a + b)).1 v = (stalk x a).1 v + (stalk x b).1 v
  stalk_complex : ∀ (x : X) (c : ℂ) (a : coeff.E x) (v : T.sheaf.E (p.base x)),
    (stalk x (c • a)).1 v = c • (stalk x a).1 v
  stalk_smul : ∀ (x : X) (r : O.R x) (a : coeff.E x) (v : T.sheaf.E (p.base x)),
    (stalk x (r • a)).1 v = r • (stalk x a).1 v
  regular : ∀ (x : X) (m : (y : X) → coeff.E y),
    m ∈ coeff.charts.ok x ↔
      ∀ v : (s : S) → T.sheaf.E s, v ∈ T.sheaf.charts.ok (p.base x) →
        (fun y => (stalk y (m y)).1 (v (p.base y))) ∈ F.charts.ok x

/-- O_S-linearity on opens, written using finite linear combinations
on common subopens. The one-term relation includes compatibility with
restriction. -/
def LinearOnOpens (p : RingedMap O D) (T : VectorSheaf D) (F : Coeff O)
    (a : (U : Opens S) → FieldSection T.sheaf U → p.R1 F U) : Prop :=
  ∀ (V L W : Opens S) (i : W ≤ V) (j : W ≤ L)
    (v : FieldSection T.sheaf V) (n : ℕ)
    (w : Fin n → FieldSection T.sheaf L) (r : Fin n → D.Sections W),
    (∀ s ∈ W, v.val s = ∑ k, (r k).1 s • (w k).val s) →
    (p.image F).cohom.restrict i (a V v) =
      ∑ k, (p.scalar F W (r k)).onCoh
        ((p.image F).cohom.restrict j (a L (w k)))

/-- Global sections of T dual tensor R¹p_*F, in their equivalent
sheaf-Hom description. -/
abbrev Form (p : RingedMap O D) (T : VectorSheaf D) (F : Coeff O) :=
  {a : (U : Opens S) → FieldSection T.sheaf U → p.R1 F U //
    LinearOnOpens p T F a}

/-- Restrict the global form to V and evaluate it on v. -/
def contract {p : RingedMap O D} {T : VectorSheaf D} {F : Coeff O}
    (a : Form p T F) (V : Opens S) (v : FieldSection T.sheaf V) : p.R1 F V :=
  a.1 V v

private theorem equal_d0 (G : Coeff O) (x : X) (a b : G.C0) :
    G.d0 a x = G.d0 b x ↔ a - b ∈ G.vanish x := by
  change QuotientAddGroup.mk' (G.vanish x) a =
    QuotientAddGroup.mk' (G.vanish x) b ↔ a - b ∈ G.vanish x
  rw [← sub_eq_zero, ← map_sub]
  change (QuotientAddGroup.mk (a - b) : G.C0 ⧸ G.vanish x) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]

/-- A comparison of lifts which vanishes on the embedded coefficient
sheaf induces zero on degree-one cohomology. We construct the primitive
by choosing a lift at each point. Local exactness makes these choices
agree with a single lift in a neighborhood, after applying L. -/
private theorem difference_boundary (G F : Coeff O) (U : Opens X)
    (L : G.C0 →+ F.C0) (M : G.C1 → F.C1)
    (h0 : ∀ x ∈ U, ∀ a, a ∈ G.vanish x → L a x = 0)
    (hd : ∀ x ∈ U, ∀ (a : G.C0) (z : G.C1),
      z x = G.d0 a x → M z x = F.d0 (L a) x)
    (z : G.C1) (hz : z ∈ (G.complex.obj U).Z) :
    M z ∈ (F.complex.obj U).B := by
  classical
  have ex (x : X) : ∃ a : G.C0, x ∈ U → z x = G.d0 a x := by
    by_cases hx : x ∈ U
    · obtain ⟨W, hw, a, ha⟩ := (G.exactAtOne U z).mp hz x hx
      exact ⟨a, fun _ => ha x hw⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  let l : X → G.C0 := fun x => Classical.choose (ex x)
  have hl (x : X) (hx : x ∈ U) : z x = G.d0 (l x) x :=
    Classical.choose_spec (ex x) hx
  let b : F.C0 := fun x => L (l x) x
  refine ⟨b, ?_⟩
  intro x hx
  obtain ⟨W, hw, a, ha⟩ := (G.exactAtOne U z).mp hz x hx
  rw [hd x hx a z (ha x hw)]
  apply (equal_d0 F x (L a) b).mpr
  refine ⟨0, (F.charts.ok x).zero_mem, W ⊓ U, ⟨hw, hx⟩, ?_⟩
  intro y hy
  rw [map_zero]
  have hv := (equal_d0 G y a (l y)).mp ((ha y hy.1).symm.trans (hl y hy.2))
  have he := h0 y hy.2 _ hv
  rw [map_sub] at he
  exact he

/-- Pass a finite sum identity modulo local boundaries to sections of
the cohomology sheaf. The representative of a stalk class need only be
a cycle over a neighborhood of that stalk. -/
private theorem cohomology_sum {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    {P : Family S A} {Q : Family S B} {W : Opens S} {n : ℕ}
    (M : Transform P Q W) (N : Fin n → Transform P Q W)
    (R : Fin n → Transform Q Q W)
    (h : ∀ (U : Opens S), U ≤ W → ∀ z : A, z ∈ (P.obj U).Z →
      M.f z - (∑ k, (R k).f ((N k).f z)) ∈ (Q.obj U).B)
    (t : P.Coh W) :
    M.onCoh t = ∑ k, (R k).onCoh ((N k).onCoh t) := by
  apply Subtype.ext
  funext s
  let probe : Q.Coh W →+ (Q.fiber s.1).H :=
    { toFun := fun q => q.1 s
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change probe (M.onCoh t) = probe (∑ k, (R k).onCoh ((N k).onCoh t))
  rw [map_sum]
  suffices hp : ∀ y : (P.fiber s.1).H,
      M.onFiber s.2 y = ∑ k, (R k).onFiber s.2 ((N k).onFiber s.2 y) by
    exact hp (t.1 s)
  intro y
  refine Quotient.inductionOn y ?_
  intro z
  have hz : ∃ U : Opens S, s.1 ∈ U ∧ z.1 ∈ (P.obj U).Z := z.2
  obtain ⟨U, hu, hzU⟩ := hz
  let L := U ⊓ W
  have hL : s.1 ∈ L := ⟨hu, s.2⟩
  have j : L ≤ W := inf_le_right
  have hzL : z.1 ∈ (P.obj L).Z := by
    apply P.rz (show L ≤ U from inf_le_left)
    exact hzU
  have hM : M.f z.1 ∈ (Q.obj L).Z := by
    apply M.z L j
    exact hzL
  have hR (k : Fin n) : (R k).f ((N k).f z.1) ∈ (Q.obj L).Z := by
    apply (R k).z L j
    apply (N k).z L j
    exact hzL
  let J := Q.fiber s.1
  let a : ↥J.Z := ⟨M.f z.1, ⟨L, hL, hM⟩⟩
  let b : Fin n → ↥J.Z := fun k =>
    ⟨(R k).f ((N k).f z.1), ⟨L, hL, hR k⟩⟩
  let q := QuotientAddGroup.mk' (J.B.comap J.Z.subtype)
  change q a = ∑ k, q (b k)
  rw [← map_sum]
  apply sub_eq_zero.mp
  rw [← map_sub]
  change (QuotientAddGroup.mk (a - ∑ k, b k) :
    (↥J.Z) ⧸ (J.B.comap J.Z.subtype)) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  change J.Z.subtype (a - ∑ k, b k) ∈ J.B
  rw [map_sub, map_sum]
  exact ⟨L, hL, h L j z.1 hzL⟩

private theorem scalar_lift (p : RingedMap O D) (F : Coeff O) {V : Opens S}
    (r : D.Sections V) (x : X) (hx : x ∈ p.pre V)
    (a : F.C0) (z : F.C1) (h : z x = F.d0 a x) :
    (p.scalar F V r).f z x =
      F.d0 (F.scalarZero (fun y => p.pull y (r.1 (p.base y))) a) x := by
  let c : (y : X) → O.R y := fun y => p.pull y (r.1 (p.base y))
  have hc (y : X) (hy : y ∈ p.pre V) (b : F.C0) (hb : b ∈ F.vanish y) :
      F.scalarZero c b ∈ F.vanish y :=
    F.scalarZero_vanish c y (p.reg y r.1 (r.2.1 (p.base y) hy)) b hb
  change F.liftAt (p.pre V) (F.scalarZero c) hc x (z x) = _
  rw [h]
  exact F.liftOne_d0 (p.pre V) (F.scalarZero c) hc a x hx

namespace DualTensor

variable {p : RingedMap O D} {T : VectorSheaf D} {F : Coeff O}
  (E : DualTensor p T F) {V L W : Opens S} {n : ℕ}

private def linearEval (x : X) (v : T.sheaf.E (p.base x)) :
    E.coeff.E x →ₗ[ℂ] F.E x where
  toFun a := (E.stalk x a).1 v
  map_add' a b := E.stalk_add x a b v
  map_smul' c a := E.stalk_complex x c a v

/-- Evaluation on the coinduced degree-zero resolution. -/
private def applyZero (v : FieldSection T.sheaf V) : E.coeff.C0 →+ F.C0 where
  toFun a x := (E.linearEval x (v.val (p.base x))).comp (a x)
  map_zero' := by
    funext x
    apply LinearMap.ext
    intro c
    exact map_zero (E.linearEval x (v.val (p.base x)))
  map_add' := by
    intro a b
    funext x
    apply LinearMap.ext
    intro c
    exact map_add (E.linearEval x (v.val (p.base x))) (a x c) (b x c)

private theorem applyZero_vanish (v : FieldSection T.sheaf V)
    (x : X) (hx : x ∈ p.pre V) (a : E.coeff.C0) (ha : a ∈ E.coeff.vanish x) :
    E.applyZero v a ∈ F.vanish x := by
  obtain ⟨m, hm, U, hu, he⟩ := ha
  refine ⟨fun y => (E.stalk y (m y)).1 (v.val (p.base y)),
    (E.regular x m).mp hm v.val (v.reg (p.base x) hx), U, hu, ?_⟩
  intro y hy
  apply LinearMap.ext
  intro c
  change (E.stalk y (a y c)).1 (v.val (p.base y)) =
    c • (E.stalk y (m y)).1 (v.val (p.base y))
  rw [he y hy]
  exact E.stalk_smul y c (m y) (v.val (p.base y))

/-- The local coefficient morphism ev_{p*v} on the pushed-forward
resolution, constructed before taking either cohomology or germs. -/
def evMap (v : FieldSection T.sheaf V) :
    Transform (p.image E.coeff) (p.image F) V :=
  p.pushTransform (V := V) (E.coeff.induce (p.pre V)
    (E.applyZero v) (E.applyZero_vanish v))

/-- The induced map on H¹ of the inverse image of V. -/
def evaluationH1 (v : FieldSection T.sheaf V) (a : E.coeff.H1 (p.pre V)) :
    F.H1 (p.pre V) :=
  (E.evMap v).onClass (le_refl V) a

private theorem evMap_d0 (v : FieldSection T.sheaf V)
    (x : X) (hx : x ∈ p.pre V) (a : E.coeff.C0) (z : E.coeff.C1)
    (h : z x = E.coeff.d0 a x) :
    (E.evMap v).f z x = F.d0 (E.applyZero v a) x := by
  change E.coeff.liftAt (p.pre V) (E.applyZero v)
    (E.applyZero_vanish v) x (z x) = _
  rw [h]
  exact E.coeff.liftOne_d0 (p.pre V) (E.applyZero v)
    (E.applyZero_vanish v) a x hx

/-- The discrepancy between evaluation and the linear combination of
coordinate evaluations at degree zero. Scalar multiplication in this
resolution acts by precomposition on coinduced maps. -/
private def differenceZero (v : FieldSection T.sheaf V)
    (w : Fin n → FieldSection T.sheaf L) (r : Fin n → D.Sections W) :
    E.coeff.C0 →+ F.C0 where
  toFun a := E.applyZero v a -
    ∑ k, F.scalarZero (fun x => p.pull x ((r k).1 (p.base x))) (E.applyZero (w k) a)
  map_zero' := by simp
  map_add' := by
    intro a b
    simp only [map_add, Finset.sum_add_distrib]
    abel

private theorem differenceZero_vanish (v : FieldSection T.sheaf V)
    (w : Fin n → FieldSection T.sheaf L) (r : Fin n → D.Sections W)
    (hv : ∀ s ∈ W, v.val s = ∑ k, (r k).1 s • (w k).val s)
    (x : X) (hx : x ∈ p.pre W) (a : E.coeff.C0) (ha : a ∈ E.coeff.vanish x) :
    E.differenceZero v w r a x = 0 := by
  obtain ⟨m, _, U, hu, he⟩ := ha
  apply LinearMap.ext
  intro c
  let probe : F.C0 →+ F.E x :=
    { toFun := fun b => b x c
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let d : Fin n → (y : X) → O.R y := fun k y => p.pull y ((r k).1 (p.base y))
  change probe (E.applyZero v a - ∑ k, F.scalarZero (d k) (E.applyZero (w k) a)) = 0
  rw [map_sub, map_sum, sub_eq_zero]
  change (E.stalk x (a x c)).1 (v.val (p.base x)) =
    ∑ k, (E.stalk x (a x (c * d k x))).1 ((w k).val (p.base x))
  rw [he x hu]
  change (E.stalk x (c • m x)).1 (v.val (p.base x)) =
    ∑ k, (E.stalk x ((c * d k x) • m x)).1 ((w k).val (p.base x))
  rw [E.stalk_smul, hv (p.base x) hx, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [(E.stalk x (m x)).2, mul_smul c (d k x) (m x),
    E.stalk_smul, E.stalk_smul]

/-- The finite coordinate expansion on R¹, including restriction to
a common smaller open. The comparison above supplies the boundary
needed to pass from the two lifts to identical cohomology classes. -/
private theorem linear_ev (i : W ≤ V) (j : W ≤ L)
    (v : FieldSection T.sheaf V) (w : Fin n → FieldSection T.sheaf L)
    (r : Fin n → D.Sections W)
    (hv : ∀ s ∈ W, v.val s = ∑ k, (r k).1 s • (w k).val s)
    (t : p.R1 E.coeff W) :
    ((E.evMap v).narrow i).onCoh t =
      ∑ k, (p.scalar F W (r k)).onCoh (((E.evMap (w k)).narrow j).onCoh t) := by
  refine cohomology_sum ((E.evMap v).narrow i)
    (fun k => (E.evMap (w k)).narrow j) (fun k => p.scalar F W (r k)) ?_ t
  intro U hU z hz
  refine difference_boundary E.coeff F (p.pre U) (E.differenceZero v w r)
    (fun b => (E.evMap v).f b - ∑ k, (p.scalar F W (r k)).f ((E.evMap (w k)).f b))
    ?_ ?_ z hz
  · intro x hx a ha
    exact E.differenceZero_vanish v w r hv x (p.pre_mono hU hx) a ha
  · intro x hx a b hb
    have hxW : x ∈ p.pre W := p.pre_mono hU hx
    let probe : F.C1 →+ (F.C0 ⧸ F.vanish x) :=
      { toFun := fun q => q x
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    change probe ((E.evMap v).f b - ∑ k,
      (p.scalar F W (r k)).f ((E.evMap (w k)).f b)) =
      probe (F.d0 (E.applyZero v a - ∑ k,
        F.scalarZero (fun y => p.pull y ((r k).1 (p.base y))) (E.applyZero (w k) a)))
    simp only [map_sub, map_sum]
    refine congrArg₂ (fun l q : F.C0 ⧸ F.vanish x => l - q) ?_ ?_
    · exact E.evMap_d0 v x (p.pre_mono i hxW) a b hb
    · refine Finset.sum_congr rfl ?_
      intro k _
      exact scalar_lift p F (r k) x hxW (E.applyZero (w k) a)
        ((E.evMap (w k)).f b)
        (E.evMap_d0 (w k) x (p.pre_mono j hxW) a b hb)

private def asPairing (t : p.R1 E.coeff ⊤) (U : Opens S)
    (v : FieldSection T.sheaf U) : p.R1 F U :=
  (E.evMap v).onCoh ((p.image E.coeff).cohom.restrict (le_top : U ≤ ⊤) t)

private theorem asPairing_linear (t : p.R1 E.coeff ⊤) :
    LinearOnOpens p T F (E.asPairing t) := by
  intro V L W i j v n w r hv
  unfold asPairing
  simp only [Transform.onCoh_res]
  exact E.linear_ev i j v w r hv
    ((p.image E.coeff).cohom.restrict (le_top : W ≤ ⊤) t)

/-- The projection formula in frame coordinates. For a frame of T,
the dual-frame components of the projected section are obtained by
applying R¹p_* to the corresponding coefficient projections. -/
def HasComponents (t : p.R1 E.coeff ⊤) (ω : Form p T F) : Prop :=
  ∀ (U : Opens S) (b : Frame T.sheaf U) (k : Fin b.rank),
    ω.1 U (b.vec k) = (E.evMap (b.vec k)).onCoh
      ((p.image E.coeff).cohom.restrict (le_top : U ≤ ⊤) t)

/-- Expand the given vector field in a frame around each point of V.
The two contractions have the same finite sum on the intersection.
Equality of their germs glues the result over V. -/
private theorem evaluate_of_components (t : p.R1 E.coeff ⊤) (ω : Form p T F)
    (hω : E.HasComponents t ω) (V : Opens S) (v : FieldSection T.sheaf V) :
    ω.1 V v = E.asPairing t V v := by
  apply Subtype.ext
  funext s
  obtain ⟨L, hL, ⟨b⟩⟩ := T.cover s.1
  let W := V ⊓ L
  have i : W ≤ V := inf_le_left
  have j : W ≤ L := inf_le_right
  obtain ⟨r, hr⟩ := b.coordinates V W i j v
  have he : (p.image F).cohom.restrict i (ω.1 V v) =
      (p.image F).cohom.restrict i (E.asPairing t V v) := by
    rw [ω.2 V L W i j v b.rank b.vec r hr,
      E.asPairing_linear t V L W i j v b.rank b.vec r hr]
    refine Finset.sum_congr rfl ?_
    intro k _
    exact congrArg (fun q : p.R1 F L =>
      (p.scalar F W (r k)).onCoh ((p.image F).cohom.restrict j q)) (hω L b k)
  exact congrArg (fun q : p.R1 F W => q.1 ⟨s.1, ⟨s.2, hL⟩⟩) he

private theorem projection_exists (t : p.R1 E.coeff ⊤) :
    ∃ ω : Form p T F, E.HasComponents t ω ∧
      ∀ η : Form p T F, E.HasComponents t η → η = ω := by
  refine ⟨⟨E.asPairing t, E.asPairing_linear t⟩, ?_, ?_⟩
  · intro U b k
    rfl
  · intro η hη
    apply Subtype.ext
    funext V v
    exact E.evaluate_of_components t η hη V v

/-- The unique global form with the projection-formula components. -/
def projection (t : p.R1 E.coeff ⊤) : Form p T F :=
  Classical.choose (E.projection_exists t)

theorem projection_pair (t : p.R1 E.coeff ⊤) (V : Opens S)
    (v : FieldSection T.sheaf V) :
    contract (E.projection t) V v =
      (E.evMap v).onCoh ((p.image E.coeff).cohom.restrict (le_top : V ≤ ⊤) t) :=
  E.evaluate_of_components t (E.projection t)
    (Classical.choose_spec (E.projection_exists t)).1 V v

/-- The Leray edge followed by the projection formula. -/
def rho (α : E.coeff.H1 ⊤) : Form p T F :=
  E.projection (p.edge E.coeff α)

/-- Naturality of the sheafification unit for the local evaluation map. -/
theorem eval_eta (v : FieldSection T.sheaf V) (a : E.coeff.H1 (p.pre V)) :
    (E.evMap v).onCoh (p.eta E.coeff V a) =
      p.eta F V (E.evaluationH1 v a) := by
  first
    | exact (E.evMap v).onCoh_unit a
    | have h := (E.evMap v).natural ((p.image E.coeff).associated.unit V a)
      rw [(E.evMap v).onSharp_unit] at h
      exact h.symm

end DualTensor

/-- The open-set compatibility used in the proof of Lemma 3.6.
Here p.pre V is X_V and the restriction in the source is the restriction
of the degree-one class to that inverse image. -/
theorem compatibilityOnOpens (p : RingedMap O D) (T : VectorSheaf D)
    (F : Coeff O) (E : DualTensor p T F) (V : Opens S)
    (v : FieldSection T.sheaf V) (α : E.coeff.H1 ⊤) :
    contract (E.rho α) V v =
      p.eta F V (E.evaluationH1 v
        (E.coeff.complex.res (le_top : p.pre V ≤ ⊤) α)) := by
  obtain ⟨_, _, _, _, _, hedge⟩ := degreeOneSheafification p
  unfold DualTensor.rho
  rw [E.projection_pair, hedge E.coeff α V]
  exact E.eval_eta v _

end NzLean.HolomorphicConnections.LerayContraction

end