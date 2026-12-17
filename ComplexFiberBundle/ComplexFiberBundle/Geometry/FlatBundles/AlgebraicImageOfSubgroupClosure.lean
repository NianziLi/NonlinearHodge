import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Data.Complex.Basic
import Mathlib.Topology.Constructible

/-!
Li–Sheng, arXiv:2602.13838v3, proof of Proposition 5.23(i),
`prop:flat_is_monodromy_associated`.

This is the closed-image argument used for the projections of the joint
monodromy closure. We work on the classical complex points of schemes
locally of finite type over ℂ. Their topology is induced by the Zariski
topology of the scheme. The argument allows disconnected groups and
does not require an affine embedding.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Topology

namespace ComplexFiberBundle.Geometry.FlatBundles

/-- A Noetherian scheme locally of finite type over ℂ. We spell out the
local Noetherian condition and the equivalent topological formulation of
Noetherianity by quasi-compactness of all subsets. -/
structure ComplexVariety where
  scheme : Scheme.{0}
  toBase : scheme ⟶ Spec (CommRingCat.of ℂ)
  finiteType : LocallyOfFiniteType toBase
  locallyNoetherian : IsLocallyNoetherian scheme
  compactSets : ∀ s : Set scheme, IsCompact s

namespace ComplexVariety

/-- Over the algebraically closed field ℂ the classical points are the
closed points. The subtype carries their Zariski topology. -/
abbrev Points (A : ComplexVariety) :=
  {x : A.scheme // IsClosed ({x} : Set A.scheme)}

/-- A regular family of classical points can be given by a morphism of
complex schemes. A constant family can also be specified directly by its
complex value. -/
def Regular (A B : ComplexVariety) (u : A.Points → B.Points) : Prop :=
  (∃ f : A.scheme ⟶ B.scheme, f ≫ B.toBase = A.toBase ∧
    ∀ x : A.Points, f x.val = (u x).val) ∨
  ∃ b : B.Points, ∀ x : A.Points, u x = b

theorem regular_id (A : ComplexVariety) : A.Regular A id :=
  Or.inl ⟨𝟙 A.scheme, Category.id_comp A.toBase, fun _ => rfl⟩

theorem regular_const (A B : ComplexVariety) (b : B.Points) :
    A.Regular B (fun _ => b) :=
  Or.inr ⟨b, fun _ => rfl⟩

theorem Regular.continuous {A B : ComplexVariety} {u : A.Points → B.Points}
    (hu : A.Regular B u) : Continuous u := by
  rcases hu with ⟨f, _, hf⟩ | ⟨b, hb⟩
  · have he : (fun x : A.Points => (u x).val) =
        (fun x : A.Points => f x.val) := funext fun x => (hf x).symm
    have hc : Continuous (fun x : A.Points => (u x).val) := by
      rw [he]
      exact f.continuous.comp continuous_subtype_val
    exact hc.subtype_mk (fun x => (u x).property)
  · have he : u = fun _ => b := funext hb
    rw [he]
    exact continuous_const

/-- Regular inversion and jointly regular multiplication. The latter is
expressed by testing multiplication on pairs of regular families with a
common parameter variety. The projections of the product variety give
the universal such pair. -/
structure IsAlgebraicGroup (A : ComplexVariety) [Group A.Points] : Prop where
  regular_inv : A.Regular A (fun x => x⁻¹)
  regular_mul : ∀ (T : ComplexVariety) (u v : T.Points → A.Points),
    T.Regular A u → T.Regular A v → T.Regular A (fun t => u t * v t)

end ComplexVariety

private theorem continuousLeft {A : ComplexVariety} [Group A.Points]
    (hA : A.IsAlgebraicGroup) (b : A.Points) :
    Continuous (fun x : A.Points => b * x) :=
  (hA.regular_mul A (fun _ => b) id (A.regular_const A b) A.regular_id).continuous

private theorem continuousRight {A : ComplexVariety} [Group A.Points]
    (hA : A.IsAlgebraicGroup) (b : A.Points) :
    Continuous (fun x : A.Points => x * b) :=
  (hA.regular_mul A id (fun _ => b) A.regular_id (A.regular_const A b)).continuous

private theorem mapsClosure {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} {f : X → Y} (hf : Continuous f)
    (h : ∀ x ∈ s, f x ∈ closure t) {x : X} (hx : x ∈ closure s) :
    f x ∈ closure t := by
  have hi : s ⊆ f ⁻¹' closure t := fun a ha => h a ha
  exact closure_minimal hi (isClosed_closure.preimage hf) hx

/-- The two successive applications of continuity use translations in
one variable at a time. This works for the Zariski topology. -/
private def subgroupClosure {A : ComplexVariety} [Group A.Points]
    (hA : A.IsAlgebraicGroup) (D : Subgroup A.Points) : Subgroup A.Points where
  carrier := closure (D : Set A.Points)
  one_mem' := subset_closure D.one_mem
  inv_mem' := by
    intro x hx
    refine mapsClosure hA.regular_inv.continuous ?_ hx
    intro d hd
    exact subset_closure (D.inv_mem hd)
  mul_mem' := by
    intro x y hx hy
    refine mapsClosure (continuousRight hA y) ?_ hx
    intro d hd
    refine mapsClosure (continuousLeft hA d) ?_ hy
    intro e he
    exact subset_closure (D.mul_mem hd he)

/-- A nonempty closed subset of a Noetherian T₀ space has a closed
point. Otherwise successive proper specializations give increasing open
sets whose union has no finite subcover. -/
private theorem closedPointInClosed {X : Type*} [TopologicalSpace X] [T0Space X]
    (hX : ∀ s : Set X, IsCompact s) {Z : Set X}
    (hZ : IsClosed Z) (hne : Z.Nonempty) :
    ∃ x ∈ Z, IsClosed ({x} : Set X) := by
  classical
  by_contra hnone
  have step : ∀ x : Z, ∃ y : Z,
      y.val ∈ closure ({x.val} : Set X) ∧
      x.val ∉ closure ({y.val} : Set X) := by
    intro x
    have hn : ¬ closure ({x.val} : Set X) ⊆ {x.val} := by
      intro h
      apply hnone
      refine ⟨x.val, x.property, ?_⟩
      have he : closure ({x.val} : Set X) = {x.val} :=
        Set.Subset.antisymm h subset_closure
      rw [← he]
      exact isClosed_closure
    obtain ⟨y, hy, hyx⟩ := Set.not_subset.mp hn
    have hyZ : y ∈ Z :=
      closure_minimal (Set.singleton_subset_iff.mpr x.property) hZ hy
    refine ⟨⟨y, hyZ⟩, hy, ?_⟩
    intro hxy
    have he : y = x.val :=
      ((specializes_iff_mem_closure.mpr hxy).antisymm
        (specializes_iff_mem_closure.mpr hy)).eq
    exact hyx he
  let d : Z → Z := fun x => Classical.choose (step x)
  have hd (x : Z) : (d x).val ∈ closure ({x.val} : Set X) ∧
      x.val ∉ closure ({(d x).val} : Set X) :=
    Classical.choose_spec (step x)
  obtain ⟨p, hp⟩ := hne
  let z : ℕ → Z := Nat.rec (motive := fun _ => ↥Z) ⟨p, hp⟩ (fun _ x => d x)
  let C (n : ℕ) : Set X := closure {(z n).val}
  have hc : Antitone C := by
    apply antitone_nat_of_succ_le
    intro n
    exact closure_minimal (Set.singleton_subset_iff.mpr (hd (z n)).1) isClosed_closure
  let U (n : ℕ) : Set X := (C n)ᶜ
  obtain ⟨t, ht⟩ := (hX (⋃ n, U n)).elim_finite_subcover U
    (fun _ => isClosed_closure.isOpen_compl) (fun _ hx => hx)
  let n : ℕ := t.sup id
  have hm : (z n).val ∈ ⋃ k, U k :=
    Set.mem_iUnion.mpr ⟨n + 1, (hd (z n)).2⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (ht hm)
  obtain ⟨hjt, hjn⟩ := Set.mem_iUnion.mp hj
  have hle : j ≤ n := Finset.le_sup (f := id) hjt
  have hn : (z n).val ∈ C n := subset_closure (Set.mem_singleton _)
  exact hjn (hc hle hn)

private theorem closedConstructible {X : Type*} [TopologicalSpace X]
    (hX : ∀ s : Set X, IsCompact s) {Z : Set X} (hZ : IsClosed Z) :
    IsConstructible Z := by
  apply IsConstructible.of_compl
  change Zᶜ ∈ BooleanSubalgebra.closure {U : Set X | IsOpen U ∧ IsRetrocompact U}
  apply BooleanSubalgebra.subset_closure
  refine ⟨hZ.isOpen_compl, ?_⟩
  intro U _ _
  exact hX _

/-- Scheme-theoretic Chevalley gives a constructible set in the ambient
scheme. Over a closed target point the nonempty closed fiber meets the
closed points of the source, giving precisely the classical image. -/
private theorem regularImage {A B : ComplexVariety} {u : A.Points → B.Points}
    (hu : A.Regular B u) {C : Set A.Points} (hC : IsClosed C) (hne : C.Nonempty) :
    ∃ T : Set B.scheme, IsConstructible T ∧
      ∀ y : B.Points, y ∈ u '' C ↔ y.val ∈ T := by
  rcases hu with ⟨f, hf, hpoints⟩ | ⟨b, hb⟩
  · have hrepr : ∃ Z : Set A.scheme, IsClosed Z ∧
        (Subtype.val : A.Points → A.scheme) ⁻¹' Z = C :=
      isClosed_induced_iff.mp hC
    obtain ⟨Z, hZ, he⟩ := hrepr
    letI : IsLocallyNoetherian B.scheme := B.locallyNoetherian
    letI : LocallyOfFiniteType B.toBase := B.finiteType
    letI : LocallyOfFiniteType (f ≫ B.toBase) := by
      rw [hf]
      exact A.finiteType
    letI : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f B.toBase
    letI : LocallyOfFinitePresentation f := inferInstance
    letI : QuasiCompact f := by
      constructor
      repeat' first | exact A.compactSets _ | intro
    letI : CompactSpace B.scheme := ⟨B.compactSets _⟩
    letI : QuasiSeparatedSpace B.scheme := by
      constructor
      repeat' first | exact B.compactSets _ | intro
    refine ⟨f '' Z, Scheme.Hom.isConstructible_image f
      (closedConstructible A.compactSets hZ), ?_⟩
    rw [← he]
    intro y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.val, hx, hpoints x⟩
    · rintro ⟨p, hp, hpy⟩
      have hW : IsClosed (Z ∩ f ⁻¹' ({y.val} : Set B.scheme)) :=
        hZ.inter (y.property.preimage f.continuous)
      obtain ⟨q, hq, hclosed⟩ :=
        closedPointInClosed A.compactSets hW ⟨p, hp, hpy⟩
      let x : A.Points := ⟨q, hclosed⟩
      refine ⟨x, hq.1, Subtype.ext ?_⟩
      exact (hpoints x).symm.trans hq.2
  · obtain ⟨x, hx⟩ := hne
    refine ⟨{b.val}, closedConstructible B.compactSets b.property, ?_⟩
    intro y
    constructor
    · rintro ⟨z, _, rfl⟩
      exact congrArg (Subtype.val : B.Points → B.scheme) (hb z)
    · intro hy
      have he : y = b := Subtype.ext hy
      exact ⟨x, hx, (hb x).trans he.symm⟩

/-- On some nonempty relatively open part of every open set meeting L,
membership in the given set is constant. -/
private def HasOpenPiece {X Y : Type*} [TopologicalSpace X]
    (i : X → Y) (L : Set X) (s : Set Y) : Prop :=
  ∀ U : Set X, IsOpen U → (U ∩ L).Nonempty →
    ∃ V : Set X, IsOpen V ∧ (V ∩ L).Nonempty ∧ V ⊆ U ∧
      ∀ x ∈ V ∩ L, ∀ y ∈ V ∩ L, i x ∈ s ↔ i y ∈ s

private theorem combinePieces {X Y : Type*} [TopologicalSpace X]
    {i : X → Y} {L : Set X} {s t w : Set Y}
    (hs : HasOpenPiece i L s) (ht : HasOpenPiece i L t)
    (hw : ∀ y z : Y, (y ∈ s ↔ z ∈ s) → (y ∈ t ↔ z ∈ t) →
      (y ∈ w ↔ z ∈ w)) : HasOpenPiece i L w := by
  intro U hU hUL
  obtain ⟨V, hV, hVL, hVU, hvs⟩ := hs U hU hUL
  obtain ⟨W, hW, hWL, hWV, hwt⟩ := ht V hV hVL
  refine ⟨W, hW, hWL, fun _ hx => hVU (hWV hx), ?_⟩
  intro x hx y hy
  exact hw (i x) (i y)
    (hvs x ⟨hWV hx.1, hx.2⟩ y ⟨hWV hy.1, hy.2⟩) (hwt x hx y hy)

/-- The open-piece property is a Boolean subalgebra containing the open
sets. This proves the dense-constructible open-set step directly from
the definition of constructibility. -/
private theorem constructiblePiece {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {i : X → Y} (hi : Continuous i) (L : Set X)
    {s : Set Y} (hs : IsConstructible s) : HasOpenPiece i L s := by
  classical
  have ho : ∀ t : Set Y, IsOpen t → HasOpenPiece i L t := by
    intro t ht U hU hUL
    by_cases h : ((U ∩ i ⁻¹' t) ∩ L).Nonempty
    · refine ⟨U ∩ i ⁻¹' t, hU.inter (ht.preimage hi), h, fun _ hx => hx.1, ?_⟩
      intro x hx y hy
      exact ⟨fun _ => hy.1.2, fun _ => hx.1.2⟩
    · refine ⟨U, hU, hUL, fun _ hx => hx, ?_⟩
      intro x hx y hy
      exact ⟨fun hxt => False.elim (h ⟨x, ⟨hx.1, hxt⟩, hx.2⟩),
        fun hyt => False.elim (h ⟨y, ⟨hy.1, hyt⟩, hy.2⟩)⟩
  have hbot := ho ∅ isOpen_empty
  have htop := ho Set.univ isOpen_univ
  have hcompl : ∀ {t : Set Y}, HasOpenPiece i L t → HasOpenPiece i L tᶜ := by
    intro t ht U hU hUL
    obtain ⟨V, hV, hVL, hVU, hv⟩ := ht U hU hUL
    exact ⟨V, hV, hVL, hVU, fun x hx y hy => not_congr (hv x hx y hy)⟩
  have hunion : ∀ {t v : Set Y}, HasOpenPiece i L t → HasOpenPiece i L v →
      HasOpenPiece i L (t ∪ v) := by
    intro t v ht hv
    exact combinePieces ht hv (fun _ _ a b => or_congr a b)
  have hinter : ∀ {t v : Set Y}, HasOpenPiece i L t → HasOpenPiece i L v →
      HasOpenPiece i L (t ∩ v) := by
    intro t v ht hv
    exact combinePieces ht hv (fun _ _ a b => and_congr a b)
  let D : BooleanSubalgebra (Set Y) := by
    repeat' constructor
    all_goals try exact {t : Set Y | HasOpenPiece i L t}
    all_goals
      first
      | exact hbot
      | exact htop
      | exact @hcompl
      | (intro a b c d; apply hunion <;> assumption)
      | (intro a b c d; apply hinter <;> assumption)
  have hle : BooleanSubalgebra.closure
      {U : Set Y | IsOpen U ∧ IsRetrocompact U} ≤ D := by
    apply BooleanSubalgebra.closure_le.mpr
    intro U hU
    exact ho U hU.1
  exact hle hs

/-- A constructible subgroup contains a relatively open piece of its
closure. Translating this piece and using density proves closedness. -/
private theorem constructibleSubgroupClosed {A : ComplexVariety} [Group A.Points]
    (hA : A.IsAlgebraicGroup) (K : Subgroup A.Points)
    {T : Set A.scheme} (hT : IsConstructible T)
    (hK : ∀ x : A.Points, x ∈ K ↔ x.val ∈ T) :
    closure (K : Set A.Points) ⊆ (K : Set A.Points) := by
  let L := subgroupClosure hA K
  have hstart : (Set.univ ∩ (L : Set A.Points)).Nonempty :=
    ⟨1, Set.mem_univ _, L.one_mem⟩
  have hp := constructiblePiece (i := (Subtype.val : A.Points → A.scheme))
    continuous_subtype_val (L : Set A.Points) hT
  obtain ⟨O, hO, ⟨x, hxO, hxL⟩, _, hconst⟩ := hp Set.univ isOpen_univ hstart
  change x ∈ closure (K : Set A.Points) at hxL
  obtain ⟨o, hoO, hoK⟩ := mem_closure_iff.mp hxL O hO hxO
  have hoL : o ∈ L := subset_closure hoK
  have hOK : ∀ y ∈ O, y ∈ L → y ∈ K := by
    intro y hy hyL
    exact (hK y).mpr ((hconst o ⟨hoO, hoL⟩ y ⟨hy, hyL⟩).mp ((hK o).mp hoK))
  intro b hb
  have hbo : b * o ∈ closure (K : Set A.Points) := L.mul_mem hb hoL
  let W : Set A.Points := (fun z : A.Points => b⁻¹ * z) ⁻¹' O
  have hW : IsOpen W := hO.preimage (continuousLeft hA b⁻¹)
  have hboW : b * o ∈ W := by
    change b⁻¹ * (b * o) ∈ O
    rw [inv_mul_cancel_left]
    exact hoO
  obtain ⟨k, hkW, hkK⟩ := mem_closure_iff.mp hbo W hW hboW
  have hkL : k ∈ L := subset_closure hkK
  have hbk : b⁻¹ * k ∈ K := hOK _ hkW (L.mul_mem (L.inv_mem hb) hkL)
  change b ∈ K
  simpa only [mul_inv_rev, inv_inv, mul_inv_cancel_left] using
    K.mul_mem hkK (K.inv_mem hbk)

/-- An algebraic homomorphism of possibly disconnected complex algebraic
groups commutes with the Zariski closure of every subgroup. -/
theorem algebraic_image_subgroup_closure
    (A B : ComplexVariety) [Group A.Points] [Group B.Points]
    (hA : A.IsAlgebraicGroup) (hB : B.IsAlgebraicGroup)
    (a : A.Points →* B.Points) (ha : A.Regular B a) (D : Subgroup A.Points) :
    a '' (closure (D : Set A.Points)) = closure (a '' (D : Set A.Points)) := by
  let C := subgroupClosure hA D
  let K := C.map a
  have hC : IsClosed (C : Set A.Points) := by
    change IsClosed (closure (D : Set A.Points))
    exact isClosed_closure
  obtain ⟨T, hT, hK⟩ := regularImage ha hC ⟨1, C.one_mem⟩
  have hclosedK : closure (K : Set B.Points) ⊆ (K : Set B.Points) :=
    constructibleSubgroupClosed hB K hT hK
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine mapsClosure ha.continuous ?_ hx
    intro d hd
    exact subset_closure ⟨d, hd, rfl⟩
  · have hi : a '' (D : Set A.Points) ⊆ (K : Set B.Points) := by
      rintro _ ⟨d, hd, rfl⟩
      exact ⟨d, subset_closure hd, rfl⟩
    exact Set.Subset.trans (closure_mono hi) hclosedK

end ComplexFiberBundle.Geometry.FlatBundles

end
