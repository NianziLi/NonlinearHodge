import ComplexFiberBundle.Geometry.Suspension.SuspensionNativeMetric
import ComplexFiberBundle.Geometry.Suspension.SuspensionMaps
import ComplexFiberBundle.Geometry.Suspension.SuspensionTopology
import ComplexFiberBundle.Topology.Coverings.UniversalDeck
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
Li–Sheng, arXiv:2602.13838v3, §5, the flat bundle identification
preceding Lemma 5.12, around source line 1945.

We use the project's diagonal orbit quotient and its complex suspension
atlas. The argument compares that atlas with every continuous local
section of the covering. The two applications use the representation
on Y and the left regular representation on G.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

open Set Filter Topology TopologicalSpace
open scoped Manifold
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.Suspension

namespace NzLean.NonlinearHarmonicMetrics.FlatQuotientBundleCharts

universe u

section DeckCoordinates

variable {S E : Type u} [TopologicalSpace S] [TopologicalSpace E]

/-- The covering and the stated simple transitivity of its deck action. -/
structure CoverData (Γ : Type u) [Group Γ] [MulAction Γ E] (p : E → S) : Prop where
  cover : IsCoveringMap p
  onto : Function.Surjective p
  preserve : ∀ g : Γ, ∀ a : E, p (g • a) = p a
  free : ∀ (a : E) (g h : Γ), g • a = h • a → g = h
  transitive : ∀ a b : E, p a = p b → ∃ g : Γ, g • a = b

/-- An arbitrary continuous covering section on an open domain. -/
structure Sheet (p : E → S) where
  domain : Opens S
  lift : domain → E
  over : ∀ s, p (lift s) = s.val
  continuous : Continuous lift

variable {Γ : Type u} [Group Γ] [MulAction Γ E]
  {p : E → S} (d : CoverData Γ p)

/-- Extend the section set-theoretically to express differentiability
on open sets using maps defined on the ambient spaces. Regularity is
asserted only on the original domain. -/
def anchor (σ : Sheet p) (s : S) : E := by
  classical
  exact if h : s ∈ σ.domain then σ.lift ⟨s,h⟩ else (d.onto s).choose

theorem anchor_on (σ : Sheet p) {s : S} (hs : s ∈ σ.domain) :
    anchor d σ s = σ.lift ⟨s,hs⟩ := by
  classical
  rw [anchor, dite_eq_left hs]

theorem anchor_over (σ : Sheet p) (s : S) : p (anchor d σ s) = s := by
  classical
  by_cases hs : s ∈ σ.domain
  · rw [anchor_on d σ hs]
    exact σ.over ⟨s,hs⟩
  · rw [anchor, dite_eq_right hs]
    exact (d.onto s).choose_spec

theorem anchor_cont (σ : Sheet p) {s : S} (hs : s ∈ σ.domain) :
    ContinuousAt (anchor d σ) s := by
  have h : ContinuousOn (anchor d σ) (σ.domain : Set S) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : (σ.domain : Set S).domRestrict (anchor d σ) = σ.lift :=
      funext fun x => anchor_on d σ x.property
    rw [e]
    exact σ.continuous
  exact h.continuousAt (σ.domain.isOpen.mem_nhds hs)

/-- The unique deck element carrying the chosen lift of p(a) to a. -/
def deckLabel (σ : Sheet p) (a : E) : Γ :=
  (d.transitive (anchor d σ (p a)) a (anchor_over d σ (p a))).choose

theorem label_spec (σ : Sheet p) (a : E) :
    deckLabel d σ a • anchor d σ (p a) = a :=
  (d.transitive (anchor d σ (p a)) a (anchor_over d σ (p a))).choose_spec

theorem label_anchor (σ : Sheet p) (s : S) :
    deckLabel d σ (anchor d σ s) = 1 := by
  apply d.free (anchor d σ s)
  have h := label_spec d σ (anchor d σ s)
  rw [anchor_over d σ] at h
  exact h.trans (one_smul Γ (anchor d σ s)).symm

theorem label_mul (σ : Sheet p) (a : E) (g : Γ) :
    deckLabel d σ (g • a) = g * deckLabel d σ a := by
  apply d.free (anchor d σ (p a))
  have h := label_spec d σ (g • a)
  rw [d.preserve] at h
  rw [h, mul_smul, label_spec d σ]

/-- The overlap convention is τ(s) = shift(σ,τ,s) • σ(s). -/
def shift (σ τ : Sheet p) (s : S) : Γ :=
  deckLabel d σ (anchor d τ s)

theorem shift_spec (σ τ : Sheet p) (s : S) :
    shift d σ τ s • anchor d σ s = anchor d τ s := by
  have h := label_spec d σ (anchor d τ s)
  rw [anchor_over d τ] at h
  exact h

/-- Extract the identity sheet of one of the project's deck charts. -/
def atlasSheet [TopologicalSpace Γ] [DiscreteTopology Γ] {U : Opens S}
    (C : DeckChart p d.preserve U) : Sheet p where
  domain := U
  lift s := (C.product.symm (s,1)).val
  over s := by
    rw [← C.base (C.product.symm (s,1)), C.product.apply_symm_apply]
  continuous := (C.product.symm.continuous_toFun.comp
    (continuous_id.prodMk continuous_const)).subtype_val

def regularAtlas [TopologicalSpace Γ] [DiscreteTopology Γ]
    [ContinuousConstSMul Γ E] : DeckAtlas p d.preserve :=
  deckAtlasOfRegularCovering p d.preserve d.cover d.onto d.free d.transitive

include d in
theorem hasSheet [ContinuousConstSMul Γ E] (s : S) :
    ∃ σ : Sheet p, s ∈ σ.domain := by
  letI : TopologicalSpace Γ := ⊥
  letI : DiscreteTopology Γ := ⟨rfl⟩
  let A := regularAtlas d
  exact ⟨atlasSheet d (U := A.domain s) (A.chart s), A.mem s⟩

include d in
private theorem local_inj [ContinuousConstSMul Γ E] (a : E) :
    ∃ V : Set E, V ∈ 𝓝 a ∧ Set.InjOn p V := by
  letI : TopologicalSpace Γ := ⊥
  letI : DiscreteTopology Γ := ⟨rfl⟩
  let A := regularAtlas d
  let U := A.domain (p a)
  let C : DeckChart p d.preserve U := A.chart (p a)
  let a₀ : {b : E // p b ∈ U} := ⟨a,A.mem (p a)⟩
  let W := {b : {v : E // p v ∈ U} | (C.product b).2 = (C.product a₀).2}
  have hW : IsOpen W :=
    (isOpen_discrete ({(C.product a₀).2} : Set Γ)).preimage
      C.product.continuous_toFun.snd
  obtain ⟨V,hV,hpre⟩ : ∃ V : Set E, IsOpen V ∧
      (fun b : {v : E // p v ∈ U} => b.val) ⁻¹' V = W :=
    isOpen_induced_iff.mp hW
  have h₀ : a₀ ∈ W := rfl
  rw [← hpre] at h₀
  have hVa : a ∈ V := h₀
  have hU : p ⁻¹' (U : Set S) ∈ 𝓝 a :=
    (U.isOpen.preimage d.cover.continuous).mem_nhds (A.mem (p a))
  refine ⟨V ∩ p ⁻¹' (U : Set S), inter_mem (hV.mem_nhds hVa) hU, ?_⟩
  have same (b : {v : E // p v ∈ U}) (hb : b.val ∈ V) :
      (C.product b).2 = (C.product a₀).2 := by
    have h : b ∈ W := by
      rw [← hpre]
      exact hb
    exact h
  intro b hb c hc hbc
  let b' : {v : E // p v ∈ U} := ⟨b,hb.2⟩
  let c' : {v : E // p v ∈ U} := ⟨c,hc.2⟩
  have h₁ : (C.product b').1 = (C.product c').1 := by
    apply Subtype.ext
    rw [C.base, C.base]
    exact hbc
  have h₂ : (C.product b').2 = (C.product c').2 :=
    (same b' hb.1).trans (same c' hc.1).symm
  exact congrArg Subtype.val (C.product.injective (Prod.ext h₁ h₂))

/-- Near a lift, its section translated by the fixed deck label stays
in the same injective covering neighborhood. -/
theorem label_near [ContinuousConstSMul Γ E] (σ : Sheet p) {a : E}
    (ha : p a ∈ σ.domain) :
    ∀ᶠ b in 𝓝 a, deckLabel d σ b = deckLabel d σ a := by
  obtain ⟨W,hW,hi⟩ := local_inj d a
  let g := deckLabel d σ a
  have hσ : Tendsto (anchor d σ) (𝓝 (p a)) (𝓝 (anchor d σ (p a))) :=
    anchor_cont d σ ha
  have hg : Continuous (fun v : E => g • v) := continuous_const_smul g
  have hlim := (hg.tendsto (anchor d σ (p a))).comp
    (hσ.comp (d.cover.continuous.tendsto a))
  have hg₀ : g • anchor d σ (p a) = a := label_spec d σ a
  have hmem : W ∈ 𝓝 (g • anchor d σ (p a)) := by
    rw [hg₀]
    exact hW
  have hsub : ∀ᶠ b in 𝓝 a, g • anchor d σ (p b) ∈ W :=
    hlim.eventually (show ∀ᶠ b in 𝓝 (g • anchor d σ (p a)), b ∈ W from hmem)
  filter_upwards [hW,hsub] with b hb hb'
  apply d.free (anchor d σ (p b))
  have he : g • anchor d σ (p b) = b :=
    hi hb' hb (by rw [d.preserve, anchor_over d σ])
  exact (label_spec d σ b).trans he.symm

theorem shift_near [ContinuousConstSMul Γ E] (σ τ : Sheet p) {s : S}
    (hs : s ∈ σ.domain) (ht : s ∈ τ.domain) :
    ∀ᶠ t in 𝓝 s, shift d σ τ t = shift d σ τ s := by
  have h : Tendsto (anchor d τ) (𝓝 s) (𝓝 (anchor d τ s)) :=
    anchor_cont d τ ht
  have hu : p (anchor d τ s) ∈ σ.domain := by
    rw [anchor_over d τ]
    exact hs
  exact h.eventually (label_near d σ hu)

/-- The covering, finite subcover, representative labels and overlap labels. -/
def DeckFacts : Prop :=
  (∀ s : S, ∃ σ : Sheet p, s ∈ σ.domain) ∧
  (∃ t : Finset (Sheet p), (Set.univ : Set S) ⊆ ⋃ σ ∈ t, (σ.domain : Set S)) ∧
  (∀ (σ : Sheet p) (a : E) (ha : p a ∈ σ.domain),
    deckLabel d σ a • σ.lift ⟨p a,ha⟩ = a ∧
    (∀ᶠ b in 𝓝 a, deckLabel d σ b = deckLabel d σ a)) ∧
  (∀ (σ : Sheet p) (a : E) (g : Γ),
    deckLabel d σ (g • a) = g * deckLabel d σ a) ∧
  ∀ (σ τ : Sheet p) (s : S) (hs : s ∈ σ.domain) (ht : s ∈ τ.domain),
    shift d σ τ s • σ.lift ⟨s,hs⟩ = τ.lift ⟨s,ht⟩ ∧
    (∀ g : Γ, g • σ.lift ⟨s,hs⟩ = τ.lift ⟨s,ht⟩ → g = shift d σ τ s) ∧
    ∀ᶠ t in 𝓝 s, shift d σ τ t = shift d σ τ s

theorem deckFacts [ContinuousConstSMul Γ E] [CompactSpace S] : DeckFacts d := by
  classical
  refine ⟨hasSheet d, ?_, ?_, label_mul d, ?_⟩
  · apply isCompact_univ.elim_finite_subcover
      (fun σ : Sheet p => (σ.domain : Set S)) (fun σ => σ.domain.isOpen)
    intro s _
    exact Set.mem_iUnion.mpr (hasSheet d s)
  · intro σ a ha
    refine ⟨?_,label_near d σ ha⟩
    rw [← anchor_on d σ ha]
    exact label_spec d σ a
  · intro σ τ s hs ht
    have h := shift_spec d σ τ s
    rw [anchor_on d σ hs, anchor_on d τ ht] at h
    exact ⟨h, fun g hg => d.free _ g _ (hg.trans h.symm), shift_near d σ τ hs ht⟩

end DeckCoordinates

section QuotientCoordinates

variable {S E Γ Z : Type u} [TopologicalSpace S] [TopologicalSpace E]
  [Group Γ] [MulAction Γ E] [MulAction Γ Z]
  {p : E → S} (d : CoverData Γ p)

/-- The inverse coordinate descends through the actual orbit relation.
The change of label by left multiplication cancels the change of the
second component of the representative. -/
def readCoord (σ : Sheet p) : Total Γ E Z → S × Z :=
  Quotient.lift (fun v : E × Z => (p v.1,(deckLabel d σ v.1)⁻¹ • v.2)) (by
    intro x y h
    obtain ⟨g,hg⟩ := h
    change g • y = x at hg
    rw [← hg]
    change (p (g • y.1),(deckLabel d σ (g • y.1))⁻¹ • (g • y.2)) =
      (p y.1,(deckLabel d σ y.1)⁻¹ • y.2)
    rw [d.preserve, label_mul d σ, mul_inv_rev, mul_smul, inv_smul_smul])

/-- The ambient equivalence restricts to the desired local product chart. -/
def frame (σ : Sheet p) : S × Z ≃ Total Γ E Z where
  toFun x := quotientMap (anchor d σ x.1,x.2)
  invFun := readCoord d σ
  left_inv x := by
    change (p (anchor d σ x.1),(deckLabel d σ (anchor d σ x.1))⁻¹ • x.2) = x
    rw [anchor_over d σ, label_anchor d σ, inv_one, one_smul]
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h v =>
      change quotientMap (Γ := Γ) (anchor d σ (p v.1),(deckLabel d σ v.1)⁻¹ • v.2) =
        quotientMap (Γ := Γ) v
      symm
      apply Quotient.sound
      refine ⟨deckLabel d σ v.1, Prod.ext (label_spec d σ v.1) ?_⟩
      change deckLabel d σ v.1 • ((deckLabel d σ v.1)⁻¹ • v.2) = v.2
      rw [smul_smul, mul_inv_cancel, one_smul]

theorem frame_project (σ : Sheet p) (x : S × Z) :
    project p d.preserve (frame d σ x) = x.1 :=
  anchor_over d σ x.1

theorem coord_project (σ : Sheet p) (q : Total Γ E Z) :
    ((frame d σ).symm q).1 = project p d.preserve q :=
  Quotient.inductionOn q (fun _ => rfl)

def rebase (σ τ : Sheet p) (x : S × Z) : S × Z :=
  (x.1,shift d σ τ x.1 • x.2)

theorem coord_change (σ τ : Sheet p) (x : S × Z) :
    (frame d τ).symm (frame d σ x) = rebase d σ τ x := by
  apply (frame (Z := Z) d τ).injective
  rw [Equiv.apply_symm_apply]
  symm
  change quotientMap (Γ := Γ) (anchor d τ x.1,shift d σ τ x.1 • x.2) =
    quotientMap (Γ := Γ) (anchor d σ x.1,x.2)
  apply Quotient.sound
  exact ⟨shift d σ τ x.1, Prod.ext (shift_spec d σ τ x.1) rfl⟩

variable [TopologicalSpace Z]

/-- A homeomorphism U × Z → Q restricted over U, with both formulas. -/
def RestrictedChart (σ : Sheet p) : Prop :=
  ∃ e : (σ.domain × Z) ≃ₜ RestrictedTarget p d.preserve σ.domain Z,
    (∀ (s : σ.domain) (z : Z),
      (e (s,z)).val = quotientMap (Γ := Γ) (σ.lift s,z)) ∧
    (∀ x, project p d.preserve (e x).val = x.1.val) ∧
    ∀ (a : E) (z : Z) (ha : p a ∈ σ.domain),
      e.symm ⟨quotientMap (Γ := Γ) (a,z),ha⟩ =
        (⟨p a,ha⟩,(deckLabel d σ a)⁻¹ • z)

private theorem restricted_homeomorph (σ : Sheet p)
    (hf : ∀ x : S × Z, x.1 ∈ σ.domain → ContinuousAt (frame d σ) x)
    (hg : ∀ q : Total Γ E Z, project p d.preserve q ∈ σ.domain →
      ContinuousAt (frame d σ).symm q) : RestrictedChart (Z := Z) d σ := by
  let F := frame (Z := Z) d σ
  let f : σ.domain × Z → RestrictedTarget p d.preserve σ.domain Z := fun x =>
    ⟨F (x.1.val,x.2),by
      change project p d.preserve (frame d σ (x.1.val,x.2)) ∈ σ.domain
      rw [frame_project d σ]
      exact x.1.property⟩
  let g : RestrictedTarget p d.preserve σ.domain Z → σ.domain × Z := fun q =>
    (⟨(F.symm q.val).1,by
      change ((frame d σ).symm q.val).1 ∈ σ.domain
      rw [coord_project d σ]
      exact q.property⟩,(F.symm q.val).2)
  have cf : Continuous f := by
    have hi : Continuous (fun x : σ.domain × Z => (x.1.val,x.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have h : Continuous (fun x : σ.domain × Z => F (x.1.val,x.2)) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      have ht : Tendsto F (𝓝 (x.1.val,x.2)) (𝓝 (F (x.1.val,x.2))) :=
        hf (x.1.val,x.2) x.1.property
      exact ht.comp (hi.tendsto x)
    exact h.subtype_mk (fun x => (f x).property)
  have cg : Continuous g := by
    have h : Continuous (fun q : RestrictedTarget p d.preserve σ.domain Z =>
        F.symm q.val) := by
      apply continuous_iff_continuousAt.mpr
      intro q
      have ht : Tendsto F.symm (𝓝 q.val) (𝓝 (F.symm q.val)) :=
        hg q.val q.property
      exact ht.comp (continuous_subtype_val.tendsto q)
    exact (h.fst.subtype_mk (fun q => (g q).1.property)).prodMk h.snd
  let e : (σ.domain × Z) ≃ₜ RestrictedTarget p d.preserve σ.domain Z := {
    toFun := f
    invFun := g
    left_inv := by
      intro x
      have h := F.symm_apply_apply (x.1.val,x.2)
      apply Prod.ext
      · apply Subtype.ext
        change (F.symm (F (x.1.val,x.2))).1 = x.1.val
        rw [h]
      · change (F.symm (F (x.1.val,x.2))).2 = x.2
        rw [h]
    right_inv := fun q => Subtype.ext (F.apply_symm_apply q.val)
    continuous_toFun := cf
    continuous_invFun := cg }
  refine ⟨e, ?_, ?_, ?_⟩
  · intro s z
    exact congrArg (fun a : E => quotientMap (Γ := Γ) (a,z))
      (anchor_on d σ s.property)
  · intro x
    exact frame_project d σ (x.1.val,x.2)
  · intro a z ha
    rfl

end QuotientCoordinates

section RepresentationFormulas

variable {S E Γ G : Type u} [TopologicalSpace S] [TopologicalSpace E]
  [Group Γ] [MulAction Γ E] [Group G] {p : E → S}
  (d : CoverData Γ p) (ρ : Γ →* G) (Z : Type u) [MulAction G Z]

/-- The formulas exhibit ρ explicitly, including the inverse in the
representative formula and the positive power in the overlap formula. -/
def RepresentationFormulas : Prop :=
  letI : MulAction Γ Z := MulAction.compHom Z ρ
  (∀ (σ : Sheet p) (s : σ.domain) (z : Z),
    frame d σ (s.val,z) = quotientMap (Γ := Γ) (σ.lift s,z)) ∧
  (∀ (σ : Sheet p) (a : E) (z : Z),
    (frame d σ).symm (quotientMap (Γ := Γ) (a,z)) =
      (p a,(ρ (deckLabel d σ a))⁻¹ • z)) ∧
  ∀ (σ τ : Sheet p) (s : S) (z : Z),
    (frame d τ).symm (frame d σ (s,z)) = (s,ρ (shift d σ τ s) • z)

theorem representationFormulas : RepresentationFormulas d ρ Z := by
  letI : MulAction Γ Z := MulAction.compHom Z ρ
  refine ⟨?_, ?_, ?_⟩
  · intro σ s z
    exact congrArg (fun a : E => quotientMap (Γ := Γ) (a,z))
      (anchor_on d σ s.property)
  · intro σ a z
    change (p a,ρ ((deckLabel d σ a)⁻¹) • z) =
      (p a,(ρ (deckLabel d σ a))⁻¹ • z)
    rw [map_inv]
  · intro σ τ s z
    exact coord_change d σ τ (s,z)

end RepresentationFormulas

abbrev cm (B : ComplexManifold.{u}) := 𝓘(ℂ,B.model)

abbrev pm (B Z : ComplexManifold.{u}) := (cm B).prod (cm Z)

abbrev qm (B Z : ComplexManifold.{u}) := 𝓘(ℂ,B.model × Z.model)

private theorem manifoldOf (M : ComplexManifold.{u}) :
    IsManifold (cm M) ⊤ M.carrier := inferInstance

section ComplexCharts

variable {B : ComplexManifold.{u}} {E Γ : Type u}
  [TopologicalSpace E] [Group Γ] [MulAction Γ E]
  {p : E → B.carrier} (d : CoverData Γ p)
  (Z : ComplexManifold.{u}) [MulAction Γ Z.carrier]

/-- Complex differentiability of both ambient maps at all points of the
respective open chart domains expresses biholomorphicity of their restrictions. -/
def ChartRegular (c : ChartedSpace (B.model × Z.model) (Total Γ E Z.carrier))
    (σ : Sheet p) : Prop :=
  letI := c
  (∀ x : B.carrier × Z.carrier, x.1 ∈ σ.domain →
    MDifferentiableAt (pm B Z) (qm B Z) (frame d σ) x) ∧
  (∀ q : Total Γ E Z.carrier, project p d.preserve q ∈ σ.domain →
    MDifferentiableAt (qm B Z) (pm B Z) (frame d σ).symm q)

/-- The manifold and bundle conclusions on the actual quotient topology. -/
def BundleCharts (c : ChartedSpace (B.model × Z.model) (Total Γ E Z.carrier)) : Prop :=
  letI := c
  T2Space (Total Γ E Z.carrier) ∧
  SecondCountableTopology (Total Γ E Z.carrier) ∧
  IsManifold (qm B Z) ⊤ (Total Γ E Z.carrier) ∧
  MDifferentiable (qm B Z) (cm B) (project (Y := Z.carrier) p d.preserve) ∧
  (∀ σ : Sheet p, RestrictedChart (Z := Z.carrier) d σ ∧
    ChartRegular (B := B) d Z c σ) ∧
  ∀ (σ τ : Sheet p) (x : B.carrier × Z.carrier),
    x.1 ∈ σ.domain → x.1 ∈ τ.domain →
    (frame d τ).symm (frame d σ x) = (x.1,shift d σ τ x.1 • x.2) ∧
    ContMDiffAt (pm B Z) (pm B Z) ⊤
      ((frame (Z := Z.carrier) d τ).symm ∘ frame d σ) x

variable [ContinuousConstSMul Γ E]
  (analytic : ∀ g : Γ, ContMDiff (cm Z) (cm Z) ⊤ (fun z : Z.carrier => g • z))

include analytic in
private theorem regular_rebase (σ τ : Sheet p) (x : B.carrier × Z.carrier)
    (hs : x.1 ∈ σ.domain) (ht : x.1 ∈ τ.domain) :
    ContMDiffAt (pm B Z) (pm B Z) ⊤ (rebase d σ τ) x := by
  let a := shift d σ τ x.1
  have h : ContMDiff (pm B Z) (pm B Z) ⊤
      (fun y : B.carrier × Z.carrier => (y.1,a • y.2)) :=
    contMDiff_fst.prodMk ((analytic a).comp contMDiff_snd)
  apply (h x).congr_of_eventuallyEq
  have near := (continuous_fst.tendsto x).eventually (shift_near d σ τ hs ht)
  filter_upwards [near] with y hy
  change shift d σ τ y.1 = a at hy
  dsimp only [rebase]
  rw [hy]

include analytic in
private theorem atlas_regular [TopologicalSpace Γ] [DiscreteTopology Γ]
    [ContinuousConstSMul Γ Z.carrier] [Nonempty Z.carrier]
    (A : DeckAtlas p d.preserve) (hp : Continuous p) (s : B.carrier) :
    ChartRegular (B := B) d Z
      (A.complexChartedSpace (Y := Z.carrier) p d.preserve hp)
      (atlasSheet d (U := A.domain s) (A.chart s)) := by
  letI c : ChartedSpace (B.model × Z.model) (Total Γ E Z.carrier) :=
    A.complexChartedSpace (Y := Z.carrier) p d.preserve hp
  let σ := atlasSheet d (U := A.domain s) (A.chart s)
  let F := frame (Z := Z.carrier) d σ
  let e := trivialization (Y := Z.carrier) p d.preserve (A.chart s) hp
    (A.domain s).isOpen ⟨s,A.mem s⟩
  have hinv (x : B.carrier × Z.carrier) (hx : x.1 ∈ A.domain s) :
      e.toOpenPartialHomeomorph.symm x = F x := by
    rcases x with ⟨b,z⟩
    have hb : b ∈ σ.domain := hx
    have h := trivialization_symm_product (Y := Z.carrier) (O := A.domain s)
      p d.preserve (A.chart s) hp ⟨s,A.mem s⟩ ⟨b,hb⟩ z
    exact h.trans (congrArg (fun a : E => quotientMap (Γ := Γ) (a,z))
      (anchor_on d σ hb).symm)
  have hout (q : Total Γ E Z.carrier) (hq : project p d.preserve q ∈ A.domain s) :
      e q = F.symm q := by
    have hx : (F.symm q).1 ∈ A.domain s := by
      change ((frame d σ).symm q).1 ∈ A.domain s
      rw [coord_project d σ]
      exact hq
    have he := (hinv (F.symm q) hx).trans (F.apply_symm_apply q)
    exact (congrArg (fun w => e w) he.symm).trans
      (e.toOpenPartialHomeomorph.right_inv (e.mem_target.mpr hx))
  change (∀ x : B.carrier × Z.carrier, x.1 ∈ A.domain s →
      MDifferentiableAt (pm B Z) (qm B Z) F x) ∧
    (∀ q : Total Γ E Z.carrier, project p d.preserve q ∈ A.domain s →
      MDifferentiableAt (qm B Z) (pm B Z) F.symm q)
  constructor
  · intro x hx
    have h : MDifferentiableAt (pm B Z) (qm B Z)
        e.toOpenPartialHomeomorph.symm x :=
      A.mdifferentiableAt_trivialization_symm hp analytic s x (e.mem_target.mpr hx)
    apply h.congr_of_eventuallyEq
    have hn : {y : B.carrier × Z.carrier | y.1 ∈ A.domain s} ∈ 𝓝 x :=
      ((A.domain s).isOpen.preimage continuous_fst).mem_nhds hx
    filter_upwards [hn] with y hy
    exact (hinv y hy).symm
  · intro q hq
    have h : MDifferentiableAt (qm B Z) (pm B Z) e q :=
      A.mdifferentiableAt_trivialization hp analytic s q (e.mem_source.mpr hq)
    apply h.congr_of_eventuallyEq
    have hn : {w : Total Γ E Z.carrier | project p d.preserve w ∈ A.domain s} ∈ 𝓝 q :=
      ((A.domain s).isOpen.preimage
        (continuous_project (Y := Z.carrier) p d.preserve hp)).mem_nhds hq
    filter_upwards [hn] with w hw
    exact (hout w hw).symm

include analytic in
private theorem all_regular
    (c : ChartedSpace (B.model × Z.model) (Total Γ E Z.carrier))
    (seed : ∀ s : B.carrier, ∃ τ : Sheet p,
      s ∈ τ.domain ∧ ChartRegular (B := B) d Z c τ)
    (σ : Sheet p) : ChartRegular (B := B) d Z c σ := by
  letI := c
  constructor
  · intro x hx
    obtain ⟨τ,ht,hτ⟩ := seed x.1
    have hr := (regular_rebase (B := B) d Z analytic σ τ x hx ht).mdifferentiableAt
      (by simp)
    have he : (frame (Z := Z.carrier) d σ :
        B.carrier × Z.carrier → Total Γ E Z.carrier) =
        frame d τ ∘ rebase d σ τ := by
      funext y
      change frame d σ y = frame d τ (rebase d σ τ y)
      rw [← coord_change d σ τ y, Equiv.apply_symm_apply]
    rw [he]
    exact (hτ.1 (rebase d σ τ x) ht).comp x hr
  · intro q hq
    obtain ⟨τ,ht,hτ⟩ := seed (project p d.preserve q)
    have hs' : ((frame d τ).symm q).1 ∈ σ.domain := by
      rw [coord_project d τ]
      exact hq
    have ht' : ((frame d τ).symm q).1 ∈ τ.domain := by
      rw [coord_project d τ]
      exact ht
    have hr := (regular_rebase (B := B) d Z analytic τ σ
      ((frame d τ).symm q) ht' hs').mdifferentiableAt (by simp)
    have he : ((frame (Z := Z.carrier) d σ).symm :
        Total Γ E Z.carrier → B.carrier × Z.carrier) =
        rebase d τ σ ∘ (frame d τ).symm := by
      funext y
      change (frame d σ).symm y = rebase d τ σ ((frame d τ).symm y)
      rw [← coord_change d τ σ ((frame d τ).symm y), Equiv.apply_symm_apply]
    rw [he]
    exact hr.comp q (hτ.2 q ht)

include analytic in
private theorem realize_atlas :
    ∃ c : ChartedSpace (B.model × Z.model) (Total Γ E Z.carrier),
      letI := c
      T2Space (Total Γ E Z.carrier) ∧
      SecondCountableTopology (Total Γ E Z.carrier) ∧
      IsManifold (qm B Z) ⊤ (Total Γ E Z.carrier) ∧
      ∀ σ : Sheet p, ChartRegular (B := B) d Z c σ := by
  classical
  letI : TopologicalSpace Γ := ⊥
  letI : DiscreteTopology Γ := ⟨rfl⟩
  letI : ContinuousConstSMul Γ Z.carrier := ⟨fun a => (analytic a).continuous⟩
  let A := regularAtlas d
  have hp := d.cover.continuous
  have h₂ : SecondCountableTopology (Total Γ E Z.carrier) :=
    A.secondCountable (Y := Z.carrier) p d.preserve hp
  by_cases hz : Nonempty Z.carrier
  · letI : Nonempty Z.carrier := hz
    letI c : ChartedSpace (B.model × Z.model) (Total Γ E Z.carrier) :=
      A.complexChartedSpace (Y := Z.carrier) p d.preserve hp
    have hm : IsManifold (qm B Z) ⊤ (Total Γ E Z.carrier) :=
      manifoldOf (A.complexManifold (M := B) (N := Z) p d.preserve hp analytic)
    refine ⟨c,A.t2Space (Y := Z.carrier) p d.preserve hp,h₂,hm,?_⟩
    refine all_regular (B := B) d Z analytic c ?_
    intro s
    exact ⟨atlasSheet d (U := A.domain s) (A.chart s),A.mem s,
      atlas_regular (B := B) d Z analytic A hp s⟩
  · have empty (q : Total Γ E Z.carrier) : False := by
      induction q using Quotient.inductionOn with
      | h v => exact hz ⟨v.2⟩
    letI : IsEmpty (Total Γ E Z.carrier) := ⟨empty⟩
    letI c : ChartedSpace (B.model × Z.model) (Total Γ E Z.carrier) := {
      atlas := ∅
      chartAt := fun q => (empty q).elim
      mem_chart_source := fun q => (empty q).elim
      chart_mem_atlas := fun q => (empty q).elim }
    refine ⟨c,?_,h₂,?_,?_⟩
    · apply t2Space_iff_disjoint_nhds.mpr
      intro q
      exact (empty q).elim
    · first
      | infer_instance
      | haveI hG : HasGroupoid (Total Γ E Z.carrier)
            (contDiffGroupoid ⊤ (qm B Z)) := by
          refine ⟨?_⟩
          intros
          exfalso
          assumption
        first
        | exact hG
        | exact ⟨hG⟩
        | exact ⟨hG.compatible⟩
        | constructor
    · intro σ
      exact ⟨fun x _ => (hz ⟨x.2⟩).elim, fun q _ => (empty q).elim⟩

include analytic in
theorem bundleExists :
    ∃ c : ChartedSpace (B.model × Z.model) (Total Γ E Z.carrier),
      BundleCharts (B := B) d Z c := by
  obtain ⟨c,h₁,h₂,hm,hr⟩ := realize_atlas (B := B) d Z analytic
  letI := c
  refine ⟨c,h₁,h₂,hm,?_,?_,?_⟩
  · intro q
    obtain ⟨σ,hs⟩ := hasSheet d (project p d.preserve q)
    have he : project (Y := Z.carrier) p d.preserve =
        Prod.fst ∘ (frame d σ).symm :=
      funext fun y => (coord_project d σ y).symm
    have hf : ContMDiff (pm B Z) (cm B) ⊤
        (fun y : B.carrier × Z.carrier => y.1) := contMDiff_fst
    rw [he]
    exact ((hf ((frame d σ).symm q)).mdifferentiableAt (by simp)).comp q
      ((hr σ).2 q hs)
  · intro σ
    refine ⟨?_,hr σ⟩
    exact restricted_homeomorph (Z := Z.carrier) d σ
      (fun x hx => ((hr σ).1 x hx).continuousAt)
      (fun q hq => ((hr σ).2 q hq).continuousAt)
  · intro σ τ x hs ht
    refine ⟨coord_change d σ τ x,?_⟩
    have he : (frame (Z := Z.carrier) d τ).symm ∘ frame d σ =
        rebase d σ τ := funext (coord_change d σ τ)
    rw [he]
    exact regular_rebase (B := B) d Z analytic σ τ x hs ht

end ComplexCharts

end NzLean.NonlinearHarmonicMetrics.FlatQuotientBundleCharts
end
