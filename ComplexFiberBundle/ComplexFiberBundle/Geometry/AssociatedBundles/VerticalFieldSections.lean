import ComplexFiberBundle.Geometry.AssociatedBundles.AssociatedAtiyahClass

noncomputable section

open scoped Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.FlatCharts
open NzLean.ComplexGeometry.AssociatedBundle
open NzLean.ComplexGeometry.Theorem237
open NzLean.HolomorphicConnections.AssociatedLiftChartChange (td)

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.AssociatedBundles.VerticalFields

/- Li–Sheng, proof of Corollary 3.8. The finite evaluation criterion in
   DirectImageHolomorphicity gives holomorphic dependence in both
   directions in the tangent field model of Theorem 2.37. Entries are
   retained precisely on the chart domains. -/

universe u

variable {R S G : ComplexManifold.{u}} [Group G.carrier]

abbrev Entries (P : PrincipalGeometry R S G) (U : Set S.carrier) (V : Type*) :=
  ∀ k s : S.carrier, PLift (s ∈ U) → PLift (s ∈ (baseCover P).U k) → V

def chartRows (P : PrincipalGeometry R S G) (U : Set S.carrier) {V : Type*}
    (a : S.carrier → S.carrier → V) : Entries P U V :=
  fun k s _ _ => a k s

def shrinkRows (P : PrincipalGeometry R S G) {U V : Set S.carrier}
    (i : V ⊆ U) {A : Type*} (a : Entries P U A) : Entries P V A :=
  fun k s hs hk => a k s ⟨i hs.down⟩ hk

def ScalarHol (S : ComplexManifold.{u}) (U : Set S.carrier)
    (c : S.carrier → ℂ) : Prop :=
  ∀ s ∈ U, ∀ (p : S.model → S.carrier) x, p x = s → Plot S p x →
    DifferentiableAt ℂ (fun z => c (p z)) x

section CoefficientFamilies

variable {V W : Type u} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- Holomorphic families with a specified coefficient transition law. -/
def CoefficientFamilyHol (P : PrincipalGeometry R S G) (A : Coefficients G V)
    (U : Set S.carrier) (f : S.carrier → S.carrier → V) : Prop :=
  (∀ k s, s ∈ U → s ∈ (baseCover P).U k →
    ∀ (p : S.model → S.carrier) x, p x = s → Plot S p x →
      ∀ L : V →ₗ[ℂ] ℂ, DifferentiableAt ℂ (fun z => L (f k (p z))) x) ∧
  ∀ k l s, s ∈ U → s ∈ (baseCover P).U k → s ∈ (baseCover P).U l →
    f l s = A.move (transG P k l s) (f k s)

theorem mapCoefficientFamily (P : PrincipalGeometry R S G)
    {A : Coefficients G V} {B : Coefficients G W}
    (L : V →ₗ[ℂ] W) (hL : Intertwines A B L)
    {U : Set S.carrier} {f : S.carrier → S.carrier → V}
    (hf : CoefficientFamilyHol P A U f) :
    CoefficientFamilyHol P B U (fun k s => L (f k s)) := by
  constructor
  · intro k s hs hk p x ex hp M
    exact hf.1 k s hs hk p x ex hp (M.comp L)
  · intro k l s hs hk hl
    change L (f l s) = B.move (transG P k l s) (L (f k s))
    rw [hf.2 k l s hs hk hl, hL (transG P k l s) (f k s)]

end CoefficientFamilies

section ChartSpaces

variable (P : PrincipalGeometry R S G) (Y : ComplexManifold.{u})
  [MulAction G.carrier Y.carrier]

def verticalSet (U : Set S.carrier) :
    Set (Entries P U (Y.carrier → Y.model)) :=
  {b | ∃ w, DirectImageHol P Y U w ∧ chartRows P U w = b}

def evaluateRows (U : Set S.carrier) :
    Entries P U (HField Y) →ₗ[ℂ] Entries P U (Y.carrier → Y.model) where
  toFun a := fun k s hs hk => (a k s hs hk).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end ChartSpaces

variable {Y : ComplexManifold.{u}} [MulAction G.carrier Y.carrier]

private theorem field_zero (P : PrincipalGeometry R S G)
    (h : HolomorphicAction G Y) (U : Set S.carrier) :
    FieldSectionHol P h U (fun _ _ => 0) := by
  constructor
  · intro k s hs hk p x ex hp L
    apply differentiableAt_const
  · intro k l s hs hk hl
    exact (map_zero ((fieldCoeff h).move (transG P k l s))).symm

private theorem field_add (P : PrincipalGeometry R S G)
    (h : HolomorphicAction G Y) (U : Set S.carrier)
    {a b : S.carrier → S.carrier → HField Y}
    (ha : FieldSectionHol P h U a) (hb : FieldSectionHol P h U b) :
    FieldSectionHol P h U (fun k s => a k s + b k s) := by
  constructor
  · intro k s hs hk p x ex hp L
    change DifferentiableAt ℂ (fun z => L (a k (p z) + b k (p z))) x
    simp only [map_add]
    exact (ha.1 k s hs hk p x ex hp L).add (hb.1 k s hs hk p x ex hp L)
  · intro k l s hs hk hl
    change a l s + b l s =
      (fieldCoeff h).move (transG P k l s) (a k s + b k s)
    rw [ha.2 k l s hs hk hl, hb.2 k l s hs hk hl, map_add]

private theorem field_mul (P : PrincipalGeometry R S G)
    (h : HolomorphicAction G Y) (U : Set S.carrier)
    {a : S.carrier → S.carrier → HField Y} (ha : FieldSectionHol P h U a)
    (c : S.carrier → ℂ) (hc : ScalarHol S U c) :
    FieldSectionHol P h U (fun k s => c s • a k s) := by
  constructor
  · intro k s hs hk p x ex hp L
    change DifferentiableAt ℂ (fun z => L (c (p z) • a k (p z))) x
    simp only [map_smul, smul_eq_mul]
    exact (hc s hs p x ex hp).mul (ha.1 k s hs hk p x ex hp L)
  · intro k l s hs hk hl
    change c s • a l s = (fieldCoeff h).move (transG P k l s) (c s • a k s)
    rw [ha.2 k l s hs hk hl, map_smul]

/-- The coefficient sheaf with extension values outside a chart discarded. -/
def holomorphicSections (P : PrincipalGeometry R S G)
    (h : HolomorphicAction G Y) (U : Set S.carrier) :
    Submodule ℂ (Entries P U (HField Y)) where
  carrier := {a | ∃ f, FieldSectionHol P h U f ∧ chartRows P U f = a}
  zero_mem' := ⟨fun _ _ => 0, field_zero P h U, rfl⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨fun k s => a k s + b k s, field_add P h U ha hb, rfl⟩
  smul_mem' := by
    rintro c _ ⟨a, ha, rfl⟩
    have hc : ScalarHol S U (fun _ => c) := by
      intro s hs p x ex hp
      apply differentiableAt_const
    exact ⟨fun k s => c • a k s, field_mul P h U ha (fun _ => c) hc, rfl⟩

/-- The two implications use the finite-dimensional evaluation theorem
    for joint holomorphicity and the vertical overlap equation. -/
theorem verticalSet_eq (P : PrincipalGeometry R S G) (h : HolomorphicAction G Y)
    (d : FiniteDimensional ℂ (HField Y)) (U : Set S.carrier) (hU : IsOpen U) :
    verticalSet P Y U =
      ((holomorphicSections P h U).map (evaluateRows P Y U) :
        Set (Entries P U (Y.carrier → Y.model))) := by
  apply Set.ext
  intro b
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, ha, ea⟩ := (directImage_iff P h d U hU w).mp hw
    refine ⟨chartRows P U a, ⟨a, ha, rfl⟩, ?_⟩
    funext k s hs hk
    exact ea k s hs.down hk.down
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨f, hf, rfl⟩ := ha
    refine ⟨fun k s => (f k s).val, ?_, rfl⟩
    exact (directImage_iff P h d U hU _).mpr ⟨f, hf, fun _ _ _ _ => rfl⟩

/-- Sections of the holomorphic vertical direct image over U. -/
def verticalSections (P : PrincipalGeometry R S G) (h : HolomorphicAction G Y)
    (d : FiniteDimensional ℂ (HField Y)) (U : Set S.carrier) (hU : IsOpen U) :
    Submodule ℂ (Entries P U (Y.carrier → Y.model)) where
  carrier := verticalSet P Y U
  zero_mem' := by
    rw [verticalSet_eq P h d U hU]
    exact ((holomorphicSections P h U).map (evaluateRows P Y U)).zero_mem
  add_mem' := by
    intro a b ha hb
    rw [verticalSet_eq P h d U hU] at ha hb ⊢
    exact ((holomorphicSections P h U).map (evaluateRows P Y U)).add_mem ha hb
  smul_mem' := by
    intro c a ha
    rw [verticalSet_eq P h d U hU] at ha ⊢
    exact ((holomorphicSections P h U).map (evaluateRows P Y U)).smul_mem c ha

def evaluateSections (P : PrincipalGeometry R S G) (h : HolomorphicAction G Y)
    (d : FiniteDimensional ℂ (HField Y)) (U : Set S.carrier) (hU : IsOpen U) :
    holomorphicSections P h U →ₗ[ℂ] verticalSections P h d U hU where
  toFun a := ⟨evaluateRows P Y U a.val, by
    change evaluateRows P Y U a.val ∈ verticalSet P Y U
    rw [verticalSet_eq P h d U hU]
    exact ⟨a.val, a.property, rfl⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Fiberwise evaluation and restriction to fibers are mutually inverse. -/
def sectionEvaluation (P : PrincipalGeometry R S G) (h : HolomorphicAction G Y)
    (d : FiniteDimensional ℂ (HField Y)) (U : Set S.carrier) (hU : IsOpen U) :
    holomorphicSections P h U ≃ₗ[ℂ] verticalSections P h d U hU :=
  LinearEquiv.ofBijective (evaluateSections P h d U hU) (by
    constructor
    · intro a b e
      apply Subtype.ext
      funext k s hs hk
      apply Subtype.ext
      exact congrArg (fun w : verticalSections P h d U hU => w.val k s hs hk) e
    · intro w
      have hw : w.val ∈ verticalSet P Y U := w.property
      rw [verticalSet_eq P h d U hU] at hw
      obtain ⟨a, ha, ea⟩ := hw
      exact ⟨⟨a, ha⟩, Subtype.ext ea⟩)

def restrictCoefficients (P : PrincipalGeometry R S G)
    (h : HolomorphicAction G Y) {U V : Set S.carrier} (i : V ⊆ U)
    (a : holomorphicSections P h U) : holomorphicSections P h V :=
  ⟨shrinkRows P i a.val, by
    obtain ⟨f, hf, ef⟩ := a.property
    refine ⟨f, ⟨?_, ?_⟩, congrArg (shrinkRows P i) ef⟩
    · intro k s hs hk
      exact hf.1 k s (i hs) hk
    · intro k l s hs hk hl
      exact hf.2 k l s (i hs) hk hl⟩

def restrictVertical (P : PrincipalGeometry R S G) (h : HolomorphicAction G Y)
    (d : FiniteDimensional ℂ (HField Y)) {U V : Set S.carrier}
    (hU : IsOpen U) (hV : IsOpen V) (i : V ⊆ U)
    (w : verticalSections P h d U hU) : verticalSections P h d V hV :=
  ⟨shrinkRows P i w.val, by
    have hw : w.val ∈ verticalSet P Y U := w.property
    obtain ⟨f, hf, ef⟩ := hw
    refine ⟨f, ⟨?_, ?_⟩, congrArg (shrinkRows P i) ef⟩
    · intro k s hs hk
      exact hf.1 k s (i hs) hk
    · intro k l s hs hk hl
      exact hf.2 k l s (i hs) hk hl⟩

def multiplySection (P : PrincipalGeometry R S G) (h : HolomorphicAction G Y)
    {U : Set S.carrier} (c : S.carrier → ℂ) (hc : ScalarHol S U c)
    (a : holomorphicSections P h U) : holomorphicSections P h U :=
  ⟨fun k s hs hk => c s • a.val k s hs hk, by
    obtain ⟨f, hf, ef⟩ := a.property
    let scale : Entries P U (HField Y) → Entries P U (HField Y) :=
      fun z k s hs hk => c s • z k s hs hk
    exact ⟨fun k s => c s • f k s, field_mul P h U hf c hc, congrArg scale ef⟩⟩

theorem sectionEvaluation_restrict (P : PrincipalGeometry R S G)
    (h : HolomorphicAction G Y) (d : FiniteDimensional ℂ (HField Y))
    (U V : Set S.carrier) (hU : IsOpen U) (hV : IsOpen V) (i : V ⊆ U)
    (a : holomorphicSections P h U) :
    restrictVertical P h d hU hV i (sectionEvaluation P h d U hU a) =
      sectionEvaluation P h d V hV (restrictCoefficients P h i a) := rfl

theorem sectionEvaluation_mul (P : PrincipalGeometry R S G)
    (h : HolomorphicAction G Y) (d : FiniteDimensional ℂ (HField Y))
    (U : Set S.carrier) (hU : IsOpen U) (c : S.carrier → ℂ) (hc : ScalarHol S U c)
    (a : holomorphicSections P h U) (k s : S.carrier) (hs : s ∈ U)
    (hk : s ∈ (baseCover P).U k) :
    (sectionEvaluation P h d U hU (multiplySection P h c hc a)).val k s ⟨hs⟩ ⟨hk⟩ =
      c s • (sectionEvaluation P h d U hU a).val k s ⟨hs⟩ ⟨hk⟩ := rfl

theorem sectionEvaluation_inverse (P : PrincipalGeometry R S G)
    (h : HolomorphicAction G Y) (d : FiniteDimensional ℂ (HField Y))
    (U : Set S.carrier) (hU : IsOpen U) (w : verticalSections P h d U hU)
    (k s : S.carrier) (hs : s ∈ U) (hk : s ∈ (baseCover P).U k) (y : Y.carrier) :
    (((sectionEvaluation P h d U hU).symm w).val k s ⟨hs⟩ ⟨hk⟩).val y =
      w.val k s ⟨hs⟩ ⟨hk⟩ y :=
  congrArg (fun b : verticalSections P h d U hU => b.val k s ⟨hs⟩ ⟨hk⟩ y)
    ((sectionEvaluation P h d U hU).apply_symm_apply w)

/-- The same open domains and the same maps on the model fiber give
    the same direct-image condition, including the tangent transitions. -/
theorem directImage_in_quotient_frames {T H : ComplexManifold.{u}}
    [Group H.carrier] [MulAction H.carrier Y.carrier]
    (P : PrincipalGeometry R S G) (Q : PrincipalGeometry T S H)
    (dom : (baseCover Q).U = (baseCover P).U)
    (act : ∀ k l s, s ∈ (baseCover P).U k → s ∈ (baseCover P).U l →
      ∀ y : Y.carrier, transG Q k l s • y = transG P k l s • y)
    (U : Set S.carrier) (w : S.carrier → S.carrier → Y.carrier → Y.model) :
    DirectImageHol Q Y U w ↔ DirectImageHol P Y U w := by
  unfold DirectImageHol
  rw [dom]
  constructor
  · rintro ⟨hf, hg⟩
    refine ⟨hf, ?_⟩
    intro k l s hs hk hl y
    have e := hg k l s hs hk hl y
    rw [act k l s hk hl y, funext (act k l s hk hl)] at e
    exact e
  · rintro ⟨hf, hg⟩
    refine ⟨hf, ?_⟩
    intro k l s hs hk hl y
    rw [act k l s hk hl y, funext (act k l s hk hl)]
    exact hg k l s hs hk hl y

end ComplexFiberBundle.Geometry.AssociatedBundles.VerticalFields

end
