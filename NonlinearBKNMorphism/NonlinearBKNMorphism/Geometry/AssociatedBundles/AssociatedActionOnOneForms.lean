import NonlinearBKNMorphism.Geometry.AssociatedBundles.AdjointSheafAction

/- Li–Sheng, arXiv:2602.13838v3, Associated bundles, proof of
Lemma 2.31, source line 1009. This module proves the assertion about
the linear maps on the modeling spaces. The principal bundle and all
three coefficient morphisms are those of Lemma 2.28. -/

namespace NzLean.DifferentialGeometry.AssociatedActionOnOneForms

open TopologicalSpace (Opens)
open NonlinearHodge.PaperGeometry
open NzLean.Arithmetic.AssociatedTau
open scoped Manifold ContDiff BigOperators

universe u

theorem finiteHolomorphicModel (M : ComplexManifold.{u}) :
    FiniteDimensional ℂ M.model ∧ IsManifold 𝓘(ℂ, M.model) ⊤ M.carrier :=
  ⟨M.finiteModel, M.smoothAtlas⟩

noncomputable def coordinateOpen (S : ComplexManifold.{u}) (i : S.carrier) :
    Opens S.carrier :=
  ⟨(chartAt S.model i).source, (chartAt S.model i).open_source⟩

/-- The differential of a holomorphic chart transition, acting on the
underlying real tangent vector. -/
noncomputable def changeVector (S : ComplexManifold.{u}) (i j s : S.carrier)
    (v : S.model) : S.model :=
  fderiv ℂ (fun z : S.model => chartAt S.model j ((chartAt S.model i).symm z))
    (chartAt S.model i s) v

/-- A tangent vector stored in the chart centered at its own base point
is transported to the chart centered at c by the transition differential. -/
noncomputable def vectorInChart (Y : ComplexManifold.{u}) (c : Y.carrier)
    (w : Y.carrier → Y.model) (z : Y.model) : Y.model :=
  let y := (chartAt Y.model c).symm z
  changeVector Y y c y (w y)

/-- Unfolding H0 and its component map gives precisely the holomorphic
coordinate criterion for a global tangent field. -/
theorem holomorphicFieldIff (Y : ComplexManifold.{u}) (w : Y.carrier → Y.model) :
    w ∈ H0 Y ↔ ∀ c : Y.carrier,
      ContDiffAt ℂ ∞ (vectorInChart Y c w) (chartAt Y.model c c) :=
  Iff.rfl

section Coefficients

variable {G Y : ComplexManifold.{u}} [Group G.carrier]
  [MulAction G.carrier Y.carrier]

/-- The two-variable holomorphy test in the imported action hypothesis
is applied to the given left action. -/
theorem holomorphicActionIff :
    HolAction G Y ↔ HolTwo G Y Y (fun g y => g • y) :=
  Iff.rfl

/-- Holomorphic multiplication and inversion supply the imported
complex Lie group hypothesis. Here Regular is the one-variable chart
test of Lemma 2.28, with the indicated source and target charts. -/
theorem complexGroupOfOperations
    (hm : HolTwo G G G (fun g k => g * k))
    (hi : ∀ g c : G.carrier, g⁻¹ ∈ (chartAt G.model c).source →
      Regular G G g c (fun x => x⁻¹)) : ComplexGroup G := by
  refine ⟨hm, ?_⟩
  first
  | exact hi
  | exact fun g => hi g (g⁻¹) (mem_chart_source _ _)
  | exact fun g c hc => (hi g c hc).2
  | exact fun g => (hi g (g⁻¹) (mem_chart_source _ _)).2

/-- The coordinate smoothness assertions for multiplication, inversion
and the action use complex derivatives, jointly in both variables for
the two binary operations. -/
theorem holomorphicOperationCharts (hg : ComplexGroup G) (h : HolAction G Y) :
    (∀ g k c : G.carrier, g * k ∈ (chartAt G.model c).source →
      ContDiffAt ℂ ∞ (fun z : G.model × G.model =>
        chartAt G.model c ((chartAt G.model g).symm z.1 *
          (chartAt G.model k).symm z.2))
        (chartAt G.model g g, chartAt G.model k k)) ∧
    (∀ g : G.carrier, ContDiffAt ℂ ∞ (fun z : G.model =>
        chartAt G.model (g⁻¹) (((chartAt G.model g).symm z)⁻¹))
        (chartAt G.model g g)) ∧
    ∀ (g : G.carrier) (y c : Y.carrier), g • y ∈ (chartAt Y.model c).source →
      ContDiffAt ℂ ∞ (fun z : G.model × Y.model =>
        chartAt Y.model c ((chartAt G.model g).symm z.1 •
          (chartAt Y.model y).symm z.2))
        (chartAt G.model g g, chartAt Y.model y y) := by
  refine ⟨fun g k c hc => (hg.1 g k c hc).2, ?_,
    fun g y c hc => (h g y c hc).2⟩
  intro g
  have hc : g⁻¹ ∈ (chartAt G.model (g⁻¹)).source := mem_chart_source _ _
  first
  | exact (hg.2 g (g⁻¹) hc).2
  | exact (hg.2 g).2
  | exact hg.2 g (g⁻¹) hc
  | exact hg.2 g

/-- The adjoint representation is the derivative at the identity of
conjugation by g. -/
theorem adjointDifferential (g : G.carrier) (ξ : G.model) :
    adjoint G g ξ =
      fderiv ℂ (fun z : G.model => chartAt G.model (1 : G.carrier)
        (g * (chartAt G.model (1 : G.carrier)).symm z * g⁻¹))
        (chartAt G.model (1 : G.carrier) 1) ξ :=
  rfl

/-- The action on tangent fields uses the differential of left translation
from the chart at y to the chart at g • y. -/
theorem leftActionDifferential (g : G.carrier) (y : Y.carrier) (v : Y.model) :
    leftDerivative G Y g y v =
      fderiv ℂ (fun z : Y.model => chartAt Y.model (g • y)
        (g • (chartAt Y.model y).symm z)) (chartAt Y.model y y) v :=
  rfl

/-- The sign is fixed before passing to the quotient. This is the
negative orbit differential, corresponding to exp(-tξ) acting on y. -/
theorem infinitesimalOrbitDifferential (h : HolAction G Y) (ξ : G.model)
    (y : Y.carrier) :
    (tau0 h ξ).val y =
      -(fderiv ℂ (fun z : G.model => chartAt Y.model y
        ((chartAt G.model (1 : G.carrier)).symm z • y))
        (chartAt G.model (1 : G.carrier) 1) ξ) :=
  rfl

/-- The effective coefficient space is the actual linear quotient of
the Lie algebra by the kernel of its infinitesimal action. Its projection
is the canonical quotient linear map. -/
theorem effectiveCoefficientQuotient (h : HolAction G Y) :
    Effective h = (G.model ⧸ ineffective h) ∧
    quotientMap h = (ineffective h).mkQ ∧
    ineffective h = LinearMap.ker (tau0 h) := by
  refine ⟨rfl, rfl, ?_⟩
  apply Submodule.ext
  intro ξ
  refine (quotient_zero_iff h ξ).symm.trans ?_
  rw [LinearMap.mem_ker, ← tauHat0_quotient]
  constructor
  · intro e
    exact (congrArg (tauHat0 h) e).trans (map_zero (tauHat0 h))
  · intro e
    exact tauHat0_injective h (e.trans (map_zero (tauHat0 h)).symm)

/-- The coefficient action intertwines the inverse adjoint transition
of a principal right frame with pushforward by the inverse left action. -/
theorem inverseFrameEquivariance (hg : ComplexGroup G) (h : HolAction G Y)
    (g : G.carrier) (ξ : G.model) :
    ∀ y : Y.carrier, (tau0 h (adjoint G (g⁻¹) ξ)).val (g⁻¹ • y) =
      leftDerivative G Y (g⁻¹) y ((tau0 h ξ).val y) := by
  have e := (effective_transition_iff hg h (g⁻¹) (quotientMap h ξ)
    (quotientMap h (adjoint G (g⁻¹) ξ))).mp
      ((graphImage_iff (quotientMap h) (adjoint G (g⁻¹)) _ _).mpr ⟨ξ, rfl, rfl⟩)
  rw [tauHat0_quotient, tauHat0_quotient] at e
  exact e

end Coefficients

variable {S G : ComplexManifold.{u}} [Group G.carrier]
  {E P : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace P] [ChartedSpace E P]
  (B : SmoothPrincipal S G E P)
  {V W : Type u} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/- SmoothPrincipal in Lemma 2.28 supplies a smooth projection and a
smooth principal right action, together with covering trivializations
whose forward and inverse maps are smooth and whose group labels
transform by right multiplication. The same B is used throughout. -/

/-- The imported section space uses zero extension off the inverse
image of U, inverse transitions along the principal right action, and
regularity in the charts of P at every point over U. -/
theorem sectionIff (A : SectionRule G E V) (U : Opens S.carrier) (a : P → V) :
    a ∈ Sec B A U ↔
      (∀ p : P, B.projection p ∉ U → a p = 0) ∧
      (∀ (p : P) (g : G.carrier), (a p, a (B.right p g)) ∈ A.relation g⁻¹) ∧
      ∀ p : P, B.projection p ∈ U →
        (fun z => a ((chartAt E p).symm z)) ∈ A.regular (chartAt E p p) :=
  Iff.rfl

/-- Smoothness of finite-dimensional coefficients is tested against
all complex linear coordinate functionals in real principal charts. -/
def coordinateSmoothOver (U : Opens S.carrier) (a : P → V) : Prop :=
  ∀ p : P, B.projection p ∈ U → ∀ l : Module.Dual ℂ V,
    ContDiffAt ℝ ∞ (fun z : E => l (a ((chartAt E p).symm z))) (chartAt E p p)

/-- In an adjoint section the representative at pg is Ad(g⁻¹) applied
to the representative at p. Both directions of this description follow
from the actual graph relation. -/
theorem adjointSectionIff (U : Opens S.carrier) (a : P → G.model) :
    a ∈ Sec B (adjointRule E G) U ↔
      (∀ p : P, B.projection p ∉ U → a p = 0) ∧
      (∀ (p : P) (g : G.carrier),
        a (B.right p g) = adjoint G (g⁻¹) (a p)) ∧
      coordinateSmoothOver B U a := by
  rw [sectionIff]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  apply forall_congr'
  intro p
  apply forall_congr'
  intro g
  change (a p, a (B.right p g)) ∈ graphImage
    (LinearMap.id : G.model →ₗ[ℂ] G.model) (adjoint G (g⁻¹)) ↔ _
  rw [graphImage_iff]
  constructor
  · rintro ⟨ξ, hξ, he⟩
    change ξ = a p at hξ
    change adjoint G (g⁻¹) ξ = a (B.right p g) at he
    exact he.symm.trans (congrArg (adjoint G (g⁻¹)) hξ)
  · intro e
    exact ⟨a p, rfl, e.symm⟩

variable {Y : ComplexManifold.{u}} [MulAction G.carrier Y.carrier]

/-- The effective transition is induced from Ad(g⁻¹) on representatives
of the Lie algebra quotient. The existential quantifier is precisely
membership in the image of the graph under the two quotient maps. -/
theorem effectiveSectionIff (h : HolAction G Y) (U : Opens S.carrier)
    (a : P → Effective h) :
    a ∈ Sec B (effectiveRule E h) U ↔
      (∀ p : P, B.projection p ∉ U → a p = 0) ∧
      (∀ (p : P) (g : G.carrier), ∃ ξ : G.model,
        quotientMap h ξ = a p ∧
        quotientMap h (adjoint G (g⁻¹) ξ) = a (B.right p g)) ∧
      coordinateSmoothOver B U a := by
  rw [sectionIff]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  apply forall_congr'
  intro p
  apply forall_congr'
  intro g
  exact graphImage_iff (quotientMap h) (adjoint G (g⁻¹)) (a p) (a (B.right p g))

/-- For a family of holomorphic tangent fields, smoothness is joint real
smoothness in the principal and fiber coordinates. This criterion does
not require finite dimensionality of the space of global fields. -/
def smoothFieldFamily (U : Opens S.carrier) (a : P → H0 Y) : Prop :=
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  ∀ p : P, B.projection p ∈ U → ∀ c : Y.carrier,
    ContDiffAt ℝ ∞ (fun z : E × Y.model =>
      vectorInChart Y c (a ((chartAt E p).symm z.1)).val z.2)
      (chartAt E p p, chartAt Y.model c c)

/-- The field-valued sections are exactly the smooth families with the
pushforward transition. Together with holomorphicFieldIff this gives
the coefficient presentation of the fiberwise holomorphic vertical fields. -/
theorem fieldSectionIff (U : Opens S.carrier) (a : P → H0 Y) :
    a ∈ Sec B (fieldRule E G Y) U ↔
      (∀ p : P, B.projection p ∉ U → a p = 0) ∧
      (∀ (p : P) (g : G.carrier) (y : Y.carrier),
        (a (B.right p g)).val (g⁻¹ • y) =
          leftDerivative G Y (g⁻¹) y ((a p).val y)) ∧
      smoothFieldFamily B U a :=
  Iff.rfl

/-- Smooth real one-forms with associated coefficients. For each
coordinate chart and constant real tangent vector the contraction is a
smooth section. The first two conditions impose real linearity. The last
condition is the covector transformation law at the same principal frame
on an overlap. Changes of principal frame are already imposed by Sec. -/
noncomputable def oneForms (A : SectionRule G E V) :
    Submodule ℂ (∀ i : S.carrier, S.model → Sec B A (coordinateOpen S i)) where
  carrier := {a |
    (∀ (i : S.carrier) (v w : S.model), a i (v + w) = a i v + a i w) ∧
    (∀ (i : S.carrier) (r : ℝ) (v : S.model),
      a i ((r : ℂ) • v) = (r : ℂ) • a i v) ∧
    ∀ (i j : S.carrier) (p : P), B.projection p ∈ coordinateOpen S i →
      B.projection p ∈ coordinateOpen S j → ∀ v : S.model,
      (a i v).val p = (a j (changeVector S i j (B.projection p) v)).val p}
  zero_mem' := by
    refine ⟨?_, ?_, ?_⟩
    · intro i v w
      exact (add_zero (0 : Sec B A (coordinateOpen S i))).symm
    · intro i r v
      change (0 : Sec B A (coordinateOpen S i)) =
        (r : ℂ) • (0 : Sec B A (coordinateOpen S i))
      rw [smul_zero]
    · intro i j p hi hj v
      rfl
  add_mem' := by
    intro a b ha hb
    refine ⟨?_, ?_, ?_⟩
    · intro i v w
      change a i (v + w) + b i (v + w) =
        (a i v + b i v) + (a i w + b i w)
      rw [ha.1 i v w, hb.1 i v w]
      exact add_add_add_comm _ _ _ _
    · intro i r v
      change a i ((r : ℂ) • v) + b i ((r : ℂ) • v) =
        (r : ℂ) • (a i v + b i v)
      rw [ha.2.1 i r v, hb.2.1 i r v, smul_add]
    · intro i j p hi hj v
      change (a i v).val p + (b i v).val p =
        (a j (changeVector S i j (B.projection p) v)).val p +
        (b j (changeVector S i j (B.projection p) v)).val p
      rw [ha.2.2 i j p hi hj v, hb.2.2 i j p hi hj v]
  smul_mem' := by
    intro c a ha
    refine ⟨?_, ?_, ?_⟩
    · intro i v w
      change c • a i (v + w) = c • a i v + c • a i w
      rw [ha.1 i v w, smul_add]
    · intro i r v
      change c • a i ((r : ℂ) • v) = (r : ℂ) • (c • a i v)
      rw [ha.2.1 i r v, smul_smul, smul_smul, mul_comm c (r : ℂ)]
    · intro i j p hi hj v
      change c • (a i v).val p =
        c • (a j (changeVector S i j (B.projection p) v)).val p
      rw [ha.2.2 i j p hi hj v]

variable {A : SectionRule G E V} {C : SectionRule G E W}

/-- A finite complex coordinate basis b gives the real frame consisting
of b k and I • b k. The following finite sum reconstructs a contraction
from its smooth real coordinate coefficients. -/
theorem contractionExpansion (a : oneForms B A) (i : S.carrier) (v : S.model) :
    let b := Module.finBasis ℂ S.model
    a.val i v = ∑ k, (((b.repr v k).re : ℂ) • a.val i (b k) +
      ((b.repr v k).im : ℂ) • a.val i (Complex.I • b k)) := by
  let b := Module.finBasis ℂ S.model
  let F : S.model →+ Sec B A (coordinateOpen S i) :=
    { toFun := a.val i
      map_zero' := by
        simpa using a.property.2.1 i (0 : ℝ) (0 : S.model)
      map_add' := a.property.1 i }
  have splitCoeff (z : ℂ) (w : S.model) :
      a.val i (z • w) = (z.re : ℂ) • a.val i w +
        (z.im : ℂ) • a.val i (Complex.I • w) := by
    have hz : z • w = (z.re : ℂ) • w + (z.im : ℂ) • (Complex.I • w) := by
      rw [smul_smul, ← add_smul, Complex.re_add_im]
    rw [hz, a.property.1 i, a.property.2.1 i z.re w,
      a.property.2.1 i z.im (Complex.I • w)]
  calc
    a.val i v = F (∑ k, b.repr v k • b k) :=
      congrArg F (b.sum_repr v).symm
    _ = ∑ k, F (b.repr v k • b k) := by rw [map_sum]
    _ = ∑ k, (((b.repr v k).re : ℂ) • a.val i (b k) +
        ((b.repr v k).im : ℂ) • a.val i (Complex.I • b k)) := by
      apply Finset.sum_congr rfl
      intro k _
      exact splitCoeff (b.repr v k) (b k)

/-- Equality on the finite real coordinate frame determines a one-form. -/
theorem extOnRealFrame {a b : oneForms B A}
    (e : ∀ (i : S.carrier) (k : Fin (Module.finrank ℂ S.model)),
      a.val i (Module.finBasis ℂ S.model k) =
        b.val i (Module.finBasis ℂ S.model k) ∧
      a.val i (Complex.I • Module.finBasis ℂ S.model k) =
        b.val i (Complex.I • Module.finBasis ℂ S.model k)) : a = b := by
  apply Subtype.ext
  funext i v
  rw [contractionExpansion B a i v, contractionExpansion B b i v]
  apply Finset.sum_congr rfl
  intro k _
  rw [(e i k).1, (e i k).2]

/-- Agreement at a principal frame must be preserved even when the
two sections are presented on different open sets. -/
def PreservesValues
    (T : ∀ U : Opens S.carrier, Sec B A U →ₗ[ℂ] Sec B C U) : Prop :=
  ∀ (U U' : Opens S.carrier) (a : Sec B A U) (b : Sec B A U') (p : P),
    a.val p = b.val p → (T U a).val p = (T U' b).val p

/-- Postcomposition on the coordinate contractions. Preservation of
values gives the overlap law for the image form. -/
noncomputable def post
    (T : ∀ U : Opens S.carrier, Sec B A U →ₗ[ℂ] Sec B C U)
    (hT : PreservesValues B T) : oneForms B A →ₗ[ℂ] oneForms B C where
  toFun a := ⟨fun i v => T (coordinateOpen S i) (a.val i v), by
    refine ⟨?_, ?_, ?_⟩
    · intro i v w
      change T (coordinateOpen S i) (a.val i (v + w)) =
        T (coordinateOpen S i) (a.val i v) + T (coordinateOpen S i) (a.val i w)
      rw [a.property.1 i v w, map_add]
    · intro i r v
      change T (coordinateOpen S i) (a.val i ((r : ℂ) • v)) =
        (r : ℂ) • T (coordinateOpen S i) (a.val i v)
      rw [a.property.2.1 i r v, map_smul]
    · intro i j p hi hj v
      exact hT (coordinateOpen S i) (coordinateOpen S j) (a.val i v)
        (a.val j (changeVector S i j (B.projection p) v)) p
        (a.property.2.2 i j p hi hj v)⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    funext i v
    exact map_add (T (coordinateOpen S i)) (a.val i v) (b.val i v)
  map_smul' := by
    intro c a
    apply Subtype.ext
    funext i v
    exact map_smul (T (coordinateOpen S i)) c (a.val i v)

private theorem tauValues (hg : ComplexGroup G) (h : HolAction G Y) :
    PreservesValues B (tau B hg h) := by
  intro U U' a b p e
  exact congrArg (fun x => tau0 h x) e

private theorem quotientValues (h : HolAction G Y) :
    PreservesValues B (toEffective B h) := by
  intro U U' a b p e
  simp [toEffective, induced, e]

private theorem tauHatValues (hg : ComplexGroup G) (h : HolAction G Y) :
    PreservesValues B (tauHat B hg h) := by
  intro U U' a b p e
  exact congrArg (fun x => tauHat0 h x) e

noncomputable def tauStar (hg : ComplexGroup G) (h : HolAction G Y) :
    oneForms B (adjointRule E G) →ₗ[ℂ] oneForms B (fieldRule E G Y) :=
  post B (tau B hg h) (tauValues B hg h)

noncomputable def qStar (h : HolAction G Y) :
    oneForms B (adjointRule E G) →ₗ[ℂ] oneForms B (effectiveRule E h) :=
  post B (toEffective B h) (quotientValues B h)

noncomputable def tauHatStar (hg : ComplexGroup G) (h : HolAction G Y) :
    oneForms B (effectiveRule E h) →ₗ[ℂ] oneForms B (fieldRule E G Y) :=
  post B (tauHat B hg h) (tauHatValues B hg h)

/-- Evaluation verifies that these are the indicated coefficient maps
on each tangent vector at each principal frame. -/
theorem tauStar_apply (hg : ComplexGroup G) (h : HolAction G Y)
    (a : oneForms B (adjointRule E G)) (i : S.carrier) (v : S.model) (p : P) :
    ((tauStar B hg h a).val i v).val p = tau0 h ((a.val i v).val p) := by
  rfl

theorem qStar_apply (h : HolAction G Y)
    (a : oneForms B (adjointRule E G)) (i : S.carrier) (v : S.model) (p : P) :
    ((qStar B h a).val i v).val p = (ineffective h).mkQ ((a.val i v).val p) := by
  rfl

theorem tauHatStar_apply (hg : ComplexGroup G) (h : HolAction G Y)
    (a : oneForms B (effectiveRule E h)) (i : S.carrier) (v : S.model) (p : P) :
    ((tauHatStar B hg h a).val i v).val p = tauHat0 h ((a.val i v).val p) := by
  rfl

/-- The ineffective sections are precisely those whose values lie in
the ineffective Lie algebra, equivalently those whose infinitesimal
fields vanish at every fiber point. The quantifier over P includes
the zero extensions outside the domain of a section. -/
theorem ineffectiveSectionTests (hg : ComplexGroup G) (h : HolAction G Y)
    (U : Opens S.carrier) (a : Sec B (adjointRule E G) U) :
    (a ∈ nSections B h U ↔ ∀ p : P, a.val p ∈ ineffective h) ∧
    (a ∈ nSections B h U ↔
      ∀ (p : P) (y : Y.carrier), (tau0 h (a.val p)).val y = 0) := by
  obtain ⟨_, kt, _, kq, _⟩ := lemma228 B hg h
  constructor
  · rw [← kq U, LinearMap.mem_ker]
    constructor
    · intro e p
      apply (quotient_zero_iff h (a.val p)).mp
      exact congrArg (fun z : Sec B (effectiveRule E h) U => z.val p) e
    · intro hp
      apply Subtype.ext
      funext p
      exact (quotient_zero_iff h (a.val p)).mpr (hp p)
  · rw [← kt U, LinearMap.mem_ker]
    constructor
    · intro e p y
      exact congrArg (fun z : Sec B (fieldRule E G Y) U => (z.val p).val y) e
    · intro hp
      apply Subtype.ext
      funext p
      apply Subtype.ext
      funext y
      exact hp p y

/-- The embedded space A¹(S, 𝔫_P), described by membership of every
coordinate contraction in the corresponding ineffective section space. -/
noncomputable def nForms (h : HolAction G Y) :
    Submodule ℂ (oneForms B (adjointRule E G)) where
  carrier := {a | ∀ (i : S.carrier) (v : S.model),
    a.val i v ∈ nSections B h (coordinateOpen S i)}
  zero_mem' := fun i _ => (nSections B h (coordinateOpen S i)).zero_mem
  add_mem' := by
    intro a b ha hb i v
    exact (nSections B h (coordinateOpen S i)).add_mem (ha i v) (hb i v)
  smul_mem' := by
    intro c a ha i v
    exact (nSections B h (coordinateOpen S i)).smul_mem c (ha i v)

/-- Both pointwise geometric descriptions of the ineffective-valued
one-forms follow by evaluating the smooth coordinate contractions. -/
theorem ineffectiveFormTests (hg : ComplexGroup G) (h : HolAction G Y)
    (a : oneForms B (adjointRule E G)) :
    (a ∈ nForms B h ↔ ∀ (i : S.carrier) (v : S.model) (p : P),
      (a.val i v).val p ∈ ineffective h) ∧
    (a ∈ nForms B h ↔ ∀ (i : S.carrier) (v : S.model) (p : P) (y : Y.carrier),
      (tau0 h ((a.val i v).val p)).val y = 0) := by
  have tests (i : S.carrier) (v : S.model) :=
    ineffectiveSectionTests B hg h (coordinateOpen S i) (a.val i v)
  constructor
  · constructor
    · intro ha i v
      exact (tests i v).1.mp (ha i v)
    · intro hp i v
      exact (tests i v).1.mpr (hp i v)
  · constructor
    · intro ha i v
      exact (tests i v).2.mp (ha i v)
    · intro hp i v
      exact (tests i v).2.mpr (hp i v)

private theorem postKernel (h : HolAction G Y)
    (T : ∀ U : Opens S.carrier,
      Sec B (adjointRule E G) U →ₗ[ℂ] Sec B C U)
    (hT : PreservesValues B T)
    (hk : ∀ U, LinearMap.ker (T U) = nSections B h U) :
    LinearMap.ker (post B T hT) = nForms B h := by
  apply Submodule.ext
  intro a
  rw [LinearMap.mem_ker]
  constructor
  · intro e i v
    rw [← hk (coordinateOpen S i), LinearMap.mem_ker]
    exact congrArg (fun z : oneForms B C => z.val i v) e
  · intro ha
    apply Subtype.ext
    funext i v
    have hv : a.val i v ∈ nSections B h (coordinateOpen S i) := ha i v
    rw [← hk (coordinateOpen S i), LinearMap.mem_ker] at hv
    exact hv

/-- Li–Sheng, proof of Lemma 2.31. On smooth one-forms the infinitesimal
action factors through the effective quotient, with the asserted common
kernel. The effective map is injective. When the coefficient map is an
isomorphism the final formula identifies the inverse on forms with
postcomposition by the inverse at every frame and tangent vector. -/
theorem kernelAndEffectiveFactorization (hg : ComplexGroup G)
    (h : HolAction G Y) :
    tauStar B hg h = (tauHatStar B hg h).comp (qStar B h) ∧
    LinearMap.ker (tauStar B hg h) = LinearMap.ker (qStar B h) ∧
    LinearMap.ker (qStar B h) = nForms B h ∧
    Function.Injective (tauHatStar B hg h) ∧
    (∀ h0 : Function.Bijective (tauHat0 h),
      Function.Bijective (tauHatStar B hg h) ∧
      ∃ back : oneForms B (fieldRule E G Y) →ₗ[ℂ] oneForms B (effectiveRule E h),
        Function.LeftInverse back (tauHatStar B hg h) ∧
        Function.RightInverse back (tauHatStar B hg h) ∧
        ∀ (a : oneForms B (fieldRule E G Y)) (i : S.carrier) (v : S.model) (p : P),
          ((back a).val i v).val p =
            (LinearEquiv.ofBijective (tauHat0 h) h0).symm ((a.val i v).val p)) := by
  obtain ⟨_, kt, _, kq, _, _, compSec, injSec, isoSec⟩ := lemma228 B hg h
  have kt' : LinearMap.ker (tauStar B hg h) = nForms B h :=
    postKernel B h (tau B hg h) (tauValues B hg h) kt
  have kq' : LinearMap.ker (qStar B h) = nForms B h :=
    postKernel B h (toEffective B h) (quotientValues B h) kq
  have hinj : Function.Injective (tauHatStar B hg h) := by
    intro a b e
    apply extOnRealFrame B
    intro i k
    have coeff (v : S.model) : a.val i v = b.val i v := by
      apply injSec (coordinateOpen S i)
      exact congrArg (fun z : oneForms B (fieldRule E G Y) => z.val i v) e
    exact ⟨coeff _, coeff _⟩
  refine ⟨?_, kt'.trans kq'.symm, kq', hinj, ?_⟩
  · apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext i v
    exact DFunLike.congr_fun (compSec (coordinateOpen S i)).symm (a.val i v)
  · intro h0
    obtain ⟨_, _, hbij⟩ := isoSec h0
    -- The smooth bundle isomorphism of Lemma 2.28 acts bijectively
    -- on smooth sections over every coordinate open set.
    let secInv : ∀ U : Opens S.carrier,
        Sec B (fieldRule E G Y) U →ₗ[ℂ] Sec B (effectiveRule E h) U :=
      fun U => (LinearEquiv.ofBijective (tauHat B hg h U) (hbij U)).symm.toLinearMap
    have secRight (U : Opens S.carrier) (a : Sec B (fieldRule E G Y) U) :
        tauHat B hg h U (secInv U a) = a :=
      (LinearEquiv.ofBijective (tauHat B hg h U) (hbij U)).apply_symm_apply a
    have secInvVal (U : Opens S.carrier) (a : Sec B (fieldRule E G Y) U) (p : P) :
        (secInv U a).val p = (LinearEquiv.ofBijective (tauHat0 h) h0).symm (a.val p) := by
      apply h0.1
      have hv : tauHat0 h ((secInv U a).val p) = a.val p :=
        congrArg (fun z : Sec B (fieldRule E G Y) U => z.val p) (secRight U a)
      exact hv.trans
        ((LinearEquiv.ofBijective (tauHat0 h) h0).apply_symm_apply (a.val p)).symm
    have coherent : PreservesValues B secInv := by
      intro U U' a b p e
      rw [secInvVal U a p, secInvVal U' b p, e]
    let back := post B secInv coherent
    have hRight (a : oneForms B (fieldRule E G Y)) :
        tauHatStar B hg h (back a) = a := by
      apply Subtype.ext
      funext i v
      exact secRight (coordinateOpen S i) (a.val i v)
    refine ⟨⟨hinj, fun a => ⟨back a, hRight a⟩⟩, back, ?_, hRight, ?_⟩
    · intro a
      apply hinj
      exact hRight (tauHatStar B hg h a)
    · intro a i v p
      exact secInvVal (coordinateOpen S i) (a.val i v) p

end NzLean.DifferentialGeometry.AssociatedActionOnOneForms