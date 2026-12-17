import ComplexFiberBundle.Geometry.AssociatedBundles.EffectiveBundleProjection
import ComplexFiberBundle.Geometry.AssociatedBundles.ProjectedPrincipalFrames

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

/- Li–Sheng, arXiv 2602.13838v3, Extension classes, proof of Corollary 3.8,
   source line 1246. Fiber evaluation is compared with the direct image
   and the mixed-form quotient used in Theorem 2.37. The signed maps
   follow the right-principal convention of Theorem237.tauMap. We also
   give the identities for the positive orbit derivatives. -/

universe u

variable {R S G : ComplexManifold.{u}} [Group G.carrier]
  [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]

section Functoriality

variable {V W Z : Type u} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
  {A : Coefficients G V} {B : Coefficients G W} {C : Coefficients G Z}

/-- Composition on closed mixed forms modulo global boundaries. -/
private theorem sendComposite (P : PrincipalGeometry R S G)
    (f : V →ₗ[ℂ] W) (hf : Intertwines A B f)
    (g : W →ₗ[ℂ] Z) (hg : Intertwines B C g)
    (l : V →ₗ[ℂ] Z) (hl : Intertwines A C l)
    (e : g.comp f = l) (z : Dolbeault11 P A) :
    send11 P g hg (send11 P f hf z) = send11 P l hl z := by
  subst l
  refine Quotient.inductionOn z ?_
  intro a
  change class11 (sendRepresentative g hg (sendRepresentative f hf a)) =
    class11 (sendRepresentative (g.comp f) hl a)
  apply congrArg (fun b : GlobalMixed P C => class11 b)
  apply Subtype.ext
  rfl

private theorem sendCancel (P : PrincipalGeometry R S G)
    (f : V →ₗ[ℂ] W) (hf : Intertwines A B f)
    (g : W →ₗ[ℂ] V) (hg : Intertwines B A g)
    (e : g.comp f = LinearMap.id) (z : Dolbeault11 P A) :
    send11 P g hg (send11 P f hf z) = z := by
  refine (sendComposite P f hf g hg LinearMap.id (compatible_id A) e z).trans ?_
  refine Quotient.inductionOn z ?_
  intro a
  change class11 (sendRepresentative (LinearMap.id : V →ₗ[ℂ] V)
    (compatible_id A) a) = class11 a
  apply congrArg (fun b : GlobalMixed P A => class11 b)
  apply Subtype.ext
  rfl

private theorem inverseIntertwines (e : V ≃ₗ[ℂ] W)
    (he : Intertwines A B e.toLinearMap) :
    Intertwines B A e.symm.toLinearMap := by
  intro g w
  apply e.injective
  change e (e.symm (B.move g w)) = e (A.move g (e.symm w))
  have h : e (A.move g (e.symm w)) = B.move g (e (e.symm w)) :=
    he g (e.symm w)
  simp only [h, LinearEquiv.apply_symm_apply]

/-- The inverse on cohomology is induced by the inverse coefficient map. -/
def sendEquivalence11 (P : PrincipalGeometry R S G) (e : V ≃ₗ[ℂ] W)
    (he : Intertwines A B e.toLinearMap) : Dolbeault11 P A ≃ Dolbeault11 P B where
  toFun := send11 P e.toLinearMap he
  invFun := send11 P e.symm.toLinearMap (inverseIntertwines e he)
  left_inv := sendCancel P e.toLinearMap he e.symm.toLinearMap
    (inverseIntertwines e he) (by
      apply LinearMap.ext
      intro x
      exact e.symm_apply_apply x)
  right_inv := sendCancel P e.symm.toLinearMap (inverseIntertwines e he)
    e.toLinearMap he (by
      apply LinearMap.ext
      intro x
      exact e.apply_symm_apply x)

end Functoriality

/-- Pointwise chart components of a tangent section. -/
def tangentComponents (Y : ComplexManifold.{u}) :
    ((y : Y.carrier) → TangentSpace (modelI Y) y) →ₗ[ℂ] (Y.carrier → Y.model) where
  toFun v y := v y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Holomorphicity is tested after differentiating arbitrary holomorphic
    coordinates, using the imported intrinsic criterion for holoFields. -/
def tangentFields (Y : ComplexManifold.{u}) :
    Submodule ℂ ((y : Y.carrier) → TangentSpace (modelI Y) y) :=
  (holoFields Y).comap (tangentComponents Y)

/-- Evaluation and extraction of tangent components are inverse on
    holomorphic fields. -/
def fiberEvaluation (Y : ComplexManifold.{u}) :
    HField Y ≃ₗ[ℂ] tangentFields Y where
  toFun f := ⟨fun y => f.val y, f.property⟩
  invFun v := ⟨tangentComponents Y v.val, v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {Y : ComplexManifold.{u}} [MulAction G.carrier Y.carrier]

/-- Transition maps on the vertical direct-image fibers. -/
def verticalCoeff (h : HolomorphicAction G Y) : Coefficients G (tangentFields Y) where
  move g := (fiberEvaluation Y).toLinearMap.comp
    (((fieldCoeff h).move g).comp (fiberEvaluation Y).symm.toLinearMap)
  on_one v := by
    change fiberEvaluation Y ((fieldCoeff h).move 1 ((fiberEvaluation Y).symm v)) = v
    rw [(fieldCoeff h).on_one, LinearEquiv.apply_symm_apply]
  on_mul a b v := by
    change fiberEvaluation Y ((fieldCoeff h).move (a * b) ((fiberEvaluation Y).symm v)) =
      fiberEvaluation Y ((fieldCoeff h).move a ((fiberEvaluation Y).symm
        (fiberEvaluation Y ((fieldCoeff h).move b ((fiberEvaluation Y).symm v)))))
    rw [LinearEquiv.symm_apply_apply, (fieldCoeff h).on_mul]

/-- The pushforward equation in the product chart is evaluated at g • y. -/
theorem vertical_move (h : HolomorphicAction G Y) (g : G.carrier)
    (v : tangentFields Y) (y : Y.carrier) :
    ((verticalCoeff h).move g v).val (g • y) =
      td (modelI Y) (modelI Y) (fun z : Y.carrier => g • z) y (v.val y) :=
  (field_move_iff h g ((fiberEvaluation Y).symm v)
    ((fieldCoeff h).move g ((fiberEvaluation Y).symm v))).mp rfl y

theorem evaluation_intertwines (h : HolomorphicAction G Y) :
    Intertwines (fieldCoeff h) (verticalCoeff h) (fiberEvaluation Y).toLinearMap := by
  intro g v
  rfl


omit [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model] in
/-- The holomorphic sections of the coefficients used for the target
    Dolbeault group are exactly the joint holomorphic vertical fields
    with the direct-image overlap equation. -/
theorem verticalSections_iff_coefficients (P : PrincipalGeometry R S G)
    (h : HolomorphicAction G Y) (d : FiniteDimensional ℂ (HField Y))
    (U : Set S.carrier) (hU : IsOpen U)
    (b : Entries P U (Y.carrier → Y.model)) :
    b ∈ verticalSections P h d U hU ↔
      ∃ w : S.carrier → S.carrier → tangentFields Y,
        CoefficientFamilyHol P (verticalCoeff h) U w ∧
        ∀ (k s : S.carrier) (hs : s ∈ U) (hk : s ∈ (baseCover P).U k)
          (y : Y.carrier), (w k s).val y = b k s ⟨hs⟩ ⟨hk⟩ y := by
  change b ∈ verticalSet P Y U ↔ _
  rw [verticalSet_eq P h d U hU]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨f, hf, rfl⟩ := ha
    refine ⟨fun k s => fiberEvaluation Y (f k s), ?_, fun _ _ _ _ _ => rfl⟩
    exact mapCoefficientFamily P (fiberEvaluation Y).toLinearMap
      (evaluation_intertwines h) (U := U) (f := f) hf
  · rintro ⟨w, hw, ew⟩
    let f : S.carrier → S.carrier → HField Y :=
      fun k s => (fiberEvaluation Y).symm (w k s)
    have hf : FieldSectionHol P h U f :=
      mapCoefficientFamily P (fiberEvaluation Y).symm.toLinearMap
        (inverseIntertwines (fiberEvaluation Y) (evaluation_intertwines h))
        (U := U) (f := w) hw
    refine ⟨chartRows P U f, ⟨f, hf, rfl⟩, ?_⟩
    funext k s hs hk y
    exact ew k s hs.down hk.down y

/-- Direct orbit derivative, interpreted as a section of the tangent
bundle. Its holomorphicity is the infinitesimal action lemma of `AssociatedAtiyahClass`. -/
def orbitFields (h : HolomorphicAction G Y) : G.model →ₗ[ℂ] tangentFields Y where
  toFun v := ⟨fun y => td (modelI G) (modelI Y) (fun g : G.carrier => g • y) 1 v,
    (infinitesimal h v).property⟩
  map_add' a b := by
    apply Subtype.ext
    funext y
    exact map_add (td (modelI G) (modelI Y) (fun g : G.carrier => g • y) 1) a b
  map_smul' c a := by
    apply Subtype.ext
    funext y
    exact map_smul (td (modelI G) (modelI Y) (fun g : G.carrier => g • y) 1) c a

/-- Sign of the right principal convention of Theorem 2.37. -/
def hatTau (h : HolomorphicAction G Y) : G.model →ₗ[ℂ] tangentFields Y :=
  -orbitFields h

theorem orbitFields_at (h : HolomorphicAction G Y) (v : G.model) (y : Y.carrier) :
    (orbitFields h v).val y =
      td (modelI G) (modelI Y) (fun g : G.carrier => g • y) 1 v := rfl

theorem hatTau_at (h : HolomorphicAction G Y) (v : G.model) (y : Y.carrier) :
    (hatTau h v).val y =
      -(td (modelI G) (modelI Y) (fun g : G.carrier => g • y) 1 v) := rfl

omit [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model] in
theorem hatTau_compatible (P : PrincipalGeometry R S G)
    (h : HolomorphicAction G Y) :
    Intertwines (adCoeff P) (verticalCoeff h) (hatTau h) := by
  intro g v
  exact (congrArg (fiberEvaluation Y) (tau_compatible P h g v)).trans
    (evaluation_intertwines h g (tauMap h v))

omit [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model] in
theorem orbitFields_compatible (P : PrincipalGeometry R S G)
    (h : HolomorphicAction G Y) :
    Intertwines (adCoeff P) (verticalCoeff h) (orbitFields h) := by
  intro g v
  exact (congrArg (fiberEvaluation Y) (infinitesimal_compatible P h g v)).trans
    (evaluation_intertwines h g (infinitesimal h v))

omit [IsScalarTower ℝ ℂ S.model] in
/-- Evaluation commutes with the mixed Wirtinger differential on
    arbitrary one-form representatives. -/
theorem evaluation_dbar (a : Raw S (HField Y)) :
    dbar (post (fiberEvaluation Y).toLinearMap a) =
      post11 (fiberEvaluation Y).toLinearMap (dbar a) :=
  dbar_post (fiberEvaluation Y).toLinearMap a

def evaluation11 (P : PrincipalGeometry R S G) (h : HolomorphicAction G Y) :
    Dolbeault11 P (fieldCoeff h) ≃ Dolbeault11 P (verticalCoeff h) :=
  sendEquivalence11 P (fiberEvaluation Y) (evaluation_intertwines h)

/-- The same coefficient evaluation induces the map under the
    Čech–Dolbeault comparison of Theorem 2.37. -/
theorem evaluation_dolbeault (P : PrincipalGeometry R S G)
    (h : HolomorphicAction G Y) (c : CechH1 P (fieldCoeff h)) :
    evaluation11 P h (dolbeault P (fieldCoeff h) c) =
      dolbeault P (verticalCoeff h)
        (sendH1 P (fiberEvaluation Y).toLinearMap (evaluation_intertwines h) c) :=
  (dolbeault_natural P (fiberEvaluation Y).toLinearMap
    (evaluation_intertwines h) c).symm

def hat11 (P : PrincipalGeometry R S G) (h : HolomorphicAction G Y) :
    Dolbeault11 P (adCoeff P) → Dolbeault11 P (verticalCoeff h) :=
  send11 P (hatTau h) (hatTau_compatible P h)

/-- This equality uses the actual adjoint coefficients and tau11 of
    Theorem 2.37 for an arbitrary principal presentation Q. -/
theorem evaluation_tau11 (Q : PrincipalGeometry R S G)
    (h : HolomorphicAction G Y) (u : Dolbeault11 Q (adCoeff Q)) :
    evaluation11 Q h (tau11 Q h u) = hat11 Q h u := by
  exact sendComposite Q (tauMap h) (tau_compatible Q h)
    (fiberEvaluation Y).toLinearMap (evaluation_intertwines h)
    (hatTau h) (hatTau_compatible Q h) (by
      apply LinearMap.ext
      intro v
      rfl) u

theorem evaluation_positive11 (Q : PrincipalGeometry R S G)
    (h : HolomorphicAction G Y) (u : Dolbeault11 Q (adCoeff Q)) :
    evaluation11 Q h (send11 Q (infinitesimal h) (infinitesimal_compatible Q h) u) =
      send11 Q (orbitFields h) (orbitFields_compatible Q h) u := by
  exact sendComposite Q (infinitesimal h) (infinitesimal_compatible Q h)
    (fiberEvaluation Y).toLinearMap (evaluation_intertwines h)
    (orbitFields h) (orbitFields_compatible Q h) (by
      apply LinearMap.ext
      intro v
      rfl) u

section Presentations

variable {T H : ComplexManifold.{u}} [Group H.carrier] [MulAction H.carrier Y.carrier]

/-- The comparison in principal coordinates Q, retaining the original
    direct image of P. Both the sheaf and cohomology maps are specified
    by the same fiber evaluation. -/
def ProjectedComparison (P : PrincipalGeometry R S G) (Q : PrincipalGeometry T S H)
    (h : HolomorphicAction G Y) (hQ : HolomorphicAction H Y)
    (d : FiniteDimensional ℂ (HField Y)) : Prop :=
  (∀ (U : Set S.carrier) (w : S.carrier → S.carrier → Y.carrier → Y.model),
    DirectImageHol Q Y U w ↔ DirectImageHol P Y U w) ∧
  (∃ J : (∀ (U : Set S.carrier) (hU : IsOpen U),
      holomorphicSections Q hQ U ≃ₗ[ℂ] verticalSections P h d U hU),
    (∀ (U : Set S.carrier) (hU : IsOpen U) (a : holomorphicSections Q hQ U)
        (k s : S.carrier) (hs : s ∈ U) (hk : s ∈ (baseCover P).U k)
        (hkQ : s ∈ (baseCover Q).U k) (y : Y.carrier),
      (J U hU a).val k s ⟨hs⟩ ⟨hk⟩ y =
        (fiberEvaluation Y (a.val k s ⟨hs⟩ ⟨hkQ⟩)).val y) ∧
    (∀ (U V : Set S.carrier) (hU : IsOpen U) (hV : IsOpen V) (i : V ⊆ U)
        (a : holomorphicSections Q hQ U),
      restrictVertical P h d hU hV i (J U hU a) =
        J V hV (restrictCoefficients Q hQ i a)) ∧
    ∀ (U : Set S.carrier) (hU : IsOpen U) (c : S.carrier → ℂ)
        (hc : ScalarHol S U c) (a : holomorphicSections Q hQ U)
        (k s : S.carrier) (hs : s ∈ U) (hk : s ∈ (baseCover P).U k),
      (J U hU (multiplySection Q hQ c hc a)).val k s ⟨hs⟩ ⟨hk⟩ =
        c s • (J U hU a).val k s ⟨hs⟩ ⟨hk⟩) ∧
  (∀ (v : H.model) (y : Y.carrier),
    (fiberEvaluation Y (infinitesimal hQ v)).val y =
      td (modelI H) (modelI Y) (fun g : H.carrier => g • y) 1 v ∧
    (fiberEvaluation Y (tauMap hQ v)).val y = (hatTau hQ v).val y) ∧
  ∃ J11 : Dolbeault11 Q (fieldCoeff hQ) ≃ Dolbeault11 Q (verticalCoeff hQ),
    (∀ z, J11 z = send11 Q (fiberEvaluation Y).toLinearMap
      (evaluation_intertwines hQ) z) ∧
    (∀ c : CechH1 Q (fieldCoeff hQ),
      J11 (dolbeault Q (fieldCoeff hQ) c) = dolbeault Q (verticalCoeff hQ)
        (sendH1 Q (fiberEvaluation Y).toLinearMap (evaluation_intertwines hQ) c)) ∧
    (∀ u : Dolbeault11 Q (adCoeff Q),
      J11 (send11 Q (infinitesimal hQ) (infinitesimal_compatible Q hQ) u) =
        send11 Q (orbitFields hQ) (orbitFields_compatible Q hQ) u) ∧
    ∀ u : Dolbeault11 Q (adCoeff Q), J11 (tau11 Q hQ u) = hat11 Q hQ u

theorem comparisonInQuotientFrames (P : PrincipalGeometry R S G)
    (Q : PrincipalGeometry T S H) (h : HolomorphicAction G Y)
    (hQ : HolomorphicAction H Y) (d : FiniteDimensional ℂ (HField Y))
    (dom : (baseCover Q).U = (baseCover P).U)
    (act : ∀ k l s, s ∈ (baseCover P).U k → s ∈ (baseCover P).U l →
      ∀ y : Y.carrier, transG Q k l s • y = transG P k l s • y) :
    ProjectedComparison P Q h hQ d := by
  refine ⟨directImage_in_quotient_frames P Q dom act,
    ⟨projectedEvaluation P Q h hQ d dom act, ?_, ?_, ?_⟩,
    fun _ _ => ⟨rfl, rfl⟩,
    ⟨evaluation11 Q hQ, fun _ => rfl, evaluation_dolbeault Q hQ,
      evaluation_positive11 Q hQ, evaluation_tau11 Q hQ⟩⟩
  · intro U hU a k s hs hk hkQ y
    rfl
  · intro U V hU hV i a
    rfl
  · intro U hU c hc a k s hs hk
    rfl

end Presentations

/-- For arbitrary P we construct the effective group and its principal
quotient. On this very quotient we use the adCoeff, fieldCoeff, tau11
and Dolbeault11 of `AssociatedAtiyahClass`. Evaluation identifies the sheaf of field
coefficients with the original vertical direct image. The same
fiberwise evaluation induces the comparison on mixed forms.
Both signs are included in ProjectedComparison. -/
theorem verticalFieldDolbeaultComparison
    {R S G Y : ComplexManifold.{0}} [Group G.carrier] [MulAction G.carrier Y.carrier]
    (P : PrincipalGeometry R S G) (h : HolomorphicAction G Y)
    (d : FiniteDimensional ℂ (HField Y)) :
    let _ := NormedSpace.restrictScalars ℝ ℂ S.model
    ∃ (D : EffectiveGroup G Y) (T : ComplexManifold.{0}) (Q : PrincipalGeometry T S D.H)
      (p : R.carrier → T.carrier),
      Reduction.Presents P D T Q p ∧
      ProjectedComparison P Q h D.action d ∧
      (∀ (U : Set S.carrier) (hU : IsOpen U)
          (b : Entries Q U (Y.carrier → Y.model)),
        b ∈ verticalSections Q D.action d U hU ↔
          ∃ w : S.carrier → S.carrier → tangentFields Y,
            CoefficientFamilyHol Q (verticalCoeff D.action) U w ∧
            ∀ (k s : S.carrier) (hs : s ∈ U) (hk : s ∈ (baseCover Q).U k)
              (y : Y.carrier), (w k s).val y = b k s ⟨hs⟩ ⟨hk⟩ y) ∧
      ∀ a : Raw S (HField Y),
        dbar (post (fiberEvaluation Y).toLinearMap a) =
          post11 (fiberEvaluation Y).toLinearMap (dbar a) := by
  let _ := NormedSpace.restrictScalars ℝ ℂ S.model
  obtain ⟨D⟩ := effectiveGroupExists P h
  let Q := Reduction.bundle P D
  refine ⟨D,Reduction.space P D,Q,Reduction.image P D,Reduction.presentsEffective P D,
    comparisonInQuotientFrames P Q h D.action d (Reduction.domain_eq P D) ?_,
    verticalSections_iff_coefficients Q D.action d,evaluation_dbar⟩
  intro i j s hi hj y
  change transG (Reduction.bundle P D) i j s • y = _
  rw [Reduction.label_change P D i j s hi hj]
  exact D.on_fiber _ _

end ComplexFiberBundle.Geometry.AssociatedBundles.VerticalFields
end
