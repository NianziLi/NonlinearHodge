import NonlinearBKNMorphism.Geometry.FlatBundles.FlatBundleIsomorphism
import NonlinearBKNMorphism.Geometry.Coverings.SmoothHomotopyPrimitive
import NonlinearBKNMorphism.Geometry.KahlerFibrations.ConnectedActionPreservesKahlerClass
import NonlinearBKNMorphism.Geometry.FlatBundles.FlatFrameSmoothnessCriterion

/- Li–Sheng, arXiv:2602.13838v3, §5, Lemma 5.12,
   lem:fib_Kah_equivalence and eq:rho-equivariance.

   Lemma 5.11 identifies the associated bundle with the diagonal
   quotient. Definition 4.18 imposes the class condition in every
   principal frame. The coordinate identities below exhibit the
   differential forms and both joint smoothness tests explicitly.

   The parent Theorem 1.16 (= 6.32) still requires the geometry of
   arbitrary curve families, the moduli spaces and the nonabelian
   Hodge comparison. -/

noncomputable section

namespace NzLean.NonlinearHarmonicMetrics.Lemma512

open Filter
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.Lemma511
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
  (Bil SmoothClosed SmoothOne oneChart twoChart exteriorOne pullTwo)
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass
  (H0 IsKahler HolomorphicAction preserveClass)
open NzLean.NonlinearHarmonicMetrics.FlatFrameSmoothnessCriterion

universe u

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  {Y : Type u} [TopologicalSpace Y] [ChartedSpace E Y]
  [IsManifold 𝓘(ℂ,E) 1 Y] [T2Space Y] [SecondCountableTopology Y]

/-- The coefficient of a real one-form in the chart at a uses the
    differential of the transition from that chart to the chart at y. -/
theorem oneChartEvaluation (β : Y → E →L[ℝ] ℝ) (a : Y) (z v : E) :
    let y := (chartAt E a).symm z
    let L := fderiv ℝ (fun t : E => chartAt E y ((chartAt E a).symm t)) z
    oneChart β a z v = β y (L v) := by
  rfl

/-- The same transition differential acts on both arguments of a
    real two-form in a fixed coordinate chart. -/
theorem twoChartEvaluation (θ : Y → Bil E) (a : Y) (z u v : E) :
    let y := (chartAt E a).symm z
    let L := fderiv ℝ (fun t : E => chartAt E y ((chartAt E a).symm t)) z
    twoChart θ a z u v = θ y (L u) (L v) := by
  rfl

/-- Alternation, smoothness and the coordinate exterior derivative
    equation for the underlying closed real two-form. -/
theorem kahlerClosedInCharts (θ : Y → Bil E) (hθ : IsKahler θ) :
    (∀ (y : Y) (u v : E), θ y u v = -(θ y v u)) ∧
    ∀ (a : Y) (z : E), z ∈ (chartAt E a).target →
      ContDiffAt ℝ ∞ (twoChart θ a) z ∧
      ∀ u v t : E, fderiv ℝ (twoChart θ a) z u v t =
        fderiv ℝ (twoChart θ a) z v u t -
        fderiv ℝ (twoChart θ a) z t u v := by
  have hc : SmoothClosed θ := hθ.1
  exact hc

/-- Membership in the full real de Rham class uses a single global
    smooth real one-form whose exterior derivative is the difference. -/
theorem kahlerClassInCharts (w θ : Y → Bil E) :
    θ ∈ H0 w ↔
      IsKahler θ ∧ ∃ β : Y → E →L[ℝ] ℝ,
        (∀ a : Y, ∀ z ∈ (chartAt E a).target,
          ContDiffAt ℝ ∞ (oneChart β a) z) ∧
        ∀ (y : Y) (u v : E), θ y u v - w y u v =
          fderiv ℝ (oneChart β y) (chartAt E y y) u v -
          fderiv ℝ (oneChart β y) (chartAt E y y) v u := by
  change (IsKahler θ ∧ ∃ β : Y → E →L[ℝ] ℝ,
    SmoothOne β ∧ θ - w = exteriorOne β) ↔ _
  constructor
  · rintro ⟨hk, β, hs, hd⟩
    refine ⟨hk, β, hs, ?_⟩
    intro y u v
    exact congrArg (fun T : Y → Bil E => T y u v) hd
  · rintro ⟨hk, β, hs, hd⟩
    refine ⟨hk, β, hs, ?_⟩
    funext y
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact hd y u v

/-- Evaluation of the pullback by the real chart differential. -/
theorem pullTwoEvaluation (θ : Y → Bil E) (f : Y → Y)
    (y : Y) (u v : E) :
    let L := fderiv ℝ
      (fun z : E => chartAt E (f y) (f ((chartAt E y).symm z)))
      (chartAt E y y)
    pullTwo θ f y u v = θ (f y) (L u) (L v) := by
  rfl

end Forms

section Coordinates

variable {Γ D S G Y : Type u} [Group Γ] [Group G]
  [MulAction Γ D] [MulAction G Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y]

/-- The covering frame sends y to the quotient point [d,y]. -/
theorem coveringFrameEvaluation (ρ : Γ →* G)
    (C : FlatTotal D ρ Y ≃ S × Y) (η : FlatTotal D ρ Y → Bil E)
    (d : D) (y : Y) (u v : E) :
    let f : Y → Y := fun z => (C (xRep ρ d z)).2
    let L := fderiv ℝ
      (fun z : E => chartAt E (f y) (f ((chartAt E y).symm z)))
      (chartAt E y y)
    flatForm ρ C η d y u v = η (xRep ρ d y) (L u) (L v) := by
  rfl

/-- The associated-bundle frame represented by (d,g) sends y to
    [d,g • y] under the identification of Lemma 5.11. -/
theorem principalFrameEvaluation (ρ : Γ →* G)
    (C : FlatTotal D ρ Y ≃ S × Y) (η : FlatTotal D ρ Y → Bil E)
    (d : D) (g : G) (y : Y) (u v : E) :
    let f : Y → Y := fun z => (C (xRep ρ d (g • z))).2
    let L := fderiv ℝ
      (fun z : E => chartAt E (f y) (f ((chartAt E y).symm z)))
      (chartAt E y y)
    principalForm ρ C η (pRep ρ d g) y u v =
      η (xRep ρ d (g • y)) (L u) (L v) := by
  rfl

/-- The vertical coefficient in the inverse bundle chart is obtained
    by differentiating the fiber coordinate while the lift d stays fixed.
    The target tangent coordinates are centered at the image of z. -/
theorem verticalCoefficientEvaluation (ρ : Γ →* G)
    (C : FlatTotal D ρ Y ≃ S × Y) (η : FlatTotal D ρ Y → Bil E)
    (d : D) (b : Y) (z u v : E) :
    let e : E → FlatTotal D ρ Y :=
      fun t => xRep ρ d ((chartAt E b).symm t)
    let L := fderiv ℝ (fun t : E => chartAt E (C (e z)).2 (C (e t)).2) z
    verticalCoefficient ρ C η d b z u v = η (e z) (L u) (L v) := by
  rfl

/-- The diagonal quotient produces the inverse in the deck-change
    identity of Lemma 5.11. -/
private theorem deckFrame (ρ : Γ →* G) (C : FlatTotal D ρ Y ≃ S × Y)
    (η : FlatTotal D ρ Y → Bil E) (γ : Γ) (d : D) :
    flatForm ρ C η (γ • d) =
      principalForm ρ C η (pRep ρ d ((ρ γ)⁻¹)) := by
  have he : (xRep ρ (γ • d) : Y → FlatTotal D ρ Y) =
      (fun y : Y => xRep ρ d ((ρ γ)⁻¹ • y)) := by
    letI : MulAction Γ Y := MulAction.compHom Y ρ
    funext y
    apply Quotient.sound
    refine ⟨γ, ?_⟩
    change (γ • d, ρ γ • ((ρ γ)⁻¹ • y)) = (γ • d, y)
    rw [smul_smul, mul_inv_cancel, one_smul]
  unfold flatForm
  rw [he] <;> rfl

private theorem identityFrame (ρ : Γ →* G) (C : FlatTotal D ρ Y ≃ S × Y)
    (η : FlatTotal D ρ Y → Bil E) (d : D) :
    flatForm ρ C η d = principalForm ρ C η (pRep ρ d (1 : G)) := by
  have h := deckFrame ρ C η (1 : Γ) d
  rw [one_smul, map_one, inv_one] at h
  exact h

/-- In the frame used to store the coefficients the coordinate change
    is the identity. Its differential is computed on the open chart target. -/
private theorem readPreferred (ρ : Γ →* G) (C : FlatTotal D ρ Y ≃ S × Y)
    (η : FlatTotal D ρ Y → Bil E) (s : S) (d : D)
    (hd : ∀ y : Y, C.symm (s,y) = xRep ρ d y) :
    flatForm ρ C η d = (fun y : Y => η (C.symm (s,y))) := by
  let f : Y → Y := fun z => (C (xRep ρ d z)).2
  have hf : f = (id : Y → Y) := by
    funext z
    change (C (xRep ρ d z)).2 = z
    rw [← hd z, C.apply_symm_apply]
  funext y
  let L (g : Y → Y) : E →L[ℝ] E :=
    fderiv ℝ (fun z : E => chartAt E (g y) (g ((chartAt E y).symm z)))
      (chartAt E y y)
  have hL : L f = ContinuousLinearMap.id ℝ E := by
    have he : (fun z : E => chartAt E y ((chartAt E y).symm z))
        =ᶠ[𝓝 (chartAt E y y)] (id : E → E) := by
      filter_upwards [(chartAt E y).open_target.mem_nhds
        ((chartAt E y).map_source (mem_chart_source E y))] with z hz
      exact (chartAt E y).right_inv hz
    rw [hf]
    change fderiv ℝ (fun z : E => chartAt E y ((chartAt E y).symm z))
      (chartAt E y y) = ContinuousLinearMap.id ℝ E
    rw [he.fderiv_eq, fderiv_id]
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro t
  refine (coveringFrameEvaluation ρ C η d y v t).trans ?_
  change η (xRep ρ d y) (L f v) (L f t) = η (C.symm (s,y)) v t
  rw [hL, hd y] <;> rfl

end Coordinates

section Objects

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  {Γ D S G Y : Type u} [Group Γ] [Group G]
  [TopologicalSpace D] [MulAction Γ D] [MulAction G Y]
  [TopologicalSpace S] [ChartedSpace F S] [IsManifold 𝓘(ℂ,F) 1 S]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) 1 Y]
  [T2Space Y] [SecondCountableTopology Y]

/-- Joint smoothness means smoothness in the product of the base model
    and the fiber model, at every fiber coordinate in every chart. -/
theorem atBaseInCharts (W : S → Y → Bil E) (s : S) :
    AtBase F W s ↔
      ∀ (b : Y) (z : E), z ∈ (chartAt E b).target →
        ContDiffAt ℝ ∞
          (fun q : F × E => twoChart (W ((chartAt F s).symm q.1)) b q.2)
          (chartAt F s s, z) := by
  rfl

/-- The covering atlas tests joint smoothness on a local inverse sheet
    through each point of the universal cover. -/
theorem smoothCoverInCharts (π : D → S) (W : D → Y → Bil E) :
    SmoothCover F π W ↔
    ∀ d : D, ∃ (U : Set S) (σ : S → D),
      IsOpen U ∧ π d ∈ U ∧
      (∀ s ∈ U, ContinuousAt σ s ∧ π (σ s) = s) ∧
      (∀ᶠ e in 𝓝 d, σ (π e) = e) ∧
      ∀ (b : Y) (z : E), z ∈ (chartAt E b).target →
        ContDiffAt ℝ ∞
          (fun q : F × E =>
            twoChart (W (σ ((chartAt F (π d)).symm q.1))) b q.2)
          (chartAt F (π d) (π d), z) := by
  constructor
  · intro h d
    obtain ⟨U, σ, hσ, hd, hi, hb⟩ := h d
    refine ⟨U, σ, hσ.1, hd, hσ.2, hi, ?_⟩
    exact (atBaseInCharts F (fun s => W (σ s)) (π d)).mp hb
  · intro h d
    obtain ⟨U, σ, hU, hd, hσ, hi, hb⟩ := h d
    refine ⟨U, σ, ⟨hU, hσ⟩, hd, hi, ?_⟩
    exact (atBaseInCharts F (fun s => W (σ s)) (π d)).mpr hb

/-- Smoothness of the vertical tensor is tested in every local bundle
    chart induced by a covering sheet. The coefficient here is the
    differentiated inverse chart in verticalCoefficientEvaluation. -/
theorem smoothVerticalInCharts (ρ : Γ →* G) (π : D → S)
    (C : FlatTotal D ρ Y ≃ S × Y) (η : FlatTotal D ρ Y → Bil E) :
    SmoothVertical F ρ π C η ↔
      ∀ (U : Set S) (σ : S → D), IsOpen U →
        (∀ s ∈ U, ContinuousAt σ s ∧ π (σ s) = s) →
        ∀ s ∈ U, ∀ (b : Y) (z : E), z ∈ (chartAt E b).target →
          ContDiffAt ℝ ∞
            (fun q : F × E => verticalCoefficient ρ C η
              (σ ((chartAt F s).symm q.1)) b q.2)
            (chartAt F s s, z) := by
  constructor
  · intro h U σ hU hσ s hs b z hz
    exact h U σ ⟨hU,hσ⟩ s hs b z hz
  · intro h U σ hσ s hs b z hz
    exact h U σ hσ.1 hσ.2 s hs b z hz

/-- A smooth vertical real two-form on the flat quotient, Kähler on
    each fiber and in the specified class in every principal frame.
    C records the chosen tangent coordinates separately on each fiber. -/
abbrev ModeledMetrics (ρ : Γ →* G) (π : D → S)
    (C : FlatTotal D ρ Y ≃ S × Y) (w : Y → Bil E) :=
  {η : FlatTotal D ρ Y → Bil E //
    (∀ s : S, IsKahler (fun y : Y => η (C.symm (s,y)))) ∧
    SmoothVertical F ρ π C η ∧
    ∀ p : PrincipalTotal D ρ, principalForm ρ C η p ∈ H0 w}

/-- Smooth maps into the whole Kähler class, with the inverse
    pullback convention of equation eq:rho-equivariance. -/
abbrev SmoothClassMaps (ρ : Γ →* G) (π : D → S) (w : Y → Bil E) :=
  {h : D → {θ : Y → Bil E // θ ∈ H0 w} //
    SmoothCover F π (fun d => (h d).val) ∧
    ∀ (γ : Γ) (d : D), (h (γ • d)).val =
      pullTwo (h d).val (fun y : Y => (ρ γ)⁻¹ • y)}

end Objects

/-- The construction in arbitrary finite-dimensional complex manifold
    charts. The action hypothesis spells out joint smoothness and complex
    linearity of the partial differentials. Connectedness then gives
    preservation of the entire Kähler class by preserveClass. -/
private theorem assembleCorrespondence
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A]
    [IsScalarTower ℝ ℂ A] [FiniteDimensional ℂ A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {S G Y D : Type u}
    [TopologicalSpace S] [ChartedSpace F S] [IsManifold 𝓘(ℂ,F) 1 S]
    [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [CompactSpace S]
    [Group G] [TopologicalSpace G] [ChartedSpace A G]
    [LieGroup 𝓘(ℂ,A) ∞ G] [T2Space G] [SecondCountableTopology G] [ConnectedSpace G]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) 1 Y]
    [T2Space Y] [SecondCountableTopology Y]
    [MulAction G Y] [FaithfulSMul G Y]
    (hact : Continuous (fun q : G × Y => q.1 • q.2) ∧
      ∀ (a : G) (b c : Y) (u : A) (z : E),
        u ∈ (chartAt A a).target → z ∈ (chartAt E b).target →
        (chartAt A a).symm u • (chartAt E b).symm z ∈ (chartAt E c).source →
        let Φ := fun (s : A) (x : E) =>
          chartAt E c ((chartAt A a).symm s • (chartAt E b).symm x)
        ContDiffAt ℝ ∞ (fun q : A × E => Φ q.1 q.2) (u,z) ∧
        (∀ v : A, fderiv ℝ (fun s => Φ s z) u (Complex.I • v) =
          Complex.I • fderiv ℝ (fun s => Φ s z) u v) ∧
        ∀ v : E, fderiv ℝ (Φ u) z (Complex.I • v) =
          Complex.I • fderiv ℝ (Φ u) z v)
    (s₀ : S) (ρ : FundamentalGroup S s₀ →* G)
    [TopologicalSpace D] [SimplyConnectedSpace D]
    [MulAction (FundamentalGroup S s₀) D]
    [ContinuousConstSMul (FundamentalGroup S s₀) D]
    (π : D → S) (hp : IsCoveringMap π) (hs : Function.Surjective π)
    (hi : ∀ (γ : FundamentalGroup S s₀) (d : D), π (γ • d) = π d)
    (ht : ∀ a b : D, π b = π a → ∃! γ : FundamentalGroup S s₀, γ • a = b)
    (w : Y → Bil E) (hw : IsKahler w) :
    let C := fiberCoordinates ρ π hs hi ht Y
    ∃! e : ModeledMetrics F ρ π C w ≃ SmoothClassMaps F ρ π w,
      (∀ (η : ModeledMetrics F ρ π C w) (d : D),
        ((e η).val d).val = flatForm ρ C η.val d) ∧
      (∀ (h : SmoothClassMaps F ρ π w) (d : D),
        flatForm ρ C (e.symm h).val d = (h.val d).val) ∧
      ∀ (h : SmoothClassMaps F ρ π w) (d : D) (g : G),
        principalForm ρ C (e.symm h).val (pRep ρ d g) =
          pullTwo (h.val d).val (fun y : Y => g • y) := by
  have hol : HolomorphicAction A E G Y := hact
  have stable (g : G) :
      ∀ θ ∈ H0 w, pullTwo θ (fun y : Y => g • y) ∈ H0 w := by
    obtain ⟨_, _, _, hclass, _⟩ :=
      preserveClass (A := A) (E := E) hol w hw g
    exact hclass
  let C := fiberCoordinates ρ π hs hi ht Y
  let r : S → D := fun s => Classical.choose (hs s)
  have hr (s : S) : π (r s) = s := Classical.choose_spec (hs s)
  have preferred (η : FlatTotal D ρ Y → Bil E) (s : S) :
      flatForm ρ C η (r s) = (fun y : Y => η (C.symm (s,y))) :=
    readPreferred ρ C η s (r s) (fun _ => rfl)
  -- The first and fifth conclusions of the imported frame criterion.
  -- Its metric input requires only the Kähler property on each slice.
  have frameCriterion (η : FlatTotal D ρ Y → Bil E)
      (hη : ∀ s : S, IsKahler (fun y : Y => η (C.symm (s,y)))) :
      (∀ (d : D) (g : G), principalForm ρ C η (pRep ρ d g) =
        pullTwo (flatForm ρ C η d) (fun y : Y => g • y)) ∧
      (SmoothCover F π (flatForm ρ C η) ↔ SmoothVertical F ρ π C η) := by
    obtain ⟨frm, _, _, _, reg, _, _, _, _, _⟩ :=
      smoothnessAndKahlerClass (F := F) (A := A) (E := E)
        hol s₀ ρ π hp hs hi ht w hw η hη
    exact ⟨frm, reg⟩
  have tests (η : FlatTotal D ρ Y → Bil E)
      (hη : ∀ s : S, IsKahler (fun y : Y => η (C.symm (s,y)))) :
      (SmoothCover F π (flatForm ρ C η) ↔ SmoothVertical F ρ π C η) ∧
      (∀ (γ : FundamentalGroup S s₀) (d : D),
        flatForm ρ C η (γ • d) =
          pullTwo (flatForm ρ C η d) (fun y : Y => (ρ γ)⁻¹ • y)) ∧
      ∀ (d : D) (g : G), principalForm ρ C η (pRep ρ d g) =
        pullTwo (flatForm ρ C η d) (fun y : Y => g • y) := by
    obtain ⟨frm, reg⟩ := frameCriterion η hη
    refine ⟨reg, ?_, frm⟩
    intro γ d
    exact (deckFrame ρ C η γ d).trans (frm d ((ρ γ)⁻¹))
  -- Pull back in the covering frame. Its class follows by using [d,1].
  let toMap : ModeledMetrics F ρ π C w → SmoothClassMaps F ρ π w := by
    intro η
    have t := tests η.val η.property.1
    have mem (d : D) : flatForm ρ C η.val d ∈ H0 w := by
      rw [identityFrame ρ C η.val d]
      exact η.property.2.2 (pRep ρ d 1)
    exact ⟨fun d => ⟨flatForm ρ C η.val d, mem d⟩,
      t.1.mpr η.property.2.1, t.2.1⟩
  -- In the preferred frame over s the inverse pullback has precisely
  -- the coefficients of h(r(s)). The choice of r need not be continuous.
  let descend (h : SmoothClassMaps F ρ π w) (x : FlatTotal D ρ Y) : Bil E :=
    (h.val (r (C x).1)).val (C x).2
  have slice (h : SmoothClassMaps F ρ π w) (s : S) :
      (fun y : Y => descend h (C.symm (s,y))) = (h.val (r s)).val := by
    funext y
    exact congrArg (fun q : S × Y => (h.val (r q.1)).val q.2)
      (C.apply_symm_apply (s,y))
  have descK (h : SmoothClassMaps F ρ π w) (s : S) :
      IsKahler (fun y : Y => descend h (C.symm (s,y))) := by
    rw [slice h s]
    exact ((kahlerClassInCharts w (h.val (r s)).val).mp
      (h.val (r s)).property).1
  -- Equivariance recovers h in every lift, proving independence of the
  -- lift used for the inverse pullback.
  have pullDesc (h : SmoothClassMaps F ρ π w) :
      flatForm ρ C (descend h) = (fun d : D => (h.val d).val) := by
    funext d
    obtain ⟨γ, hγ, _⟩ := ht (r (π d)) d (hr (π d)).symm
    have e0 := (preferred (descend h) (π d)).trans (slice h (π d))
    have ed := (tests (descend h) (descK h)).2.1 γ (r (π d))
    rw [e0, ← h.property.2 γ (r (π d)), hγ] at ed
    exact ed
  have principalDesc (h : SmoothClassMaps F ρ π w) (d : D) (g : G) :
      principalForm ρ C (descend h) (pRep ρ d g) =
        pullTwo (h.val d).val (fun y : Y => g • y) := by
    exact ((tests (descend h) (descK h)).2.2 d g).trans
      (congrArg (fun θ : Y → Bil E => pullTwo θ (fun y : Y => g • y))
        (congrFun (pullDesc h) d))
  let toMetric : SmoothClassMaps F ρ π w → ModeledMetrics F ρ π C w := by
    intro h
    have t := tests (descend h) (descK h)
    refine ⟨descend h, descK h, t.1.mp ?_, ?_⟩
    · rw [pullDesc h]
      exact h.property.1
    · intro p
      induction p using Quotient.inductionOn with
      | h z =>
        rcases z with ⟨d,g⟩
        change principalForm ρ C (descend h) (pRep ρ d g) ∈ H0 w
        rw [principalDesc h d g]
        exact stable g _ (h.val d).property
  -- The preferred frames detect all coefficients of a vertical tensor.
  -- Recovery in all covering frames gives the other inverse identity.
  let e : ModeledMetrics F ρ π C w ≃ SmoothClassMaps F ρ π w :=
    { toFun := toMap
      invFun := toMetric
      left_inv := by
        intro η
        apply Subtype.ext
        funext x
        change flatForm ρ C η.val (r (C x).1) (C x).2 = η.val x
        exact (congrFun (preferred η.val (C x).1) (C x).2).trans
          (congrArg η.val (C.symm_apply_apply x))
      right_inv := by
        intro h
        apply Subtype.ext
        funext d
        apply Subtype.ext
        exact congrFun (pullDesc h) d }
  refine ⟨e, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro η d
    rfl
  · intro h d
    exact congrFun (pullDesc h) d
  · intro h d g
    exact principalDesc h d g
  · intro e' he'
    apply Equiv.ext
    intro η
    apply Subtype.ext
    funext d
    apply Subtype.ext
    exact he'.1 η d

/-- Li–Sheng, Lemma 5.12, on the project's complex manifolds.
    The cover and deck conditions specify the universal covering used
    in Lemma 5.11. The equivalence is uniquely characterized by pullback
    in covering frames. Its inverse has pullback h(d) at every lift and
    g* h(d) in every principal frame [d,g]. The construction uses only
    the complex atlas on the compact connected Kähler base. -/
theorem fiberwiseKahlerEquivalence
    (S G Y : NonlinearHodge.PaperGeometry.ComplexManifold.{u})
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [FiniteDimensional ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [FiniteDimensional ℂ G.model]
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    [FiniteDimensional ℂ Y.model]
    [IsManifold 𝓘(ℂ,S.model) 1 S.carrier]
    [T2Space S.carrier] [SecondCountableTopology S.carrier]
    [ConnectedSpace S.carrier] [CompactSpace S.carrier]
    [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
    [T2Space G.carrier] [SecondCountableTopology G.carrier]
    [ConnectedSpace G.carrier]
    [IsManifold 𝓘(ℂ,Y.model) 1 Y.carrier]
    [T2Space Y.carrier] [SecondCountableTopology Y.carrier]
    [MulAction G.carrier Y.carrier] [FaithfulSMul G.carrier Y.carrier]
    (hol : HolomorphicAction G.model Y.model G.carrier Y.carrier)
    (s₀ : S.carrier) (ρ : FundamentalGroup S.carrier s₀ →* G.carrier)
    {D : Type u} [TopologicalSpace D] [SimplyConnectedSpace D]
    [MulAction (FundamentalGroup S.carrier s₀) D]
    [ContinuousConstSMul (FundamentalGroup S.carrier s₀) D]
    (π : D → S.carrier)
    (cover : IsCoveringMap π ∧ Function.Surjective π)
    (deck : (∀ (γ : FundamentalGroup S.carrier s₀) (d : D), π (γ • d) = π d) ∧
      ∀ a b : D, π b = π a → ∃! γ : FundamentalGroup S.carrier s₀, γ • a = b)
    (ωY : {w : Y.carrier → Bil Y.model // IsKahler w}) :
    let C := fiberCoordinates ρ π cover.2 deck.1 deck.2 Y.carrier
    ∃! e : ModeledMetrics S.model ρ π C ωY.val ≃ SmoothClassMaps S.model ρ π ωY.val,
      (∀ (η : ModeledMetrics S.model ρ π C ωY.val) (d : D),
        ((e η).val d).val = flatForm ρ C η.val d) ∧
      (∀ (h : SmoothClassMaps S.model ρ π ωY.val) (d : D),
        flatForm ρ C (e.symm h).val d = (h.val d).val) ∧
      ∀ (h : SmoothClassMaps S.model ρ π ωY.val) (d : D) (g : G.carrier),
        principalForm ρ C (e.symm h).val (pRep ρ d g) =
          pullTwo (h.val d).val (fun y : Y.carrier => g • y) := by
  exact assembleCorrespondence (F := S.model) (A := G.model) (E := Y.model)
    (S := S.carrier) (G := G.carrier) (Y := Y.carrier) (D := D)
    hol s₀ ρ π cover.1 cover.2 deck.1 deck.2 ωY.val ωY.property

end NzLean.NonlinearHarmonicMetrics.Lemma512

end
