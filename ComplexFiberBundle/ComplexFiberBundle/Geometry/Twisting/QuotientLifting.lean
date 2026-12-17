import ComplexFiberBundle.Geometry.Twisting.AutomorphismCoefficients

/-!
Li–Sheng, §6.1, Proposition 6.9, with the quotient convention of
DolbeaultGraphTranslation. The comparison of smooth vertical tests
uses vertical_extension from VerticalBracketTests. We derive vertical
involutivity from the given Dolbeault condition at zero and use it to
pass from the prescribed representatives to all representatives.
Expansion in a real basis then gives the test for smooth base sections.
-/

namespace ComplexFiberBundle.Geometry.Twisting.TwistedLifts.LiftConstruction

noncomputable section

open Filter TopologicalSpace
open scoped Manifold ContDiff Topology BigOperators
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u v w z

variable {B F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × F) X] [IsManifold 𝓘(ℝ, B × F) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
  (P : ComplexFiberBundleOver B F X S Y) (H : Dolbeault P)
  (g : VerticalMetric P)

/-- Every vector of the antiholomorphic vertical tangent is the value
of one of the smooth germs occurring in the bracket tests. -/
theorem vertical_test_through (D : Dolbeault P) (a : X) (t : ↥(P.T01 a)) :
    ∃ U : ∀ x, Fiber P x, VRegular P a U ∧
      pairAt a (verticalField P U a) (verticalField P (turn P U) a) = t.val := by
  have ht : ∃ v : Fiber P a, t.val = vec v.val (P.J a v).val := t.property
  obtain ⟨v, hv⟩ := ht
  obtain ⟨U, hu, hr⟩ := vertical_extension (P := P) D a v
  refine ⟨U, hr, ?_⟩
  change pairAt a (inc P a (U a)) (inc P a (P.J a (U a))) = t.val
  rw [hu, hv]
  rfl

/-- The retraction used in the vertical Koszul formulas introduces no
restriction relating the Kähler metric to a particular Dolbeault
operator. On vertical fields each projected bracket is the actual
bracket, independently of the retraction. -/
theorem kahler_change_dolbeault (D : Dolbeault P) (G : Kahler P H g) :
    Kahler P D g := by
  refine ⟨G.smooth, G.symmetric, G.positive, G.skewJ, ?_⟩
  intro a U Z W hu hz hw
  have eqBr (V Q : ∀ x, Fiber P x) (hv : VRegular P a V) (hq : VRegular P a Q) :
      br P D a (verticalField P V) Q = br P H a (verticalField P V) Q := by
    have he : ∀ᶠ x in 𝓝 a, baseDifferential P x (verticalField P V x) = 0 :=
      Filter.Eventually.of_forall fun x => (V x).property
    apply Subtype.ext
    exact (bracket_of_vertical_germ P D a (verticalField P V) hv.1 he Q hq).trans
      (bracket_of_vertical_germ P H a (verticalField P V) hv.1 he Q hq).symm
  unfold dOmega
  rw [eqBr U Z hu hz, eqBr Z W hz hw, eqBr U W hu hw]
  exact G.closed a U Z W hu hz hw

/-- The fundamental form is alternating, positive on (u,Ju), detected
by the smooth vertical tests, and closed on vertical arguments. -/
theorem fundamental_pairing (G : Kahler P H g) (a : X) :
    (∀ u v : Fiber P a, omegaValue P g a u v = -omegaValue P g a v u) ∧
    (∀ u : Fiber P a, u ≠ 0 → 0 < omegaValue P g a u (P.J a u)) ∧
    (∀ u : Fiber P a, (∀ W, VRegular P a W → omegaValue P g a u (W a) = 0) → u = 0) ∧
    ∀ U V W, VRegular P a U → VRegular P a V → VRegular P a W →
      dOmega P H g a U V W = 0 := by
  have pos (u : Fiber P a) (hu : u ≠ 0) : 0 < omegaValue P g a u (P.J a u) := by
    change 0 < g a (P.J a u) (P.J a u)
    apply G.positive a (P.J a u)
    intro h
    have he := P.square a u
    rw [h, map_zero] at he
    exact hu (neg_eq_zero.mp he.symm)
  refine ⟨?_, pos, ?_, G.closed a⟩
  · intro u v
    unfold omegaValue
    rw [G.skewJ a u v, G.symmetric a u (P.J a v)]
  · intro u hu
    obtain ⟨W, he, hw⟩ := vertical_extension (P := P) H a (P.J a u)
    have hz := hu W hw
    rw [he] at hz
    by_contra h
    exact (pos u h).ne' hz

/-- The class of a vertical pair u+i v has the (1,0) representative
z-iJz with 2z=u+Jv. The complementary pair is in the actual T01. -/
theorem vertical_projection (a : X) (u v : Fiber P a) :
    ∃ z : Fiber P a, z + z = u + P.J a v ∧
      pairAt a (inc P a z) (-(inc P a (P.J a z))) ∈ P.T10 a ∧
      barClass P a (inc P a u) (inc P a v) =
        barClass P a (inc P a z) (-(inc P a (P.J a z))) := by
  let z := (2 : ℝ)⁻¹ • (u + P.J a v)
  have hz : z + z = u + P.J a v := by
    rw [← two_smul ℝ z]
    unfold z
    rw [smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul]
  have hj := congrArg (P.J a) hz
  rw [map_add, map_add, P.square] at hj
  refine ⟨z, hz, ⟨z, rfl⟩, ?_⟩
  apply (barClass_eq P a _ _ _ _).mpr
  refine ⟨u - z, ?_, ?_⟩
  · rw [map_sub (inc P a)]
  · rw [sub_neg_eq_add, ← map_add (inc P a), map_sub (P.J a)]
    apply congrArg (inc P a)
    calc
      v + P.J a z = v + (P.J a z + P.J a z) - P.J a z := by abel
      _ = P.J a u - P.J a z := by rw [hj]; abel

/-- Fixing both quotient components determines the real pair uniquely. -/
theorem real_pair_ext (a : X) (p q r t : B × F)
    (hbar : barClass P a p q = barClass P a r t)
    (hpartial : barClass P a p (-q) = barClass P a r (-t)) :
    p = r ∧ q = t := by
  obtain ⟨v, hv, hjv⟩ := (barClass_eq P a _ _ _ _).mp hbar
  obtain ⟨w, hw, hjw⟩ := (barClass_eq P a _ _ _ _).mp hpartial
  have ev : v = w := by
    apply Subtype.ext
    exact hv.symm.trans hw
  subst w
  have hqneg : q - t = -(q - t) := hjv.trans (hjw.symm.trans (by abel))
  have htwo : (2 : ℝ) • (q - t) = 0 := by
    calc
      _ = (q - t) + (q - t) := two_smul ℝ _
      _ = -(q - t) + (q - t) := congrArg (fun x : B × F => x + (q - t)) hqneg
      _ = 0 := neg_add_cancel _
  have hq : q = t := sub_eq_zero.mp ((smul_eq_zero.mp htwo).resolve_left two_ne_zero)
  have hzero : P.J a v = 0 := by
    apply Subtype.ext
    change inc P a (P.J a v) = 0
    rw [← hjv, hq, sub_self]
  have es := P.square a v
  rw [hzero, map_zero] at es
  have hvzero : v = 0 := neg_eq_zero.mp es.symm
  rw [hvzero, map_zero] at hv
  exact ⟨sub_eq_zero.mp hv, hq⟩

/-- Changes of representatives respecting both components of a real
splitting leave its test unchanged, already as germs. -/
theorem same_components_lifting (a : X) (R T A D : X → B × F)
    (hb : ∀ᶠ x in 𝓝 a, barClass P x (R x) (T x) = barClass P x (A x) (D x))
    (hp : ∀ᶠ x in 𝓝 a, barClass P x (R x) (-(T x)) =
      barClass P x (A x) (-(D x))) :
    LiftOnGerms P a R T ↔ LiftOnGerms P a A D := by
  have he : ∀ᶠ x in 𝓝 a, R x = A x ∧ T x = D x := by
    filter_upwards [hb, hp] with x hx hy
    exact real_pair_ext P x _ _ _ _ hx hy
  exact lift_on_germs_congr P (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

/-- The common factor 1/2 in the real-to-complex projection is applied
to the Dolbeault operator and the twisting form alike. The middle two
equations verify the projections of the normalized representative. -/
theorem normalized_components (K : Family B F X) (hK : FixedBar P H K)
    (theta : Forms P) (a : X) (b : B) :
    H.op a ((2 : ℝ)⁻¹ • b) =
      barClass P a ((2 : ℝ)⁻¹ • (K + displacement P theta) a b)
        ((2 : ℝ)⁻¹ • (K + displacement P theta) a (Complex.I • b)) ∧
    baseDifferential P a ((2 : ℝ)⁻¹ • (K + displacement P theta) a b) =
      (2 : ℝ)⁻¹ • b ∧
    baseDifferential P a ((2 : ℝ)⁻¹ • (K + displacement P theta) a (Complex.I • b)) =
      Complex.I • ((2 : ℝ)⁻¹ • b) ∧
    pairAt a ((2 : ℝ)⁻¹ • (K + displacement P theta) a b)
        (-((2 : ℝ)⁻¹ • (K + displacement P theta) a (Complex.I • b))) =
      pairAt a ((2 : ℝ)⁻¹ • K a b) (-((2 : ℝ)⁻¹ • K a (Complex.I • b))) +
        (theta a ((2 : ℝ)⁻¹ • b)).val := by
  let r : ℝ := (2 : ℝ)⁻¹
  have h := translated_components P K theta a (r • b)
  have hc := (h.1.trans (hK a (r • b))).symm
  have hd := h.2
  rw [← smul_comm r Complex.I b] at hc hd
  simp only [map_smul ((K + displacement P theta) a), map_smul (K a)] at hc hd
  have hp := H.projects a (r • b) _ _ hc.symm
  exact ⟨hc, hp.1, hp.2, hd⟩

/-- Testing the usual projected vectors is equivalent to testing the
unhalved parameterization used by the existing solution space. -/
theorem projected_lifting_iff (a : X) (L : Family B F X) :
    (∀ b : B, LiftOnGerms P a
      (sample P.f L a ((2 : ℝ)⁻¹ • b))
      (sample P.f L a (Complex.I • ((2 : ℝ)⁻¹ • b)))) ↔
    ∀ b : B, LiftOnGerms P a (sample P.f L a b)
      (sample P.f L a (Complex.I • b)) := by
  constructor
  · intro h b
    have hb := h (b + b)
    rw [half_sum_self b] at hb
    exact hb
  · intro h b
    exact h ((2 : ℝ)⁻¹ • b)

/-- Lifting formulated directly for every smooth representative of the
quotient class of the (1,0) operator. The imaginary component of a
representative is written as -T. -/
def LiftOnQuotient (a : X) (L : Family B F X) : Prop :=
  ∀ (b : B) (R T : X → B × F), RegularAt a R → RegularAt a T →
    (∀ᶠ x in 𝓝 a, barClass P x (R x) (-(T x)) =
      barClass P x (sample P.f L a b x) (-(sample P.f L a (Complex.I • b) x))) →
    LiftOnGerms P a R T

theorem tests_of_quotient (a : X) (L : Family B F X)
    (hs : ∀ b, RegularAt a (sample P.f L a b))
    (h : LiftOnQuotient P a L) :
    ∀ b, LiftOnGerms P a (sample P.f L a b)
      (sample P.f L a (Complex.I • b)) := by
  intro b
  exact h b _ _ (hs b) (hs (Complex.I • b))
    (Filter.Eventually.of_forall fun _ => rfl)

private theorem regular_difference {a : X} {R A : X → B × F}
    (hr : RegularAt a R) (ha : RegularAt a A) : RegularAt a (R - A) := by
  have he : fieldCoords a (R - A) = fieldCoords a R - fieldCoords a A := by
    funext q
    exact map_sub (chartTransport a q) _ _
  unfold RegularAt at hr ha ⊢
  rw [he]
  exact hr.sub ha

/-- In the model tangent spaces the inverse chart differential and
then the real splitting both send the zero direction to zero. -/
theorem sample_zero_direction (a : X) (L : Family B F X) :
    sample P.f L a (0 : B) = 0 := by
  funext x
  let d : B →L[ℂ] B :=
    mfderiv 𝓘(ℂ, B) 𝓘(ℂ, B)
      (fun q : B => (chartAt B (P.f a)).symm q)
      ((chartAt B (P.f a)) (P.f x))
  change L x (d (0 : B)) = (0 : B × F)
  exact (congrArg (L x) (map_zero d)).trans (map_zero (L x))

/-- Involutivity of the vertical antiholomorphic distribution in the
actual tangent bracket convention. A vertical R−iT represents the
Dolbeault lift of zero. Applying the given Dolbeault condition to
(R,−T) gives its bracket with every vertical antiholomorphic germ. -/
theorem vertical_involutive (hbar : DolbeaultCondition P H) (a : X)
    {R T : X → B × F} (hr : RegularAt a R) (ht : RegularAt a T)
    (hv : ∀ᶠ x in 𝓝 a, pairAt x (R x) (-(T x)) ∈ P.T01 x) :
    LiftOnGerms P a R T := by
  have hn : RegularAt a (-T) := by
    have h : RegularAt a ((0 : X → B × F) - T) :=
      regular_difference (regular_zero (B := B) (F := F) a) ht
    rwa [zero_sub] at h
  have rep : RepresentsBar P H a 0 R (-T) := by
    have hm : {x : X | pairAt x (R x) (-(T x)) ∈ P.T01 x} ∈ 𝓝 a := hv
    obtain ⟨O, hO, ho, ha⟩ := mem_nhds_iff.mp hm
    refine ⟨O, ho, ha, ?_⟩
    intro x hx
    have ex : ∃ v : Fiber P x,
        pairAt x (R x) (-(T x)) = vec v.val (P.J x v).val := hO hx
    obtain ⟨v, ev⟩ := ex
    obtain ⟨A, D, W, _, hw, h⟩ := H.smooth x
    rw [map_zero (baseFrame (B := B) (P.f a) (P.f x)),
      ← (h x hw 0).1, map_zero (A x), map_zero (D x)]
    apply (barClass_eq P x _ _ _ _).mpr
    refine ⟨v, ?_, ?_⟩
    · rw [sub_zero]
      exact congrArg vr ev
    · rw [sub_zero]
      exact congrArg vi ev
  have negBr (V : X → B × F) :
      tangentBracket a (-T) V = -tangentBracket a T V := by
    have h := tangent_add hn ht V
    rw [neg_add_cancel, tangent_zero] at h
    exact add_right_cancel (h.symm.trans (neg_add_cancel (tangentBracket a T V)).symm)
  apply (lift_on_germs_iff P a R T).mpr
  intro U hu
  apply (lift_test_iff P a R T U).mp
  simpa only [barBracket, liftBracket, negBr, sub_eq_add_neg, neg_neg] using
    hbar a 0 R (-T) hr hn rep U hu

private theorem change_representative (hbar : DolbeaultCondition P H) (a : X)
    {R T A D : X → B × F}
    (hr : RegularAt a R) (ht : RegularAt a T)
    (ha : RegularAt a A) (hd : RegularAt a D)
    (he : ∀ᶠ x in 𝓝 a, barClass P x (R x) (-(T x)) =
      barClass P x (A x) (-(D x)))
    (hk : LiftOnGerms P a A D) : LiftOnGerms P a R T := by
  have hR := regular_difference hr ha
  have hT := regular_difference ht hd
  have hdelta : LiftOnGerms P a (R - A) (T - D) := by
    refine vertical_involutive P H hbar a hR hT ?_
    filter_upwards [he] with x hx
    obtain ⟨v, hv, hj⟩ := (barClass_eq P x _ _ _ _).mp hx
    have hj' : -(T x - D x) = inc P x (P.J x v) := by
      rw [← hj]
      abel
    change pairAt x (R x - A x) (-(T x - D x)) ∈ P.T01 x
    rw [hv, hj']
    exact ⟨v, rfl⟩
  have hsum : LiftOnGerms P a ((R - A) + A) ((T - D) + D) := by
    apply (lift_on_germs_iff P a _ _).mpr
    intro U hu
    exact test_add P hR hT ha hd
      ((lift_on_germs_iff P a _ _).mp hdelta U hu)
      ((lift_on_germs_iff P a _ _).mp hk U hu)
  rw [sub_add_cancel, sub_add_cancel] at hsum
  exact hsum

/-- Representatives of the same quotient germ differ by a vertical
antiholomorphic germ. The only lifting hypothesis used here is the
standing condition on the prescribed Dolbeault operator. -/
theorem representative_independence (hbar : DolbeaultCondition P H) (a : X)
    {R T A D : X → B × F}
    (hr : RegularAt a R) (ht : RegularAt a T)
    (ha : RegularAt a A) (hd : RegularAt a D)
    (he : ∀ᶠ x in 𝓝 a, barClass P x (R x) (-(T x)) =
      barClass P x (A x) (-(D x))) :
    LiftOnGerms P a R T ↔ LiftOnGerms P a A D := by
  constructor
  · exact change_representative P H hbar a ha hd hr ht (he.mono fun _ h => h.symm)
  · exact change_representative P H hbar a hr ht ha hd he

/-- The prescribed representative tests suffice for every representative. -/
theorem quotient_of_germ_tests (hbar : DolbeaultCondition P H)
    (a : X) (M : Family B F X)
    (hs : ∀ b, RegularAt a (sample P.f M a b))
    (ht : ∀ b, LiftOnGerms P a (sample P.f M a b)
      (sample P.f M a (Complex.I • b))) : LiftOnQuotient P a M := by
  intro b R T hr hT he
  exact (representative_independence P H hbar a hr hT (hs b)
    (hs (Complex.I • b)) he).mpr (ht b)

/-- The exact lifting predicate used in the solution space of Lemma 6.8
is equivalent to the universal quotient representative formulation. -/
theorem liftCondition_iff_all_representatives (hbar : DolbeaultCondition P H)
    (L : Family B F X) (hs : FamilySmooth P.f L) :
    LiftCondition P L ↔ ∀ a, LiftOnQuotient P a L := by
  constructor
  · intro h a
    apply quotient_of_germ_tests P H hbar a L (hs a)
    intro b
    apply (lift_on_germs_iff P a _ _).mpr
    intro U hu
    exact (lift_test_iff P a _ _ U).mp (h a b U hu)
  · intro h a b U hu
    have ht := tests_of_quotient P a L (hs a) (h a) b
    exact (lift_test_iff P a _ _ U).mpr ((lift_on_germs_iff P a _ _).mp ht U hu)

/-- A smooth base field is given by its varying coefficients k in the
preferred holomorphic tangent frame. Both the representative of its
lift and the vertical antiholomorphic test field are arbitrary germs. -/
def LiftOnLocalSections (a : X) (L : Family B F X) : Prop :=
  ∀ k : S → B, ContDiffAt ℝ ∞ (fun q => k (back B (P.f a) q)) (center B (P.f a)) →
    ∀ (R T : X → B × F), RegularAt a R → RegularAt a T →
      (∀ᶠ x in 𝓝 a, barClass P x (R x) (-(T x)) =
        barClass P x (sample P.f L a (k (P.f x)) x)
          (-(sample P.f L a (Complex.I • k (P.f x)) x))) →
      LiftOnGerms P a R T

private theorem sum_germ_tests {ι : Type*} (a : X) (t : Finset ι)
    (A D : ι → X → B × F)
    (h : ∀ i, RegularAt a (A i) ∧ RegularAt a (D i) ∧
      LiftOnGerms P a (A i) (D i)) :
    RegularAt a (∑ i ∈ t, A i) ∧ RegularAt a (∑ i ∈ t, D i) ∧
      LiftOnGerms P a (∑ i ∈ t, A i) (∑ i ∈ t, D i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz := regular_zero (B := B) (F := F) a
    refine ⟨hz, hz, (lift_on_germs_iff P a _ _).mpr ?_⟩
    intro U _
    refine ⟨0, ?_, ?_⟩ <;> simp only [tangent_zero, map_zero, add_zero, sub_zero]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    obtain ⟨hA, hD, ht⟩ := h i
    obtain ⟨hA', hD', ht'⟩ := ih
    refine ⟨regular_add hA hA', regular_add hD hD', (lift_on_germs_iff P a _ _).mpr ?_⟩
    intro U hu
    exact test_add P hA hD hA' hD'
      ((lift_on_germs_iff P a _ _).mp ht U hu)
      ((lift_on_germs_iff P a _ _).mp ht' U hu)

/-- Base-dependent coefficients have vanishing vertical differential.
Expanding in a finite real basis therefore preserves both the bracket
test and smoothness. The imaginary direction expands with the same
real coefficients. -/
theorem localSections_iff_quotient (hbar : DolbeaultCondition P H)
    (a : X) (L : Family B F X)
    (hs : ∀ b, RegularAt a (sample P.f L a b)) :
    LiftOnLocalSections P a L ↔ LiftOnQuotient P a L := by
  classical
  constructor
  · intro h b
    exact h (fun _ => b) contDiffAt_const
  · intro h k hk R T hr ht he
    letI : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
    let n := Module.finrank ℝ B
    let e := Module.finBasis ℝ B
    let w (i : Fin n) (x : X) : ℝ := e.repr (k (P.f x)) i
    let A (i : Fin n) (x : X) := w i x • sample P.f L a (e i) x
    let D (i : Fin n) (x : X) := w i x • sample P.f L a (Complex.I • e i) x
    have tests := tests_of_quotient P a L hs h
    have hi (i : Fin n) : RegularAt a (A i) ∧ RegularAt a (D i) ∧
        LiftOnGerms P a (A i) (D i) := by
      have hw : BasicAt P a (w i) := by
        refine basic_pullback P (a := a) (k := fun s => e.repr (k s) i) ?_
        let c : B →L[ℝ] ℝ := ⟨e.coord i, (e.coord i).continuous_of_finiteDimensional⟩
        have hc : ContDiffAt ℝ ∞ c (k (back B (P.f a) (center B (P.f a)))) :=
          c.contDiff.contDiffAt
        exact hc.comp (center B (P.f a)) hk
      refine ⟨regular_weight P hw (hs (e i)),
        regular_weight P hw (hs (Complex.I • e i)), (lift_on_germs_iff P a _ _).mpr ?_⟩
      intro U hu
      exact test_weight P hw (hs (e i)) (hs (Complex.I • e i))
        ((lift_on_germs_iff P a _ _).mp (tests (e i)) U hu)
    obtain ⟨hA, hD, hL⟩ := sum_germ_tests P a Finset.univ A D hi
    refine (representative_independence P H hbar a hr ht hA hD ?_).mpr hL
    filter_upwards [he] with x hx
    refine hx.trans ?_
    let v := k (P.f x)
    let l : B →ₗ[ℝ] (B × F) :=
      (L x).comp ((baseFrame (B := B) (P.f a) (P.f x)).restrictScalars ℝ)
    have hA' : (∑ i, A i) x = sample P.f L a (k (P.f x)) x := by
      rw [Finset.sum_apply]
      change (∑ i, e.repr v i • l (e i)) = l v
      calc
        _ = l (∑ i, e.repr v i • e i) := by
          rw [map_sum]
          simp only [map_smul]
        _ = l v := congrArg l (e.sum_repr v)
    have hD' : (∑ i, D i) x = sample P.f L a (Complex.I • k (P.f x)) x := by
      rw [Finset.sum_apply]
      change (∑ i, e.repr v i • l (Complex.I • e i)) = l (Complex.I • v)
      calc
        _ = l (Complex.I • (∑ i, e.repr v i • e i)) := by
          rw [Finset.smul_sum, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [← smul_comm (e.repr v i) Complex.I (e i),
            map_smul l (e.repr v i) (Complex.I • e i)]
        _ = l (Complex.I • v) := by rw [e.sum_repr v]
    rw [hA', hD']

end

end ComplexFiberBundle.Geometry.Twisting.TwistedLifts.LiftConstruction
