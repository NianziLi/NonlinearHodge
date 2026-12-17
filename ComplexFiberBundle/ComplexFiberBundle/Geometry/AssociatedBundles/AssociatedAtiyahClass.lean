import ComplexFiberBundle.Geometry.AssociatedBundles.AtiyahDolbeaultComparison

noncomputable section
open Filter
open scoped Manifold Topology ContDiff
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.AssociatedHiggs
open NonlinearHodge.PaperGeometry.FlatCharts
open NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry
open NzLean.ComplexGeometry.AssociatedBundle (HolomorphicAction coeff01)
open NzLean.HolomorphicConnections.AssociatedLiftChartChange (td td_comp td_pair)
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
namespace NzLean.ComplexGeometry.Theorem237
universe u
variable {R S G Y : ComplexManifold.{u}}
variable [Group G.carrier]
variable {V W : Type u} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {P : PrincipalGeometry R S G} {A : Coefficients G V} {B : Coefficients G W}
variable [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
variable {F H : MixedTable S V}
variable {O : PointCover S}

/- For T = id this affine law is the principal connection transformation.
   For T = τ it follows from the tangent differential of the associated
   product transition, proved above. -/

structure LocalForm (P : PrincipalGeometry R S G) (A : Coefficients G V)
    (T : G.model →ₗ[ℂ] V) where
  form : Raw S V
  regular : ∀ s, Regular P form s
  law : ∀ k l s, s ∈ (baseCover P).U k → s ∈ (baseCover P).U l → ∀ v,
    form l s v = A.move (transG P k l s) (form k s v) - T (flatLift P k l s v)

section Comparison

variable {T : G.model →ₗ[ℂ] V}

def potential (D : LocalForm P A T) (i : S.carrier) : Raw S V :=
  D.form - post (-T) (flatLift P i)

omit [IsScalarTower ℝ ℂ S.model] in
theorem potential_difference (D : LocalForm P A T) (i j : S.carrier) :
    potential D j - potential D i = post T (flatLift P j - flatLift P i) := by
  unfold potential
  simp only [post_neg,post_sub]
  abel

theorem potential_represents (h : Intertwines (adCoeff P) A T)
    (D : LocalForm P A T) (i s : S.carrier) (hi : s ∈ (baseCover P).U i) :
    Smooth P A (potential D i) s ∧ Equal11 P s (dbar (potential D i)) (dbar D.form) := by
  let a := post (-T) (flatLift P i)
  have nh : ∀ᶠ t in 𝓝 s, RawHol P a t := by
    filter_upwards [((baseCover P).op i).mem_nhds hi] with t ht
    exact rawHol_post (-T) (flat_hol P i t ht)
  have dr := D.regular s
  have ar := regular_hol nh
  refine ⟨⟨?_,regular_sub dr ar⟩,?_⟩
  · intro k l hk hl v
    change D.form l s v - -(T (flatLift P i l s v)) =
      A.move (transG P k l s) (D.form k s v - -(T (flatLift P i k s v)))
    rw [D.law k l s hk hl v,flat_change P i k l s hi hk hl v,map_add,
      h (transG P k l s) (flatLift P i k s v),map_sub,map_neg]
    abel
  · have q := equal11_trans (dbar_sub dr ar)
      (equal11_sub (equal11_refl P s (dbar D.form)) (dbar_hol nh.self_of_nhds))
    rw [sub_zero] at q
    exact q

/-- The local potentials prove that the mixed curvature defines a
    global closed coefficient-valued (1,1)-form. -/
def mixedPrimitives (h : Intertwines (adCoeff P) A T) (D : LocalForm P A T) :
    Primitives P A (dbar D.form) where
  O := baseCover P
  b := potential D
  regular i s hi := (potential_represents h D i s hi).1
  represents i s hi := (potential_represents h D i s hi).2

def mixedClass (h : Intertwines (adCoeff P) A T) (D : LocalForm P A T) :
    Dolbeault11 P A := class11 (globalOf (mixedPrimitives h D))

/-- The differences of the potentials are T applied to σⱼ − σᵢ.
    The comparison sends this cocycle to the negative curvature. -/
theorem local_comparison (h : Intertwines (adCoeff P) A T) (D : LocalForm P A T) :
    IsDolbeaultImage P A (sendH1 P T h (atiyahClass P))
      (negative11 P A (mixedClass h D)) := by
  refine ⟨-dbar D.form,negPrimitives (mixedPrimitives h D),?_,?_⟩
  · change cechClass (primitiveCocycle (negPrimitives (mixedPrimitives h D))) =
      cechClass (sendCech T h (atiyahCocycle P))
    refine cechClass_congr (primitiveCocycle (negPrimitives (mixedPrimitives h D)))
      (sendCech T h (atiyahCocycle P)) rfl ?_
    intro i j
    change -potential D i - -potential D j = post T (flatLift P j - flatLift P i)
    rw [← potential_difference D i j]
    abel
  · rfl

/-- The difference of two connections is a global primitive for the
    difference of their mixed curvatures. -/
theorem mixedClass_independent (h : Intertwines (adCoeff P) A T)
    (D E : LocalForm P A T) : mixedClass h D = mixedClass h E := by
  suffices e : GlobalBoundary P A (dbar D.form) (dbar E.form) from
    (class11_eq_iff (globalOf (mixedPrimitives h D))
      (globalOf (mixedPrimitives h E))).mpr e
  refine ⟨D.form - E.form,?_,fun s => dbar_sub (D.regular s) (E.regular s)⟩
  intro s
  refine ⟨?_,regular_sub (D.regular s) (E.regular s)⟩
  intro k l hk hl v
  change D.form l s v - E.form l s v =
    A.move (transG P k l s) (D.form k s v - E.form k s v)
  rw [D.law k l s hk hl v,E.law k l s hk hl v,map_sub]
  abel

abbrev PrincipalComplexForm (P : PrincipalGeometry R S G) :=
  LocalForm P (adCoeff P) (LinearMap.id : G.model →ₗ[ℂ] G.model)

/-- Existence follows by correcting the flat holomorphic splittings
    with the smooth zero-cochain of the principal Atiyah cocycle. -/
theorem principal_exists (P : PrincipalGeometry R S G) :
    Nonempty (PrincipalComplexForm P) := by
  obtain ⟨b,hb,e⟩ := cech_solve (atiyahCocycle P)
  let m : S.carrier → Raw S G.model := fun i => -b i - flatLift P i
  let a : Raw S G.model := fun k s => m s k s
  have reg (i s : S.carrier) (hi : s ∈ (baseCover P).U i) : Regular P (m i) s := by
    have nh : ∀ᶠ t in 𝓝 s, RawHol P (flatLift P i) t := by
      filter_upwards [((baseCover P).op i).mem_nhds hi] with t ht
      exact flat_hol P i t ht
    exact regular_sub (smooth_neg (hb i s hi)).2 (regular_hol nh)
  have germ (s : S.carrier) : ∀ᶠ t in 𝓝 s, Same P t a (m s) := by
    filter_upwards [((baseCover P).op s).mem_nhds ((baseCover P).center s)] with t ht
    intro k hk v
    have q := e t s t ((baseCover P).center t) ht k hk v
    change b t k t v - b s k t v = flatLift P s k t v - flatLift P t k t v at q
    change -b t k t v - flatLift P t k t v = -b s k t v - flatLift P s k t v
    rw [sub_eq_iff_eq_add.mp q]
    abel
  refine ⟨⟨a,fun s => regular_germ (germ s) (reg s s ((baseCover P).center s)),?_⟩⟩
  intro k l s hk hl v
  change -b s l s v - flatLift P s l s v =
    (adCoeff P).move (transG P k l s) (-b s k s v - flatLift P s k s v) -
      flatLift P k l s v
  rw [(hb s s ((baseCover P).center s)).1 k l hk hl v,
    flat_change P s k l s ((baseCover P).center s) hk hl v,map_sub,map_neg]
  abel

/-- The principal case of Atiyah's Proposition 4 with this paper's
    Čech–Dolbeault sign convention. -/
theorem principal_atiyah (D : PrincipalComplexForm P) :
    IsDolbeaultImage P (adCoeff P) (atiyahClass P)
      (negative11 P (adCoeff P) (mixedClass (compatible_id (adCoeff P)) D)) := by
  have e := local_comparison (compatible_id (adCoeff P)) D
  have hi : sendH1 P (LinearMap.id : G.model →ₗ[ℂ] G.model)
      (compatible_id (adCoeff P)) (atiyahClass P) = atiyahClass P := by
    change cechClass (sendCech (LinearMap.id : G.model →ₗ[ℂ] G.model)
      (compatible_id (adCoeff P)) (atiyahCocycle P)) = cechClass (atiyahCocycle P)
    refine cechClass_congr
      (sendCech (LinearMap.id : G.model →ₗ[ℂ] G.model)
        (compatible_id (adCoeff P)) (atiyahCocycle P)) (atiyahCocycle P) rfl ?_
    intro i j
    funext k s
    apply LinearMap.ext
    intro v
    rfl
  rw [hi] at e
  exact e

def inducedForm (h : Intertwines (adCoeff P) A T) (D : PrincipalComplexForm P) :
    LocalForm P A T where
  form := post T D.form
  regular s := regular_post T (D.regular s)
  law k l s hk hl v := by
    change T (D.form l s v) = A.move (transG P k l s) (T (D.form k s v)) -
      T (flatLift P k l s v)
    rw [D.law k l s hk hl v,map_sub,h (transG P k l s) (D.form k s v)]
    rfl

/-- In holomorphic principal frames the antiholomorphic coefficient
    vanishes. The mixed curvature correspondence follows by commuting
    the infinitesimal action with the Wirtinger differential. -/
theorem induced_mixedClass (h : Intertwines (adCoeff P) A T) (D : PrincipalComplexForm P) :
    mixedClass h (inducedForm h D) =
      send11 P T h (mixedClass (compatible_id (adCoeff P)) D) := by
  change class11 (globalOf (mixedPrimitives h (inducedForm h D))) =
    class11 (sendRepresentative T h
      (globalOf (mixedPrimitives (compatible_id (adCoeff P)) D)))
  apply congrArg (fun a : GlobalMixed P A => class11 a)
  apply Subtype.ext
  exact dbar_post T D.form

theorem comparison_through_principal (h : Intertwines (adCoeff P) A T)
    (D : LocalForm P A T) (E : PrincipalComplexForm P) :
    mixedClass h D = send11 P T h (mixedClass (compatible_id (adCoeff P)) E) :=
  (mixedClass_independent h D (inducedForm h E)).trans (induced_mixedClass h E)

end Comparison

/- A pure horizontal lift is a complex-linear right inverse of the
   tangent projection. Relative holomorphicity says its vertical part
   is a holomorphic vector field for each fixed base vector. -/

structure PureLift (S Y : ComplexManifold.{u}) where
  lift : Y.carrier → S.model →ₗ[ℂ] (S.model × Y.model)
  split : ∀ y v, (lift y v).1 = v
  relative : ∀ v, (fun y => (lift y v).2) ∈ holoFields Y

def liftCoeff (a : PureLift S Y) : S.model →ₗ[ℂ] HField Y where
  toFun v := ⟨fun y => (a.lift y v).2,a.relative v⟩
  map_add' v w := by
    apply Subtype.ext
    funext y
    exact congrArg Prod.snd (map_add (a.lift y) v w)
  map_smul' c v := by
    apply Subtype.ext
    funext y
    exact congrArg Prod.snd (map_smul (a.lift y) c v)

def graphLift (a : S.model →ₗ[ℂ] HField Y) : PureLift S Y where
  lift y := {
    toFun := fun v => (v,(a v).val y)
    map_add' := by
      intro v w
      apply Prod.ext
      · rfl
      · exact congrArg (fun z : HField Y => z.val y) (map_add a v w)
    map_smul' := by
      intro c v
      apply Prod.ext
      · rfl
      · exact congrArg (fun z : HField Y => z.val y) (map_smul a c v) }
  split _ _ := rfl
  relative v := (a v).property

omit [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model] in
theorem pureLift_ext (a b : PureLift S Y) (e : a.lift = b.lift) : a = b := by
  cases a
  cases b
  cases e
  rfl

omit [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model] in
theorem graph_liftCoeff (a : PureLift S Y) : graphLift (liftCoeff a) = a := by
  apply pureLift_ext
  funext y
  apply LinearMap.ext
  intro v
  apply Prod.ext
  · exact (a.split y v).symm
  · rfl

omit [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model] in
theorem liftCoeff_graph (a : S.model →ₗ[ℂ] HField Y) : liftCoeff (graphLift a) = a := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  funext y
  rfl

section Associated

variable [MulAction G.carrier Y.carrier]
  [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]

/-- Relatively holomorphic pure connections on P ×_G Y. The overlap
    condition is the differential of the actual associated transition.
    Smoothness is tested on the total product. -/
structure RelativeConnection (P : PrincipalGeometry R S G) (Y : ComplexManifold.{u})
    [MulAction G.carrier Y.carrier] [NormedSpace ℝ Y.model] where
  horizontal : S.carrier → S.carrier → PureLift S Y
  smooth : ∀ k s, s ∈ (baseCover P).U k → ∀ (p : S.model → S.carrier) x,
    p x = s → Plot S p x → ∀ v,
    JointSmooth S Y (fun z y => ((horizontal k (p z)).lift y
      (td 𝓘(ℂ,S.model) (modelI S) p z v)).2) x
  change : ∀ k l s, s ∈ (baseCover P).U k → s ∈ (baseCover P).U l →
    ∀ (v : S.model) (y : Y.carrier),
    ((horizontal l s).lift (transG P k l s • y) v).2 =
      td ((modelI S).prod (modelI Y)) (modelI Y)
        (fun q : S.carrier × Y.carrier => transG P k l q.1 • q.2)
        (s,y) ((horizontal k s).lift y v)

def gamma (D : RelativeConnection P Y) : Raw S (HField Y) :=
  fun k s => liftCoeff (D.horizontal k s)

theorem gamma_regular (d : FiniteDimensional ℂ (HField Y))
    (D : RelativeConnection P Y) (s : S.carrier) : Regular P (gamma D) s := by
  intro k hk p x e hp v
  exact (jointSmooth_iff (S := S) d (pulled (gamma D) k p v) x).mp
    (D.smooth k s hk p x e hp v)

omit [IsScalarTower ℝ ℂ S.model] [IsScalarTower ℝ ℂ Y.model] in
theorem gamma_change (h : HolomorphicAction G Y) (D : RelativeConnection P Y)
    (k l s : S.carrier) (hk : s ∈ (baseCover P).U k) (hl : s ∈ (baseCover P).U l)
    (v : S.model) :
    gamma D l s v = (fieldCoeff h).move (transG P k l s) (gamma D k s v) +
      infinitesimal h (flatLift P k l s v) := by
  apply Subtype.ext
  funext y
  let g := transG P k l s
  let z := g⁻¹ • y
  have ez : transG P k l s • z = y := by
    change g • (g⁻¹ • y) = y
    rw [← mul_smul,mul_inv_cancel,one_smul]
  have ep : (D.horizontal k s).lift z v = (v,(gamma D k s v).val z) :=
    Prod.ext ((D.horizontal k s).split z v) rfl
  have e := D.change k l s hk hl v z
  rw [ep,action_differential P h (transG_hol P k l s hk hl) v z
    ((gamma D k s v).val z),ez] at e
  exact e

def associatedForm (h : HolomorphicAction G Y) (d : FiniteDimensional ℂ (HField Y))
    (D : RelativeConnection P Y) : LocalForm P (fieldCoeff h) (tauMap h) where
  form := gamma D
  regular := gamma_regular d D
  law k l s hk hl v := by
    change gamma D l s v = (fieldCoeff h).move (transG P k l s) (gamma D k s v) -
      -(infinitesimal h (flatLift P k l s v))
    rw [sub_neg_eq_add]
    exact gamma_change h D k l s hk hl v

/-- Conversely, the affine transformation law gives compatible
    horizontal graphs in all associated product charts. -/
def associatedLift (h : HolomorphicAction G Y) (d : FiniteDimensional ℂ (HField Y))
    (a : LocalForm P (fieldCoeff h) (tauMap h)) : RelativeConnection P Y where
  horizontal k s := graphLift (a.form k s)
  smooth k s hk p x e hp v :=
    (jointSmooth_iff (S := S) d (pulled a.form k p v) x).mpr
      (a.regular s k hk p x e hp v)
  change k l s hk hl v y := by
    let g := transG P k l s
    have q := a.law k l s hk hl v
    change a.form l s v = (fieldCoeff h).move g (a.form k s v) -
      -(infinitesimal h (flatLift P k l s v)) at q
    rw [sub_neg_eq_add] at q
    have u := (field_move_iff h g (a.form k s v)
      ((fieldCoeff h).move g (a.form k s v))).mp rfl y
    change (a.form l s v).val (transG P k l s • y) =
      td ((modelI S).prod (modelI Y)) (modelI Y)
        (fun z : S.carrier × Y.carrier => transG P k l z.1 • z.2)
        (s,y) (v,(a.form k s v).val y)
    rw [action_differential P h (transG_hol P k l s hk hl),q]
    exact congrArg (fun w : Y.model => w +
      (infinitesimal h (flatLift P k l s v)).val (g • y)) u

omit [IsScalarTower ℝ ℂ S.model] [IsScalarTower ℝ ℂ Y.model] in
theorem relativeConnection_ext (a b : RelativeConnection P Y)
    (e : a.horizontal = b.horizontal) : a = b := by
  cases a
  cases b
  cases e
  rfl

omit [IsScalarTower ℝ ℂ S.model] in
theorem localForm_ext {T : G.model →ₗ[ℂ] V} (a b : LocalForm P A T)
    (e : a.form = b.form) : a = b := by
  cases a
  cases b
  cases e
  rfl

/-- The coefficient description includes every relatively holomorphic
    pure connection, including those which do not lift to P. -/
def associatedConnectionEquiv (P : PrincipalGeometry R S G) (h : HolomorphicAction G Y)
    (d : FiniteDimensional ℂ (HField Y)) :
    RelativeConnection P Y ≃ LocalForm P (fieldCoeff h) (tauMap h) where
  toFun := associatedForm h d
  invFun := associatedLift h d
  left_inv a := by
    apply relativeConnection_ext
    funext k s
    exact graph_liftCoeff (a.horizontal k s)
  right_inv a := by
    apply localForm_ext
    funext k s
    exact liftCoeff_graph (a.form k s)

def tauH1 (P : PrincipalGeometry R S G) (h : HolomorphicAction G Y) :
    CechH1 P (adCoeff P) → CechH1 P (fieldCoeff h) :=
  sendH1 P (tauMap h) (tau_compatible P h)

def tau11 (P : PrincipalGeometry R S G) (h : HolomorphicAction G Y) :
    Dolbeault11 P (adCoeff P) → Dolbeault11 P (fieldCoeff h) :=
  send11 P (tauMap h) (tau_compatible P h)

def curvatureForm (P : PrincipalGeometry R S G) (h : HolomorphicAction G Y)
    (d : FiniteDimensional ℂ (HField Y)) (D : RelativeConnection P Y) :
    GlobalMixed P (fieldCoeff h) :=
  globalOf (mixedPrimitives (tau_compatible P h) (associatedForm h d D))

def curvatureClass (P : PrincipalGeometry R S G) (h : HolomorphicAction G Y)
    (d : FiniteDimensional ℂ (HField Y)) (D : RelativeConnection P Y) :
    Dolbeault11 P (fieldCoeff h) := class11 (curvatureForm P h d D)

/-- Vertical component of the lift in a local holomorphic fiber coordinate. -/
def localGamma (D : RelativeConnection P Y) (k : S.carrier) (p : S.model → S.carrier)
    (v : S.model) (y : Y.carrier) (f : Y.carrier → Y.model)
    (L : Y.model →ₗ[ℂ] ℂ) (z : S.model) : ℂ :=
  L (td (modelI Y) 𝓘(ℂ,Y.model) f y
    (((D.horizontal k (p z)).lift y (td 𝓘(ℂ,S.model) (modelI S) p z v)).2))

/-- The paper's local mixed-curvature expression on (v,w̄), written
    using the real differential of the horizontal coefficient. -/
theorem curvature_coordinate (h : HolomorphicAction G Y)
    (d : FiniteDimensional ℂ (HField Y)) (D : RelativeConnection P Y)
    (k : S.carrier) (p : S.model → S.carrier) (x v w : S.model)
    (y : Y.carrier) (f : Y.carrier → Y.model) (L : Y.model →ₗ[ℂ] ℂ) :
    (curvatureForm P h d D).val k p x v w (probe Y f y L) =
      -((fderiv ℝ (localGamma D k p v y f L) x w +
        Complex.I * fderiv ℝ (localGamma D k p v y f L) x (Complex.I • w)) / 2) := by
  change antiPart (fderiv ℝ (localGamma D k p v y f L) x w)
    (fderiv ℝ (localGamma D k p v y f L) x (Complex.I • w)) = _
  exact antiPart_formula _ _

/-- Connection independence on the base, by the global difference form. -/
theorem curvatureClass_independent (h : HolomorphicAction G Y)
    (d : FiniteDimensional ℂ (HField Y)) (D E : RelativeConnection P Y) :
    curvatureClass P h d D = curvatureClass P h d E :=
  mixedClass_independent (tau_compatible P h) (associatedForm h d D) (associatedForm h d E)

/-- The principal complex connection induces a relatively holomorphic
    pure connection by the associated horizontal graph. -/
def inducedConnection (h : HolomorphicAction G Y)
    (d : FiniteDimensional ℂ (HField Y)) (E : PrincipalComplexForm P) :
    RelativeConnection P Y :=
  associatedLift h d (inducedForm (tau_compatible P h) E)

/-- The (1,1) specialization of the curvature correspondence on classes. -/
theorem induced_curvature (h : HolomorphicAction G Y)
    (d : FiniteDimensional ℂ (HField Y)) (E : PrincipalComplexForm P) :
    curvatureClass P h d (inducedConnection h d E) =
      tau11 P h (mixedClass (compatible_id (adCoeff P)) E) := by
  have e : associatedForm h d (inducedConnection h d E) =
      inducedForm (tau_compatible P h) E :=
    (associatedConnectionEquiv P h d).apply_symm_apply (inducedForm (tau_compatible P h) E)
  change mixedClass (tau_compatible P h)
      (associatedForm h d (inducedConnection h d E)) = _
  rw [e]
  exact induced_mixedClass (tau_compatible P h) E

/-- The principal-connection calculation in Theorem 2.37 holds for
    every choice of the auxiliary principal complex connection. -/
theorem principal_calculation (h : HolomorphicAction G Y)
    (d : FiniteDimensional ℂ (HField Y)) (D : RelativeConnection P Y)
    (E : PrincipalComplexForm P) :
    IsDolbeaultImage P (adCoeff P) (atiyahClass P)
      (negative11 P (adCoeff P) (mixedClass (compatible_id (adCoeff P)) E)) ∧
    curvatureClass P h d D = negative11 P (fieldCoeff h)
      (tau11 P h (negative11 P (adCoeff P)
        (mixedClass (compatible_id (adCoeff P)) E))) := by
  refine ⟨principal_atiyah E,?_⟩
  unfold tau11
  rw [send11_negative,negative_twice]
  exact (curvatureClass_independent h d D (inducedConnection h d E)).trans
    (induced_curvature h d E)

theorem tau_atiyah_exists (P : PrincipalGeometry R S G) (h : HolomorphicAction G Y)
    (d : FiniteDimensional ℂ (HField Y)) (D : RelativeConnection P Y) :
    ∃ z, IsDolbeaultImage P (fieldCoeff h) (tauH1 P h (atiyahClass P)) z :=
  ⟨negative11 P (fieldCoeff h) (curvatureClass P h d D),
    local_comparison (tau_compatible P h) (associatedForm h d D)⟩

/-- Theorem 2.37 of arXiv:2602.13838v3. The first equality applies
    the Dolbeault comparison to A(P) and then τ. The second records
    the same equality with τ applied on Čech cohomology first.
    The last two clauses give the representative-independent formulation.
    The proof constructs its auxiliary principal complex connection. -/
theorem associatedCurvatureClass_eq_neg_tau_atiyah
    (P : PrincipalGeometry R S G) (Y : ComplexManifold.{u})
    [MulAction G.carrier Y.carrier]
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    (h : HolomorphicAction G Y) (finite : FiniteDimensional ℂ (HField Y))
    (D : RelativeConnection P Y) :
    curvatureClass P h finite D = negative11 P (fieldCoeff h)
      (tau11 P h (dolbeault P (adCoeff P) (atiyahClass P))) ∧
    curvatureClass P h finite D = negative11 P (fieldCoeff h)
      (dolbeault P (fieldCoeff h) (tauH1 P h (atiyahClass P))) ∧
    (∀ z : Dolbeault11 P (fieldCoeff h),
      IsDolbeaultImage P (fieldCoeff h) (tauH1 P h (atiyahClass P)) z ↔
        curvatureClass P h finite D = negative11 P (fieldCoeff h) z) ∧
    (∀ z : Dolbeault11 P (adCoeff P),
      IsDolbeaultImage P (adCoeff P) (atiyahClass P) z →
      curvatureClass P h finite D = negative11 P (fieldCoeff h) (tau11 P h z)) := by
  obtain ⟨E⟩ := principal_exists P
  have pc := principal_calculation h finite D E
  have main : curvatureClass P h finite D = negative11 P (fieldCoeff h)
      (tau11 P h (dolbeault P (adCoeff P) (atiyahClass P))) := by
    rw [image_unique (dolbeault_spec P (adCoeff P) (atiyahClass P)) pc.1]
    exact pc.2
  have natural : dolbeault P (fieldCoeff h) (tauH1 P h (atiyahClass P)) =
      tau11 P h (dolbeault P (adCoeff P) (atiyahClass P)) :=
    dolbeault_natural P (tauMap h) (tau_compatible P h) (atiyahClass P)
  have e : IsDolbeaultImage P (fieldCoeff h) (tauH1 P h (atiyahClass P))
      (negative11 P (fieldCoeff h) (curvatureClass P h finite D)) := by
    rw [main,negative_twice,← natural]
    exact dolbeault_spec P (fieldCoeff h) (tauH1 P h (atiyahClass P))
  have value (z : Dolbeault11 P (fieldCoeff h))
      (hz : IsDolbeaultImage P (fieldCoeff h) (tauH1 P h (atiyahClass P)) z) :
      curvatureClass P h finite D = negative11 P (fieldCoeff h) z := by
    rw [image_unique hz e,negative_twice]
  refine ⟨main,?_,?_,?_⟩
  · rw [natural]
    exact main
  · intro z
    refine ⟨value z,?_⟩
    intro hz
    rw [hz,negative_twice] at e
    exact e
  · intro z hz
    exact value _ (image_post (tauMap h) (tau_compatible P h) hz)

end Associated

end NzLean.ComplexGeometry.Theorem237

end
