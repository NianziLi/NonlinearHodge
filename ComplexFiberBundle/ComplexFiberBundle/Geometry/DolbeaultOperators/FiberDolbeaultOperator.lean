import ComplexFiberBundle.Geometry.DolbeaultOperators.DolbeaultSplittingEquivalence

/-!
Li–Sheng, arXiv:2602.13838v3, Definition 2.3 (def:dbar_operator,
eq:quot_exact_seq). The antiholomorphic base tangent is pulled back along
f. The middle bundle is the complexified tangent modulo the actual
vertical antiholomorphic subspace. Restriction means taking the inverse
image of the antiholomorphic base tangent under the quotient differential.

The operator type below supplies the operator side of Proposition 2.6.
The geometric construction of the moduli spaces and the nonabelian Hodge
comparison for arbitrary curve families in Theorem 1.16 (= 6.32) remain
separate problems.
-/

namespace NzLean.Foundations.Definition23

noncomputable section

open Filter
open NzLean.DifferentialGeometry.Bundle214
open NzLean.Foundations.Proposition26
open scoped Manifold ContDiff Topology

universe v

variable {B V : Type v}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (B × V) X]
  {S : Type*} [TopologicalSpace S] [ChartedSpace B S]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace V Y]
  {f : X → S}
  (G : ComplexFiberBundle (B := B) (V := V) (Y := Y) f)

/-- The inverse image of the antiholomorphic base tangent under q. -/
def restrictedQuotient (x : X) : Submodule ℂ (QuotientAt G x) :=
  (Base01 B).comap (quotientDifferential G x)

/-- The projection in the restricted short exact sequence. -/
def restrictedProjection (x : X) :
    restrictedQuotient G x →ₗ[ℂ] Base01 B :=
  ((quotientDifferential G x).comp (restrictedQuotient G x).subtype).codRestrict
    (Base01 B) (fun w => w.property)

/-- Definition 2.3 in its smooth restricted-splitting formulation.
The smoothness condition is the adapted-coordinate test on quotient
representatives of Proposition 2.6. -/
structure DolbeaultOperator where
  sectionMap : (x : X) → Base01 B →ₗ[ℂ] restrictedQuotient G x
  rightInverse : ∀ x, (restrictedProjection G x).comp (sectionMap x) = LinearMap.id
  smooth : SmoothOperator G
    (fun x => (restrictedQuotient G x).subtype.comp (sectionMap x))

/-- The morphism with values in the unrestricted quotient, as displayed
in the first sentence of Definition 2.3. -/
def bundleMap (D : DolbeaultOperator G) : OperatorMaps G :=
  fun x => (restrictedQuotient G x).subtype.comp (D.sectionMap x)

theorem bundleMap_law (D : DolbeaultOperator G) :
    OperatorLaw G (bundleMap G D) := by
  refine ⟨?_, D.smooth⟩
  intro x u
  have h : restrictedProjection G x (D.sectionMap x u) = u :=
    DFunLike.congr_fun (D.rightInverse x) u
  exact congrArg (fun b : Base01 B => b.val) h

/-- The composite is the inclusion of the antiholomorphic subspace.
In particular its image is precisely that subspace. -/
theorem projection_laws (D : DolbeaultOperator G) (x : X) :
    (quotientDifferential G x).comp (bundleMap G D x) = (Base01 B).subtype ∧
    LinearMap.range ((quotientDifferential G x).comp (bundleMap G D x)) = Base01 B ∧
    Function.Surjective (restrictedProjection G x) := by
  have he : (quotientDifferential G x).comp (bundleMap G D x) =
      (Base01 B).subtype := by
    apply LinearMap.ext
    intro u
    exact (bundleMap_law G D).section_eq x u
  refine ⟨he, ?_, fun u => ⟨D.sectionMap x u, DFunLike.congr_fun (D.rightInverse x) u⟩⟩
  rw [he]
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    exact u.property
  · intro b hb
    exact ⟨⟨b, hb⟩, rfl⟩

/-- The section equation of Proposition 2.6 supplies the required
codomain restriction without an additional hypothesis. -/
def restrictOperator (D : Dbar G) : DolbeaultOperator G where
  sectionMap x := (D.val x).codRestrict (restrictedQuotient G x) (by
    intro u
    change quotientDifferential G x (D.val x u) ∈ Base01 B
    rw [D.property.section_eq]
    exact u.property)
  rightInverse x := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    exact D.property.section_eq x u
  smooth := by
    intro c
    obtain ⟨L, hL, h⟩ := D.property.smooth c
    exact ⟨L, hL, fun x hx u z hz => h x hx u z hz⟩

private theorem section_ext {D E : DolbeaultOperator G}
    (h : D.sectionMap = E.sectionMap) : D = E := by
  cases D with
  | mk d hd sd =>
    cases E with
    | mk e he se =>
      change d = e at h
      subst e
      rfl

/-- The two formulations of Definition 2.3 are mutually inverse.
The right side is the existing geometric type in Proposition 2.6. -/
def operatorEquiv : DolbeaultOperator G ≃ Dbar G where
  toFun D := ⟨bundleMap G D, bundleMap_law G D⟩
  invFun := restrictOperator G
  left_inv D := by
    apply section_ext G
    funext x
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    rfl
  right_inv D := by
    apply Subtype.ext
    funext x
    apply LinearMap.ext
    intro u
    rfl

/-- The first arrow of eq:quot_exact_seq sends a vertical (1,0)
vector to its class modulo the vertical (0,1) tangent. -/
def verticalInclusion (x : X) :
    reflected (vertical01 G x) →ₗ[ℂ] QuotientAt G x :=
  (vertical01 G x).mkQ.comp (reflected (vertical01 G x)).subtype

theorem differential_factorization (x : X) :
    (quotientDifferential G x).comp (vertical01 G x).mkQ = differential G x := by
  apply LinearMap.ext
  intro z
  rfl

private theorem imaginary_I {E : Type*} [AddCommGroup E] [Module ℝ E]
    (z : CVec E) : vi (Complex.I • z) = vr z := by
  have h : vi (Complex.I • z) =
      (Complex.I).im • vr z + (Complex.I).re • vi z := by
    exact add_comm _ _
  simpa only [Complex.I_im, Complex.I_re, one_smul, zero_smul, add_zero] using h

/-- The two vertical graphs have zero intersection. Comparing their
real components first identifies the two parameters of the graphs. -/
private theorem imaginary_zero (x : X) (z : CVec (RealT B V x))
    (hz : z ∈ vertical01 G x) (hb : z ∈ reflected (vertical01 G x)) :
    vi z = 0 := by
  obtain ⟨k, hk⟩ : ∃ k : (proj G x).ker,
      z = vec k.val (G.J x k).val := hz
  obtain ⟨l, hl⟩ : ∃ l : (proj G x).ker,
      barV z = vec l.val (G.J x l).val := hb
  have hkr : vr z = k.val := congrArg vr hk
  have hlr : vr z = l.val := congrArg vr hl
  have hkl : k = l := Subtype.ext (hkr.symm.trans hlr)
  subst l
  have hi : vi z = -vi z := congrArg vi (hk.trans hl.symm)
  have ht : (2 : ℝ) • vi z = 0 := by
    rw [two_smul]
    exact (congrArg (fun a => a + vi z) hi).trans (neg_add_cancel _)
  exact (smul_eq_zero.mp ht).resolve_left (by norm_num)

theorem verticalInclusion_injective (x : X) :
    Function.Injective (verticalInclusion G x) := by
  intro a b h
  apply Subtype.ext
  apply sub_eq_zero.mp
  let z := a.val - b.val
  have hz : z ∈ LinearMap.ker (vertical01 G x).mkQ := by
    change (vertical01 G x).mkQ (a.val - b.val) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr h
  rw [Submodule.ker_mkQ] at hz
  have hb : z ∈ reflected (vertical01 G x) :=
    (reflected (vertical01 G x)).sub_mem a.property b.property
  have hi := imaginary_zero G x (Complex.I • z)
    ((vertical01 G x).smul_mem Complex.I hz)
    ((reflected (vertical01 G x)).smul_mem Complex.I hb)
  rw [imaginary_I] at hi
  change z = 0
  exact vec_ext hi (imaginary_zero G x z hz hb)

private theorem vertical_class_zero (x : X) (z : CVec (RealT B V x))
    (hz : z ∈ vertical01 G x) : (vertical01 G x).mkQ z = 0 := by
  change z ∈ LinearMap.ker (vertical01 G x).mkQ
  rw [Submodule.ker_mkQ]
  exact hz

private theorem differential_vertical (x : X) (z : CVec (RealT B V x))
    (hz : z ∈ reflected (vertical01 G x)) : differential G x z = 0 := by
  have h : differential G x (barV z) = 0 := by
    change quotientDifferential G x ((vertical01 G x).mkQ (barV z)) = 0
    rw [vertical_class_zero G x (barV z) hz, map_zero]
  have hr := congrArg vr h
  have hi := congrArg vi h
  change proj G x (vr z) = 0 at hr
  change proj G x (-vi z) = 0 at hi
  rw [map_neg, neg_eq_zero] at hi
  exact vec_ext hr hi

/-- The conjugate of a vertical antiholomorphic graph vector. -/
private def graph10 (x : X) (k : (proj G x).ker) :
    reflected (vertical01 G x) :=
  ⟨barV (vec k.val (G.J x k).val), by
    let z := vec k.val (G.J x k).val
    change barV (barV z) ∈ vertical01 G x
    have h : barV (barV z) = z := vec_ext rfl (neg_neg (vi z))
    rw [h]
    exact ⟨k, rfl⟩⟩

/-- A real vertical vector is half the sum of its two graph vectors.
The antiholomorphic summand vanishes on passing to the quotient. -/
private theorem real_class_in_range (x : X) (k : (proj G x).ker) :
    (vertical01 G x).mkQ (vec k.val 0) ∈ (verticalInclusion G x).range := by
  let w := vec k.val (G.J x k).val
  have hw : w ∈ vertical01 G x := ⟨k, rfl⟩
  have hs : (2 : ℂ) • vec k.val (0 : RealT B V x) = w + barV w := by
    rw [two_smul]
    apply vec_ext
    · rfl
    · change (0 : RealT B V x) + 0 = vi w + -vi w
      rw [zero_add, add_neg_cancel]
  have h2 : (2 : ℂ) • (vertical01 G x).mkQ (vec k.val 0) ∈
      (verticalInclusion G x).range := by
    rw [← map_smul, hs, map_add, vertical_class_zero G x w hw, zero_add]
    exact ⟨graph10 G x k, rfl⟩
  have h := (verticalInclusion G x).range.smul_mem ((2 : ℂ)⁻¹) h2
  rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul] at h
  exact h

/-- Exactness at the actual complex tangent quotient. -/
theorem exact_at_quotient (x : X) :
    (verticalInclusion G x).range = (quotientDifferential G x).ker := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact differential_vertical G x v.val v.property
  · intro y hy
    obtain ⟨z, rfl⟩ := (vertical01 G x).mkQ_surjective y
    change differential G x z = 0 at hy
    have hr : proj G x (vr z) = 0 := congrArg vr hy
    have hi : proj G x (vi z) = 0 := congrArg vi hy
    let w := Complex.I • vec (vi z) (0 : RealT B V x)
    have hwi : vi w = vi z := imaginary_I (vec (vi z) 0)
    have hw : differential G x w = 0 := by
      have h0 : differential G x (vec (vi z) 0) = 0 :=
        vec_ext hi (map_zero (proj G x))
      change differential G x (Complex.I • vec (vi z) 0) = 0
      rw [map_smul, h0, smul_zero]
    have hk : proj G x (vr z - vr w) = 0 := by
      have hwr : proj G x (vr w) = 0 := congrArg vr hw
      rw [map_sub, hr, hwr, sub_self]
    have hsum : vec (vr z - vr w) 0 + w = z :=
      vec_ext (sub_add_cancel (vr z) (vr w)) ((zero_add (vi w)).trans hwi)
    have hwq : (vertical01 G x).mkQ w ∈ (verticalInclusion G x).range := by
      change (vertical01 G x).mkQ (Complex.I • vec (vi z) 0) ∈ _
      rw [map_smul]
      exact (verticalInclusion G x).range.smul_mem Complex.I
        (real_class_in_range G x ⟨vi z, hi⟩)
    rw [← hsum, map_add]
    exact (verticalInclusion G x).range.add_mem
      (real_class_in_range G x ⟨vr z - vr w, hk⟩) hwq

/-- Surjectivity of q is equivalent to surjectivity of the underlying
real differential. The two real components can be lifted separately. -/
theorem quotient_surjective_iff (x : X) :
    Function.Surjective (quotientDifferential G x) ↔
      Function.Surjective (proj G x) := by
  constructor
  · intro h b
    obtain ⟨y, hy⟩ := h (vec b 0)
    obtain ⟨z, rfl⟩ := (vertical01 G x).mkQ_surjective y
    exact ⟨vr z, congrArg vr hy⟩
  · intro h u
    obtain ⟨a, ha⟩ := h (vr u)
    obtain ⟨b, hb⟩ := h (vi u)
    refine ⟨(vertical01 G x).mkQ (vec a b), ?_⟩
    change differential G x (vec a b) = u
    exact vec_ext ha hb

/-- A smooth local trivialization gives a section through the chosen
point by fixing its fiber coordinate. Differentiating the local section
identity proves surjectivity without choosing a Dolbeault operator. -/
theorem quotient_surjective (x : X) :
    Function.Surjective (quotientDifferential G x) := by
  apply (quotient_surjective_iff G x).mpr
  obtain ⟨U, e, hxU, ht⟩ := G.trivializations (f x)
  obtain ⟨hU, hsource, htarget, hover, _, hback⟩ := ht
  have hxe : x ∈ e.source := by
    rw [hsource]
    exact hxU
  let y := (e x).2
  let b := chartAt B (f x)
  let d := chartAt V y
  have hb : f x ∈ b.source := mem_chart_source B (f x)
  have hy : y ∈ d.source := mem_chart_source V y
  let a : S → B × V := fun s => (b s, d y)
  let j : B × V → X := fun w => e.symm (b.symm w.1, d.symm w.2)
  let g : S → X := j ∘ a
  let W : Set (B × V) := {w | w.1 ∈ b.target ∧ w.2 ∈ d.target ∧
    (b.symm w.1, d.symm w.2) ∈ e.target}
  have hj : ContMDiffOn 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ j W := hback (f x) y
  have hm : Set.MapsTo a (U ∩ b.source) W := by
    intro s hs
    refine ⟨b.map_source hs.2, d.map_source hy, ?_⟩
    change (b.symm (b s), d.symm (d y)) ∈ e.target
    rw [b.left_inv hs.2, d.left_inv hy, htarget]
    exact ⟨hs.1, Set.mem_univ _⟩
  have hc : MDifferentiableAt 𝓘(ℝ, B) 𝓘(ℝ, B) b (f x) := by
    rw [mdifferentiableAt_iff]
    refine ⟨b.continuousAt hb, ?_⟩
    apply DifferentiableAt.differentiableWithinAt
    change DifferentiableAt ℝ (fun w : B => b (b.symm w)) (b (f x))
    have hi : DifferentiableAt ℝ (id : B → B) (b (f x)) := differentiableAt_id
    apply hi.congr_of_eventuallyEq
    filter_upwards [b.open_target.mem_nhds (b.map_source hb)] with w hw
    exact b.right_inv hw
  have hp : MDifferentiableAt 𝓘(ℝ, B) 𝓘(ℝ, B × V)
      (fun w : B => (w, d y)) (b (f x)) := by
    rw [mdifferentiableAt_iff_differentiableAt]
    fun_prop
  have ha : MDifferentiableAt 𝓘(ℝ, B) 𝓘(ℝ, B × V) a (f x) := hp.comp (f x) hc
  have hmem : f x ∈ U ∩ b.source := ⟨hxU, hb⟩
  have hn := (hU.inter b.open_source).mem_nhds hmem
  have hg : MDifferentiableAt 𝓘(ℝ, B) 𝓘(ℝ, B × V) g (f x) := by
    have hd := (hj (a (f x)) (hm hmem)).mdifferentiableWithinAt (by simp)
    exact (hd.comp (f x) ha.mdifferentiableWithinAt hm).mdifferentiableAt hn
  have ge (s : S) (hs : s ∈ b.source) : g s = e.symm (s, y) := by
    change e.symm (b.symm (b s), d.symm (d y)) = _
    rw [b.left_inv hs, d.left_inv hy]
  have gx : g (f x) = x := by
    have eq : (f x, y) = e x := Prod.ext (hover x hxe).symm rfl
    rw [ge _ hb, eq, e.left_inv hxe]
  have hfg : f ∘ g =ᶠ[𝓝 (f x)] (id : S → S) := by
    filter_upwards [hn] with s hs
    have hsy : (s, y) ∈ e.target := by
      rw [htarget]
      exact ⟨hs.1, Set.mem_univ _⟩
    have hh := hover _ (e.map_target hsy)
    rw [e.right_inv hsy] at hh
    change f (g s) = s
    rw [ge s hs.2]
    exact hh.symm
  have hd : mfderiv 𝓘(ℝ, B) 𝓘(ℝ, B) (f ∘ g) (f x) =
      mfderiv 𝓘(ℝ, B) 𝓘(ℝ, B) (id : S → S) (f x) := by
    apply Filter.EventuallyEq.mfderiv_eq
    exact hfg
  have hf : MDifferentiableAt 𝓘(ℝ, B × V) 𝓘(ℝ, B) f (g (f x)) :=
    (G.smooth (g (f x))).mdifferentiableAt (by simp)
  have hcomp := (mfderiv_comp (f x) hf hg).symm.trans hd
  intro u
  let w : B × V := mfderiv 𝓘(ℝ, B) 𝓘(ℝ, B × V) g (f x) u
  have hw : mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B) f (g (f x)) w =
      mfderiv 𝓘(ℝ, B) 𝓘(ℝ, B) (id : S → S) (f x) u :=
    DFunLike.congr_fun hcomp u
  rw [gx, mfderiv_id] at hw
  exact ⟨w, hw⟩

/-- The fiberwise short exact sequence eq:quot_exact_seq belongs to G
itself, independently of the existence of a smooth splitting. -/
theorem quotientSequence (x : X) :
    Function.Injective (verticalInclusion G x) ∧
    (verticalInclusion G x).range = (quotientDifferential G x).ker ∧
    Function.Surjective (quotientDifferential G x) :=
  ⟨verticalInclusion_injective G x, exact_at_quotient G x, quotient_surjective G x⟩

/-- The vertical inclusion takes values in the restricted middle bundle. -/
def restrictedInclusion (x : X) :
    reflected (vertical01 G x) →ₗ[ℂ] restrictedQuotient G x :=
  (verticalInclusion G x).codRestrict (restrictedQuotient G x) (by
    intro v
    change differential G x v.val ∈ Base01 B
    rw [differential_vertical G x v.val v.property]
    exact (Base01 B).zero_mem)

theorem restrictedSequence (x : X) :
    Function.Injective (restrictedInclusion G x) ∧
    (restrictedInclusion G x).range = (restrictedProjection G x).ker ∧
    Function.Surjective (restrictedProjection G x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    apply verticalInclusion_injective G x
    exact congrArg (fun v : restrictedQuotient G x => v.val) h
  · apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      change restrictedProjection G x (restrictedInclusion G x v) = 0
      apply Subtype.ext
      exact differential_vertical G x v.val v.property
    · intro u hu
      change restrictedProjection G x u = 0 at hu
      have he : u.val ∈ (quotientDifferential G x).ker :=
        congrArg (fun w : Base01 B => w.val) hu
      rw [← exact_at_quotient G x] at he
      obtain ⟨v, hv⟩ := he
      exact ⟨v, Subtype.ext hv⟩
  · intro u
    obtain ⟨v, hv⟩ := quotient_surjective G x u.val
    have hm : v ∈ restrictedQuotient G x := by
      change quotientDifferential G x v ∈ Base01 B
      rw [hv]
      exact u.property
    refine ⟨⟨v, hm⟩, ?_⟩
    apply Subtype.ext
    exact hv

/-- The two real components of the complexified base differential in
an adapted chart. -/
def baseCoordinates (c : Coord G) (x : X) (u : CVec B) : B × B :=
  (baseD c.base (f x) (vr u), baseD c.base (f x) (vi u))

private theorem baseCoordinates_zero (c : Coord G) (x : X) :
    baseCoordinates G c x 0 = 0 := by
  change (baseD c.base (f x) 0, baseD c.base (f x) 0) = ((0 : B), (0 : B))
  rw [map_zero (baseD c.base (f x))]

/-- The vertical coordinate is i times the real fiber component minus
the imaginary fiber component, exactly as in SmoothOperator. -/
def verticalCoordinate (c : Coord G) (x : X) : CVec (RealT B V x) →+ V where
  toFun z := Complex.I • fiberD c.total x (vr z) - fiberD c.total x (vi z)
  map_zero' := by
    change Complex.I • fiberD c.total x 0 - fiberD c.total x 0 = 0
    rw [map_zero (fiberD c.total x), smul_zero, sub_zero]
  map_add' z w := by
    change Complex.I • fiberD c.total x (vr z + vr w) -
        fiberD c.total x (vi z + vi w) =
      (Complex.I • fiberD c.total x (vr z) - fiberD c.total x (vi z)) +
      (Complex.I • fiberD c.total x (vr w) - fiberD c.total x (vi w))
    rw [map_add (fiberD c.total x) (vr z) (vr w),
      map_add (fiberD c.total x) (vi z) (vi w), smul_add, add_sub_add_comm]

/-- On the chart source, the fiberwise Cauchy–Riemann equation kills
the vertical antiholomorphic subspace in this coordinate. -/
theorem verticalCoordinate_vanishes (c : Coord G) (x : X)
    (hx : x ∈ c.total.source) (z : CVec (RealT B V x))
    (hz : z ∈ vertical01 G x) : verticalCoordinate G c x z = 0 := by
  obtain ⟨k, hk⟩ : ∃ k : (proj G x).ker,
      z = vec k.val (G.J x k).val := hz
  rw [hk]
  change Complex.I • fiberD c.total x k.val - fiberD c.total x (G.J x k).val = 0
  exact sub_eq_zero.mpr (c.fiber_holomorphic x hx k).symm

/-- A quotient class has its two horizontal real components and its
vertical complex component. The next lemma removes the representative
choice on every adapted chart. -/
def quotientCoordinates (c : Coord G) (x : X) (y : QuotientAt G x) :
    (B × B) × V :=
  (baseCoordinates G c x (quotientDifferential G x y),
    verticalCoordinate G c x (Classical.choose ((vertical01 G x).mkQ_surjective y)))

theorem quotientCoordinates_mkQ (c : Coord G) (x : X)
    (hx : x ∈ c.total.source) (z : CVec (RealT B V x)) :
    quotientCoordinates G c x ((vertical01 G x).mkQ z) =
      (baseCoordinates G c x (differential G x z), verticalCoordinate G c x z) := by
  let w := Classical.choose ((vertical01 G x).mkQ_surjective ((vertical01 G x).mkQ z))
  have hw : (vertical01 G x).mkQ w = (vertical01 G x).mkQ z :=
    Classical.choose_spec ((vertical01 G x).mkQ_surjective ((vertical01 G x).mkQ z))
  apply Prod.ext
  · rfl
  · change verticalCoordinate G c x w = verticalCoordinate G c x z
    have hk : w - z ∈ LinearMap.ker (vertical01 G x).mkQ := by
      change (vertical01 G x).mkQ (w - z) = 0
      rw [map_sub, hw, sub_self]
    rw [Submodule.ker_mkQ] at hk
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact verticalCoordinate_vanishes G c x hx (w - z) hk

theorem quotientCoordinates_vertical (c : Coord G) (x : X)
    (hx : x ∈ c.total.source) (v : reflected (vertical01 G x)) :
    quotientCoordinates G c x (verticalInclusion G x v) =
      ((0 : B × B), verticalCoordinate G c x v.val) := by
  change quotientCoordinates G c x ((vertical01 G x).mkQ v.val) =
    ((0 : B × B), verticalCoordinate G c x v.val)
  rw [quotientCoordinates_mkQ G c x hx,
    differential_vertical G x v.val v.property, baseCoordinates_zero G c x]

/-- The base coordinates are bijective by regularity of the base chart. -/
theorem baseCoordinates_bijective (c : Coord G) (x : X)
    (hx : x ∈ c.total.source) : Function.Bijective (baseCoordinates G c x) := by
  have hb := c.base_regular (f x) (c.lies_over x hx)
  constructor
  · intro a b h
    have hr := congrArg Prod.fst h
    have hi := congrArg Prod.snd h
    apply vec_ext
    · apply hb.1
      exact hr
    · apply hb.1
      exact hi
  · rintro ⟨a, b⟩
    obtain ⟨u, hu⟩ := hb.2 a
    obtain ⟨w, hw⟩ := hb.2 b
    exact ⟨vec u w, Prod.ext hu hw⟩

/-- In adapted quotient coordinates the arrows of eq:quot_exact_seq
are the smooth maps v ↦ (0,v) and (b,v) ↦ b. The formulas include the
varying point of the total manifold and hold for every quotient class. -/
theorem smoothSequenceMaps (c : Coord G) :
    ∃ (i : (B × V) × V → (B × B) × V)
      (q : (B × V) × ((B × B) × V) → B × B),
      ContDiff ℝ ∞ i ∧ ContDiff ℝ ∞ q ∧
      ∀ (x : X), x ∈ c.total.source →
        (∀ v : reflected (vertical01 G x),
          quotientCoordinates G c x (verticalInclusion G x v) =
            i (c.total x, verticalCoordinate G c x v.val)) ∧
        (∀ y : QuotientAt G x,
          baseCoordinates G c x (quotientDifferential G x y) =
            q (c.total x, quotientCoordinates G c x y)) := by
  refine ⟨fun t => ((0 : B × B), t.2), fun t => t.2.1, ?_, ?_, ?_⟩
  · fun_prop
  · fun_prop
  · intro x hx
    constructor
    · intro v
      exact quotientCoordinates_vertical G c x hx v
    · intro y
      rfl

/-- The restricted middle bundle uses the real component of the
antiholomorphic base vector as its horizontal coordinate. -/
def restrictedCoordinates (c : Coord G) (x : X) (w : restrictedQuotient G x) :
    B × V :=
  ((quotientCoordinates G c x w.val).1.1, (quotientCoordinates G c x w.val).2)

theorem smoothRestrictedSequenceMaps (c : Coord G) :
    ∃ (i : (B × V) × V → B × V)
      (q : (B × V) × (B × V) → B),
      ContDiff ℝ ∞ i ∧ ContDiff ℝ ∞ q ∧
      ∀ (x : X), x ∈ c.total.source →
        (∀ v : reflected (vertical01 G x),
          restrictedCoordinates G c x (restrictedInclusion G x v) =
            i (c.total x, verticalCoordinate G c x v.val)) ∧
        (∀ w : restrictedQuotient G x,
          baseD c.base (f x) (vr (restrictedProjection G x w).val) =
            q (c.total x, restrictedCoordinates G c x w)) := by
  refine ⟨fun t => ((0 : B), t.2), fun t => t.2.1, ?_, ?_, ?_⟩
  · fun_prop
  · fun_prop
  · intro x hx
    constructor
    · intro v
      have h := congrArg (fun z : (B × B) × V => (z.1.1, z.2))
        (quotientCoordinates_vertical G c x hx v)
      exact h
    · intro w
      rfl

/-- The splitting has its prescribed horizontal components and the
smooth vertical coefficient of the existing operator law. -/
theorem smoothOperatorCoordinates (D : DolbeaultOperator G) (c : Coord G) :
    ∃ L : (B × V) × B → V,
      ContDiffOn ℝ ∞ L {w | w.1 ∈ c.total.target} ∧
      ∀ (x : X), x ∈ c.total.source → ∀ u : Base01 B,
        quotientCoordinates G c x (bundleMap G D x u) =
          (baseCoordinates G c x u.val,
            L (c.total x, baseD c.base (f x) (vr u.val))) := by
  obtain ⟨L, hL, h⟩ := (bundleMap_law G D).smooth c
  refine ⟨L, hL, ?_⟩
  intro x hx u
  apply Prod.ext
  · change baseCoordinates G c x (quotientDifferential G x (bundleMap G D x u)) =
      baseCoordinates G c x u.val
    rw [(bundleMap_law G D).section_eq]
  · exact h x hx u _
      (Classical.choose_spec ((vertical01 G x).mkQ_surjective (bundleMap G D x u))).symm

/-- For a fiberwise complex-linear section, the representative test for
smoothness is equivalent to a smooth expression for the entire restricted
splitting in each adapted chart. Its first component is the identity. -/
theorem smoothSplitting_iff
    (s : (x : X) → Base01 B →ₗ[ℂ] restrictedQuotient G x)
    (hr : ∀ x, (restrictedProjection G x).comp (s x) = LinearMap.id) :
    SmoothOperator G (fun x => (restrictedQuotient G x).subtype.comp (s x)) ↔
      ∀ c : Coord G, ∃ F : (B × V) × B → B × V,
        ContDiffOn ℝ ∞ F {w | w.1 ∈ c.total.target} ∧
        (∀ w, (F w).1 = w.2) ∧
        ∀ (x : X), x ∈ c.total.source → ∀ u : Base01 B,
          restrictedCoordinates G c x (s x u) =
            F (c.total x, baseD c.base (f x) (vr u.val)) := by
  constructor
  · intro hs c
    let D : DolbeaultOperator G := ⟨s, hr, hs⟩
    obtain ⟨L, hL, he⟩ := smoothOperatorCoordinates G D c
    refine ⟨fun w => (w.2, L w), ?_, fun w => rfl, ?_⟩
    · fun_prop
    · intro x hx u
      have h := congrArg (fun z : (B × B) × V => (z.1.1, z.2)) (he x hx u)
      exact h
  · intro hs c
    obtain ⟨F, hF, _, he⟩ := hs c
    refine ⟨fun w => (F w).2, ?_, ?_⟩
    · fun_prop
    · intro x hx u z hz
      have h := congrArg Prod.snd (he x hx u)
      change (quotientCoordinates G c x (s x u).val).2 =
        (F (c.total x, baseD c.base (f x) (vr u.val))).2 at h
      change (s x u).val = (vertical01 G x).mkQ z at hz
      rw [hz, quotientCoordinates_mkQ G c x hx] at h
      exact h

end

end NzLean.Foundations.Definition23