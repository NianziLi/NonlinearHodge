import ComplexFiberBundle.Geometry.DolbeaultOperators.DolbeaultSplittingEquivalence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
Li–Sheng, arXiv:2602.13838v3, Connections, Lemma 2.8, line 510.
The conventions for complexified tangent vectors, the relative quotient,
and the almost complex structure are those of Proposition 2.6.
The real and imaginary components of a complexified vector are vr and vi.

This is the block identity in the geometric preliminaries. The parent
Theorem 1.16 (= 6.32) still requires the geometry of the curve family,
the moduli spaces, and the nonabelian Hodge comparison.
-/

noncomputable section

open NzLean.DifferentialGeometry.Bundle214
open NzLean.Foundations.Proposition26
open scoped Manifold ContDiff

namespace NzLean.DifferentialGeometry.Lemma28

universe v

/-- Projection onto the first of two complementary complex subspaces. -/
private theorem linearProjection {U : Type v} [AddCommGroup U] [Module ℂ U]
    {P N : Submodule ℂ U} (h : IsCompl P N) :
    ∃ p : U →ₗ[ℂ] U, ∀ a b : U, p a = b ↔ b ∈ P ∧ a - b ∈ N := by
  have ex (a : U) : ∃ b : U, b ∈ P ∧ a - b ∈ N := by
    have ha : a ∈ P ⊔ N := by simp [h.sup_eq_top]
    obtain ⟨b, hb, c, hc, he⟩ := Submodule.mem_sup.mp ha
    refine ⟨b, hb, ?_⟩
    rw [← he, show b + c - b = c by abel]
    exact hc
  let p (a : U) := Classical.choose (ex a)
  have hp (a : U) : p a ∈ P ∧ a - p a ∈ N := Classical.choose_spec (ex a)
  have unique (a b : U) (hb : b ∈ P) (hn : a - b ∈ N) : p a = b := by
    have hi : p a - b ∈ P ⊓ N := by
      refine ⟨P.sub_mem (hp a).1 hb, ?_⟩
      rw [show p a - b = (a - b) - (a - p a) by abel]
      exact N.sub_mem hn (hp a).2
    rw [h.inf_eq_bot] at hi
    exact sub_eq_zero.mp (by simpa using hi)
  let q : U →ₗ[ℂ] U :=
    { toFun := p
      map_add' := by
        intro a b
        refine unique (a + b) (p a + p b) (P.add_mem (hp a).1 (hp b).1) ?_
        rw [show a + b - (p a + p b) = (a - p a) + (b - p b) by abel]
        exact N.add_mem (hp a).2 (hp b).2
      map_smul' := by
        intro c a
        refine unique (c • a) (c • p a) (P.smul_mem c (hp a).1) ?_
        rw [← smul_sub]
        exact N.smul_mem c (hp a).2 }
  refine ⟨q, ?_⟩
  intro a b
  change p a = b ↔ b ∈ P ∧ a - b ∈ N
  constructor
  · intro he
    rw [← he]
    exact hp a
  · exact fun he => unique a b he.1 he.2

section Complexification

variable {E F : Type v}

private lemma sameParts {z w : CVec E} (hr : vr z = vr w) (hi : vi z = vi w) :
    z = w := by
  calc
    z = vec (vr z) (vi z) := rfl
    _ = vec (vr w) (vi w) := by rw [hr, hi]
    _ = w := rfl

variable [AddCommGroup E]

private lemma realDiff (z w : CVec E) : vr (z - w) = vr z - vr w := by
  simp only [sub_eq_add_neg] <;> rfl

private lemma imagDiff (z w : CVec E) : vi (z - w) = vi z - vi w := by
  simp only [sub_eq_add_neg] <;> rfl

private lemma imagSum (z w : CVec E) : vi (z + w) = vi z + vi w := rfl

variable [Module ℝ E] [AddCommGroup F] [Module ℝ F]

private lemma scalarReal (c : ℂ) (z : CVec E) :
    vr (c • z) = c.re • vr z - c.im • vi z := rfl

private lemma scalarImag (c : ℂ) (z : CVec E) :
    vi (c • z) = c.im • vr z + c.re • vi z :=
  add_comm (c.re • vi z) (c.im • vr z)

private lemma realI (z : CVec E) : vr (Complex.I • z) = -vi z := by
  rw [scalarReal, Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_sub]

private lemma imagI (z : CVec E) : vi (Complex.I • z) = vr z := by
  rw [scalarImag, Complex.I_im, Complex.I_re, one_smul, zero_smul, add_zero]

private lemma twiceBar (z : CVec E) : barV (barV z) = z := by
  apply sameParts
  · rfl
  · exact neg_neg (vi z)

private lemma conjugateZero : barV (0 : CVec E) = 0 := by
  apply sameParts
  · rfl
  · exact (neg_zero : -(0 : E) = 0)

private lemma intoReflected {L : Submodule ℂ (CVec E)} {z : CVec E}
    (hz : z ∈ L) : barV z ∈ reflected L := by
  change barV (barV z) ∈ L
  rw [twiceBar]
  exact hz

/-- Complexification of a real-linear lift, acting on both components. -/
private def extendReal (l : E →ₗ[ℝ] F) : CVec E →ₗ[ℂ] CVec F where
  toFun z := vec (l (vr z)) (l (vi z))
  map_add' := by
    intro z w
    apply sameParts
    · exact map_add l (vr z) (vr w)
    · exact map_add l (vi z) (vi w)
  map_smul' := by
    intro c z
    apply sameParts
    · change l (vr (c • z)) = vr (c • vec (l (vr z)) (l (vi z)))
      simp only [scalarReal, map_sub, map_smul] <;> rfl
    · change l (vi (c • z)) = vi (c • vec (l (vr z)) (l (vi z)))
      simp only [scalarImag, map_add, map_smul] <;> rfl

/-- Recover the real endomorphism from the two conjugate planes.
If p is the positive projection, its imaginary part on a real vector is
minus one half of the required endomorphism. -/
private theorem realizePlane {L : Submodule ℂ (CVec E)}
    (hL : IsCompl L (reflected L)) :
    ∃ J : E →ₗ[ℝ] E, ∀ z : CVec E, z ∈ reflected L ↔ J (vr z) = vi z := by
  obtain ⟨p, hp⟩ := linearProjection hL
  let j (a : E) := -(vi (p (vec a (0 : E))) + vi (p (vec a (0 : E))))
  have graph (z : CVec E) : z ∈ reflected L ↔ j (vr z) = vi z := by
    constructor
    · intro hz
      have h₀ : p z = 0 := (hp z 0).mpr
        ⟨L.zero_mem, by simpa only [sub_zero] using hz⟩
      have h₁ : p (barV z) = barV z := (hp (barV z) (barV z)).mpr
        ⟨hz, by simp⟩
      have he : vec (vr z) (0 : E) + vec (vr z) (0 : E) = z + barV z := by
        apply sameParts
        · rfl
        · change (0 : E) + 0 = vi z + -vi z
          rw [zero_add, add_neg_cancel]
      have hh := congrArg p he
      rw [map_add, map_add, h₀, h₁, zero_add] at hh
      have hi : vi (p (vec (vr z) (0 : E))) + vi (p (vec (vr z) (0 : E))) =
          -vi z := congrArg vi hh
      exact (congrArg (fun a : E => -a) hi).trans (neg_neg (vi z))
    · intro hz
      let a : CVec E := vec (vr z) 0
      have hm := (hp a (p a)).mp rfl
      have hs := (reflected L).add_mem hm.2 (intoReflected hm.1)
      have he : a - p a + barV (p a) = z := by
        apply sameParts
        · change vr (a - p a) + vr (p a) = vr z
          rw [realDiff]
          exact sub_add_cancel (vr z) (vr (p a))
        · change vi (a - p a) + -vi (p a) = vi z
          rw [imagDiff]
          change (0 : E) - vi (p a) + -vi (p a) = vi z
          calc
            _ = -(vi (p a) + vi (p a)) := by abel
            _ = vi z := hz
      rw [he] at hs
      exact hs
  have pair (a : E) : vec a (j a) ∈ reflected L :=
    (graph (vec a (j a))).mpr rfl
  let J : E →ₗ[ℝ] E :=
    { toFun := j
      map_add' := fun a b => (graph (vec a (j a) + vec b (j b))).mp
        ((reflected L).add_mem (pair a) (pair b))
      map_smul' := by
        intro c a
        have he := (graph ((c : ℂ) • vec a (j a))).mp
          ((reflected L).smul_mem (c : ℂ) (pair a))
        simp only [scalarReal, scalarImag, Complex.ofReal_re, Complex.ofReal_im,
          zero_smul, sub_zero, zero_add] at he
        exact he }
  exact ⟨J, graph⟩

end Complexification

variable {B V : Type v}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]

private lemma baseRelation (z : CVec B) (hz : z ∈ Base01 B) :
    vi z = Complex.I • vr z := hz

private lemma baseIntersection (z : CVec B) (hn : z ∈ Base01 B)
    (hp : z ∈ reflected (Base01 B)) : z = 0 := by
  have he := baseRelation z hn
  have hc : -vi z = Complex.I • vr z := baseRelation (barV z) hp
  have ht : (2 : ℝ) • vi z = 0 := by
    rw [two_smul]
    calc
      vi z + vi z = vi z + -vi z :=
        congrArg (fun w : B => vi z + w) (he.trans hc.symm)
      _ = 0 := add_neg_cancel _
  have hi : vi z = 0 := by
    calc
      vi z = (2 : ℝ)⁻¹ • ((2 : ℝ) • vi z) := by
        rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
      _ = 0 := by rw [ht, smul_zero]
  apply sameParts
  · change vr z = 0
    have hv : Complex.I • vr z = 0 := he.symm.trans hi
    calc
      vr z = Complex.I⁻¹ • (Complex.I • vr z) := by
        rw [smul_smul, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]
      _ = 0 := by rw [hv, smul_zero]
  · exact hi

/-- The graph vector with real component v is twice the (0,1) projection. -/
def basePair (v : B) : Base01 B := ⟨vec v (Complex.I • v), by rfl⟩

def part01 (v : B) : Base01 B := (2 : ℂ)⁻¹ • basePair v

theorem part01_formula (v : B) :
    (part01 v).val = (2 : ℂ)⁻¹ •
      (vec v (0 : B) + Complex.I • vec (Complex.I • v) (0 : B)) := by
  have he : vec v (Complex.I • v) =
      vec v (0 : B) + Complex.I • vec (Complex.I • v) (0 : B) := by
    apply sameParts
    · change v = v + vr (Complex.I • vec (Complex.I • v) (0 : B))
      rw [realI]
      change v = v + -(0 : B)
      rw [neg_zero, add_zero]
    · change Complex.I • v = 0 + vi (Complex.I • vec (Complex.I • v) (0 : B))
      rw [imagI, zero_add] <;> rfl
  exact congrArg (fun z : CVec B => (2 : ℂ)⁻¹ • z) he

private lemma doublePart (v : B) : part01 v + part01 v = basePair v := by
  calc
    _ = (2 : ℂ) • part01 v := by rw [two_smul]
    _ = basePair v := by
      unfold part01
      rw [smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

private def baseComplex : B →ₗ[ℝ] B :=
  (Complex.I • (LinearMap.id : B →ₗ[ℂ] B)).restrictScalars ℝ

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (B × V) X]
    {S : Type*} [TopologicalSpace S] [ChartedSpace B S]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace V Y]
    {f : X → S}
    (G : ComplexFiberBundle (B := B) (V := V) (Y := Y) f)

/-- A real connection is a smooth right inverse to the real differential.
Smoothness is expressed in the adapted charts of Proposition 2.6. The real
coordinate on the conjugate base is vr, and the two vertical coordinates
of the complexified lift are recorded in the invertible frame (i r,s).
The first component recovers the real horizontal lift, and the second
records its evaluation on the base complex structure applied to the input. -/
structure RealConnection where
  horizontal : ∀ x : X, B →ₗ[ℝ] RealT B V x
  right : ∀ (x : X) (b : B), proj G x (horizontal x b) = b
  smooth : ∀ c : Coord G, ∃ R W : (B × V) × B → V,
    ContDiffOn ℝ ∞ R {w | w.1 ∈ c.total.target} ∧
    ContDiffOn ℝ ∞ W {w | w.1 ∈ c.total.target} ∧
    ∀ (x : X), x ∈ c.total.source → ∀ u : Base01 B,
      Complex.I • fiberD c.total x (horizontal x (vr u.val)) =
        R (c.total x, baseD c.base (f x) (vr u.val)) ∧
      fiberD c.total x (horizontal x (vi u.val)) =
        W (c.total x, baseD c.base (f x) (vr u.val))

/-- The splitting has the vertical factor first, as in the paper. -/
def splitAt (H : RealConnection G) (x : X) :
    ((proj G x).ker × B) ≃ₗ[ℝ] RealT B V x where
  toFun a := a.1.val + H.horizontal x a.2
  invFun z := (⟨z - H.horizontal x (proj G x z), by
    change proj G x (z - H.horizontal x (proj G x z)) = 0
    rw [map_sub, H.right, sub_self]⟩, proj G x z)
  map_add' := by
    intro a b
    change a.1.val + b.1.val + H.horizontal x (a.2 + b.2) =
      a.1.val + H.horizontal x a.2 + (b.1.val + H.horizontal x b.2)
    rw [map_add]
    abel
  map_smul' := by
    intro r a
    change r • a.1.val + H.horizontal x (r • a.2) =
      r • (a.1.val + H.horizontal x a.2)
    rw [map_smul, smul_add]
  left_inv := by
    intro a
    have he : proj G x (a.1.val + H.horizontal x a.2) = a.2 := by
      rw [map_add, show proj G x a.1.val = 0 from a.1.property, H.right, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change a.1.val + H.horizontal x a.2 -
        H.horizontal x (proj G x (a.1.val + H.horizontal x a.2)) = a.1.val
      rw [he]
      abel
    · exact he
  right_inv := fun z => sub_add_cancel z (H.horizontal x (proj G x z))

/-- Restriction of the complexified real connection to the negative base. -/
def lift01 (H : RealConnection G) (x : X) :
    Base01 B →ₗ[ℂ] CVec (RealT B V x) :=
  (extendReal (H.horizontal x)).comp (Base01 B).subtype

/-- The induced operator is the quotient of the actual horizontal lift. -/
def induced (H : RealConnection G) : OperatorMaps G :=
  fun x => (vertical01 G x).mkQ.comp (lift01 G H x)

private lemma liftProjects (H : RealConnection G) (x : X) (u : Base01 B) :
    differential G x (lift01 G H x u) = u.val := by
  apply sameParts
  · exact H.right x (vr u.val)
  · exact H.right x (vi u.val)

/-- The adapted quotient coordinate used in SmoothOperator. -/
def quotientCoordinate (c : Coord G) (x : X) (z : CVec (RealT B V x)) : V :=
  Complex.I • fiberD c.total x (vr z) - fiberD c.total x (vi z)

omit [IsScalarTower ℝ ℂ B] in
private lemma fiberSub (c : Coord G) (x : X) (a b : RealT B V x) :
    fiberD c.total x (a - b) = fiberD c.total x a - fiberD c.total x b :=
  map_sub (fiberD c.total x) a b

omit [IsScalarTower ℝ ℂ B] in
private lemma fiberNeg (c : Coord G) (x : X) (a : RealT B V x) :
    fiberD c.total x (-a) = -fiberD c.total x a :=
  map_neg (fiberD c.total x) a

private lemma coordinateSub (c : Coord G) (x : X) (z w : CVec (RealT B V x)) :
    quotientCoordinate G c x (z - w) =
      quotientCoordinate G c x z - quotientCoordinate G c x w := by
  unfold quotientCoordinate
  rw [realDiff, imagDiff, fiberSub G c x, fiberSub G c x, smul_sub]
  abel

/-- Independence of representatives follows by applying the given smooth
operator to zero and comparing two representatives of that zero class. -/
private lemma coordinateCongr (d : Dbar G) (c : Coord G) (x : X)
    (hx : x ∈ c.total.source) (z w : CVec (RealT B V x))
    (e : (vertical01 G x).mkQ z = (vertical01 G x).mkQ w) :
    quotientCoordinate G c x z = quotientCoordinate G c x w := by
  obtain ⟨K, _, hk⟩ := d.property.smooth c
  have h₁ : d.val x 0 = (vertical01 G x).mkQ (z - w) := by
    rw [map_zero, map_sub, e, sub_self]
  have h₀ : d.val x 0 = (vertical01 G x).mkQ (z - z) := by
    simp only [sub_self, map_zero]
  have he : quotientCoordinate G c x (z - w) = quotientCoordinate G c x (z - z) :=
    (hk x hx 0 (z - w) h₁).trans (hk x hx 0 (z - z) h₀).symm
  rw [coordinateSub, coordinateSub, sub_self] at he
  exact sub_eq_zero.mp he

theorem inducedLaw (H : RealConnection G) (d : Dbar G) :
    OperatorLaw G (induced G H) := by
  refine ⟨?_, ?_⟩
  · intro x u
    exact liftProjects G H x u
  · intro c
    obtain ⟨R, W, hR, hW, hw⟩ := H.smooth c
    refine ⟨fun a => R a - W a, hR.sub hW, ?_⟩
    intro x hx u z hz
    have he := coordinateCongr G d c x hx (lift01 G H x u) z hz
    exact he.symm.trans (congrArg₂ (fun a b : V => a - b)
      (hw x hx u).1 (hw x hx u).2)

/-- The quotient coordinate on the positive vertical space is twice i
 times its real vertical coordinate. -/
private lemma positiveCoordinate (d : Dbar G) (c : Coord G) (x : X)
    (hx : x ∈ c.total.source) (z : CVec (RealT B V x))
    (hz : z ∈ reflected (vertical01 G x)) :
    quotientCoordinate G c x z =
      (2 : ℝ) • (Complex.I • fiberD c.total x (vr z)) := by
  have hq : (vertical01 G x).mkQ (barV z) = (vertical01 G x).mkQ 0 := by
    rw [map_zero]
    change barV z ∈ LinearMap.ker (vertical01 G x).mkQ
    rw [Submodule.ker_mkQ]
    exact hz
  have he := coordinateCongr G d c x hx (barV z) 0 hq
  have h₀ := coordinateSub G c x 0 0
  simp only [sub_self] at h₀
  rw [h₀] at he
  change Complex.I • fiberD c.total x (vr z) - fiberD c.total x (-vi z) = 0 at he
  rw [fiberNeg G c x] at he
  unfold quotientCoordinate
  rw [sub_eq_zero.mp he, two_smul]
  abel

/-- The real almost complex endomorphism determined by the planes of
Proposition 2.6. -/
def totalJ (A : Almost G) (x : X) : RealT B V x →ₗ[ℝ] RealT B V x :=
  Classical.choose (realizePlane (A.property.decomposition x))

theorem graphJ (A : Almost G) (x : X) (z : CVec (RealT B V x)) :
    z ∈ reflected (A.val x) ↔ totalJ G A x (vr z) = vi z :=
  Classical.choose_spec (realizePlane (A.property.decomposition x)) z

private lemma squareJ (A : Almost G) (x : X) (a : RealT B V x) :
    totalJ G A x (totalJ G A x a) = -a := by
  have hm : vec a (totalJ G A x a) ∈ reflected (A.val x) :=
    (graphJ G A x _).mpr rfl
  have he := (graphJ G A x _).mp ((reflected (A.val x)).smul_mem Complex.I hm)
  rw [realI, imagI, map_neg] at he
  change -totalJ G A x (totalJ G A x a) = a at he
  simpa only [neg_neg] using congrArg (fun b : RealT B V x => -b) he

omit [IsScalarTower ℝ ℂ B] in
private lemma differentialBar (x : X) (z : CVec (RealT B V x)) :
    differential G x (barV z) = barV (differential G x z) := by
  apply sameParts
  · rfl
  · exact map_neg (proj G x) (vi z)

private lemma projectsNegative (A : Almost G) (x : X)
    (z : CVec (RealT B V x)) (hz : z ∈ reflected (A.val x)) :
    differential G x z ∈ Base01 B := by
  have he : barV (differential G x (barV z)) ∈ Base01 B :=
    A.property.projects x (barV z) hz
  rw [differentialBar, twiceBar] at he
  exact he

private lemma projectsJ (A : Almost G) (x : X) (a : RealT B V x) :
    proj G x (totalJ G A x a) = Complex.I • proj G x a := by
  have hm : vec a (totalJ G A x a) ∈ reflected (A.val x) :=
    (graphJ G A x _).mpr rfl
  exact baseRelation _ (projectsNegative G A x _ hm)

/-- Restriction to the relative tangent. The graph identification below
shows that this is the given fiber complex structure. -/
def fiberJ (A : Almost G) (x : X) :
    (proj G x).ker →ₗ[ℝ] (proj G x).ker :=
  ((totalJ G A x).comp (proj G x).ker.subtype).codRestrict (proj G x).ker (by
    intro k
    change proj G x (totalJ G A x k.val) = 0
    rw [projectsJ, show proj G x k.val = 0 from k.property, smul_zero])

/-- The vertical defect of the reference horizontal lift. -/
def phi (H : RealConnection G) (A : Almost G) (x : X) :
    B →ₗ[ℝ] (proj G x).ker :=
  ((totalJ G A x).comp (H.horizontal x) -
    (H.horizontal x).comp (baseComplex (B := B))).codRestrict (proj G x).ker (by
      intro b
      change proj G x (totalJ G A x (H.horizontal x b) -
        H.horizontal x (Complex.I • b)) = 0
      simp only [map_sub, projectsJ, H.right, sub_self])

private lemma verticalCriterion (d : Dbar G) (A : Almost G)
    (m : Corresponds G A.val d.val) (x : X) (z : CVec (RealT B V x)) :
    z ∈ vertical01 G x ↔
      z ∈ reflected (A.val x) ∧ differential G x z = 0 := by
  calc
    z ∈ vertical01 G x ↔ (vertical01 G x).mkQ z = 0 := by
      change z ∈ vertical01 G x ↔ z ∈ LinearMap.ker (vertical01 G x).mkQ
      rw [Submodule.ker_mkQ]
    _ ↔ 0 = (vertical01 G x).mkQ z := eq_comm
    _ ↔ z ∈ reflected (A.val x) ∧ differential G x z = 0 := by
      have he := m x (0 : Base01 B) z
      rw [map_zero] at he
      exact he

theorem fiberGraph (d : Dbar G) (A : Almost G)
    (m : Corresponds G A.val d.val) (x : X) (k l : (proj G x).ker) :
    vec k.val l.val ∈ vertical01 G x ↔ fiberJ G A x k = l := by
  rw [verticalCriterion G d A m x, graphJ G A x]
  constructor
  · intro h
    exact Subtype.ext h.1
  · intro he
    refine ⟨?_, ?_⟩
    · exact congrArg (fun a : (proj G x).ker => a.val) he
    · apply sameParts
      · exact k.property
      · exact l.property

theorem blockAction (H : RealConnection G) (A : Almost G)
    (x : X) (k : (proj G x).ker) (v : B) :
    totalJ G A x (splitAt G H x (k, v)) =
      splitAt G H x (fiberJ G A x k + phi G H A x v, Complex.I • v) := by
  change totalJ G A x (k.val + H.horizontal x v) =
    totalJ G A x k.val +
      (totalJ G A x (H.horizontal x v) - H.horizontal x (Complex.I • v)) +
        H.horizontal x (Complex.I • v)
  rw [map_add, add_assoc, sub_add_cancel]

/-- Positive component of H(u) in the complex structure determined by d.
The next lemmas establish that this component is vertical and that its
quotient class is precisely the difference of the two operators. -/
private def positiveLift (H : RealConnection G) (A : Almost G) (x : X) :
    Base01 B →ₗ[ℂ] CVec (RealT B V x) :=
  (Classical.choose (linearProjection (A.property.decomposition x))).comp
    (lift01 G H x)

private lemma positiveSpec (H : RealConnection G) (A : Almost G)
    (x : X) (u : Base01 B) :
    positiveLift G H A x u ∈ A.val x ∧
      lift01 G H x u - positiveLift G H A x u ∈ reflected (A.val x) := by
  have hs := Classical.choose_spec (linearProjection (A.property.decomposition x))
  exact (hs (lift01 G H x u) (positiveLift G H A x u)).mp rfl

private lemma positiveProjectsZero (H : RealConnection G) (A : Almost G)
    (x : X) (u : Base01 B) :
    differential G x (positiveLift G H A x u) = 0 := by
  obtain ⟨hp, hn⟩ := positiveSpec G H A x u
  have hu : differential G x (lift01 G H x u) ∈ Base01 B := by
    rw [liftProjects]
    exact u.property
  have hb := (Base01 B).sub_mem hu (projectsNegative G A x _ hn)
  rw [map_sub, sub_sub_cancel] at hb
  exact baseIntersection _ hb (A.property.projects x _ hp)

private lemma positiveVertical (H : RealConnection G) (d : Dbar G)
    (A : Almost G) (m : Corresponds G A.val d.val) (x : X) (u : Base01 B) :
    positiveLift G H A x u ∈ reflected (vertical01 G x) := by
  change barV (positiveLift G H A x u) ∈ vertical01 G x
  refine (verticalCriterion G d A m x _).mpr
    ⟨intoReflected (positiveSpec G H A x u).1, ?_⟩
  rw [differentialBar, positiveProjectsZero, conjugateZero]

/-- Complex-linear relative (1,0)-valued forms on the conjugate base. -/
abbrev VerticalForm :=
  (x : X) → Base01 B →ₗ[ℂ] ↥(reflected (vertical01 G x))

def difference (H : RealConnection G) (d : Dbar G) (A : Almost G)
    (m : Corresponds G A.val d.val) : VerticalForm G :=
  fun x => (positiveLift G H A x).codRestrict (reflected (vertical01 G x))
    (positiveVertical G H d A m x)

private lemma negativeLift (H : RealConnection G) (d : Dbar G)
    (A : Almost G) (m : Corresponds G A.val d.val) (x : X) (u : Base01 B) :
    d.val x u = (vertical01 G x).mkQ
      (lift01 G H x u - positiveLift G H A x u) := by
  refine (m x u _).mpr ⟨(positiveSpec G H A x u).2, ?_⟩
  rw [map_sub, liftProjects, positiveProjectsZero, sub_zero]

theorem difference_spec (H : RealConnection G) (d : Dbar G)
    (A : Almost G) (m : Corresponds G A.val d.val) (x : X) (u : Base01 B) :
    (vertical01 G x).mkQ (difference G H d A m x u).val =
      induced G H x u - d.val x u := by
  change (vertical01 G x).mkQ (positiveLift G H A x u) =
    (vertical01 G x).mkQ (lift01 G H x u) - d.val x u
  rw [negativeLift G H d A m x u, map_sub, sub_sub_cancel]

/-- Smoothness of both tensor fields in every adapted chart.
For the positive relative tangent the frame is twice i times the real
projection, as verified in positiveCoordinate. The shared coefficient
is the difference of the two smooth quotient coefficients. -/
def SmoothBlocks (H : RealConnection G) (A : Almost G) (Θ : VerticalForm G) : Prop :=
  ∀ c : Coord G, ∃ K : (B × V) × B → V,
    ContDiffOn ℝ ∞ K {w | w.1 ∈ c.total.target} ∧
    (∀ (x : X), x ∈ c.total.source → ∀ v : B,
      fiberD c.total x (phi G H A x v).val =
        K (c.total x, baseD c.base (f x) v)) ∧
    (∀ (x : X), x ∈ c.total.source → ∀ u : Base01 B,
      (2 : ℝ) • (Complex.I • fiberD c.total x (vr (Θ x u).val)) =
        K (c.total x, baseD c.base (f x) (vr u.val)))

private theorem blocksSmooth (H : RealConnection G) (d : Dbar G)
    (A : Almost G) (m : Corresponds G A.val d.val) :
    SmoothBlocks G H A (difference G H d A m) := by
  intro c
  obtain ⟨P, hP, p⟩ := (inducedLaw G H d).smooth c
  obtain ⟨Q, hQ, q⟩ := d.property.smooth c
  refine ⟨fun a => P a - Q a, hP.sub hQ, ?_, ?_⟩
  · intro x hx v
    have he : d.val x (basePair v) = (vertical01 G x).mkQ
        (vec (H.horizontal x v) (totalJ G A x (H.horizontal x v))) := by
      apply (m x (basePair v) _).mpr
      constructor
      · exact (graphJ G A x _).mpr rfl
      · apply sameParts
        · exact H.right x v
        · change proj G x (totalJ G A x (H.horizontal x v)) = Complex.I • v
          rw [projectsJ, H.right]
    have hp := p x hx (basePair v) (lift01 G H x (basePair v)) rfl
    have hq := q x hx (basePair v) _ he
    refine Eq.trans ?_ (congrArg₂ (fun a b : V => a - b) hp hq)
    change fiberD c.total x (totalJ G A x (H.horizontal x v) -
      H.horizontal x (Complex.I • v)) =
        (Complex.I • fiberD c.total x (H.horizontal x v) -
          fiberD c.total x (H.horizontal x (Complex.I • v))) -
        (Complex.I • fiberD c.total x (H.horizontal x v) -
          fiberD c.total x (totalJ G A x (H.horizontal x v)))
    rw [fiberSub G c x]
    abel
  · intro x hx u
    have hc := positiveCoordinate G d c x hx (difference G H d A m x u).val
      (difference G H d A m x u).property
    refine hc.symm.trans ?_
    have hp := p x hx u (lift01 G H x u) rfl
    have hq := q x hx u _ (negativeLift G H d A m x u)
    refine Eq.trans ?_ (congrArg₂ (fun a b : V => a - b) hp hq)
    change quotientCoordinate G c x (positiveLift G H A x u) =
      quotientCoordinate G c x (lift01 G H x u) -
      quotientCoordinate G c x (lift01 G H x u - positiveLift G H A x u)
    rw [coordinateSub, sub_sub_cancel]

/-- Taking real components of the positive and negative eigenplane
identities gives the defect on twice the (0,1) projection. Complex
linearity supplies the other factor of two. -/
private theorem phiFormula (H : RealConnection G) (d : Dbar G)
    (A : Almost G) (m : Corresponds G A.val d.val) (x : X) (v : B) :
    (phi G H A x v).val =
      (4 : ℝ) • vr (Complex.I • (difference G H d A m x (part01 v)).val) := by
  let t := positiveLift G H A x
  let w := t (basePair v)
  obtain ⟨hp, hn⟩ := positiveSpec G H A x (basePair v)
  have hpos : totalJ G A x (vr w) = -vi w :=
    (graphJ G A x (barV w)).mp (intoReflected hp)
  have hneg := (graphJ G A x _).mp hn
  rw [realDiff, imagDiff] at hneg
  change totalJ G A x (H.horizontal x v - vr w) =
    H.horizontal x (Complex.I • v) - vi w at hneg
  rw [map_sub, hpos] at hneg
  have he : totalJ G A x (H.horizontal x v) - H.horizontal x (Complex.I • v) =
      -(vi w + vi w) := by
    calc
      _ = (totalJ G A x (H.horizontal x v) - (-vi w)) -
          H.horizontal x (Complex.I • v) - vi w := by abel
      _ = -(vi w + vi w) := by
        rw [hneg]
        abel
  have hw : w = t (part01 v) + t (part01 v) :=
    (congrArg t (doublePart v).symm).trans (map_add t _ _)
  change totalJ G A x (H.horizontal x v) - H.horizontal x (Complex.I • v) =
    (4 : ℝ) • vr (Complex.I • t (part01 v))
  rw [he, hw, imagSum, realI, show (4 : ℝ) = 2 + 2 by norm_num,
    add_smul, two_smul]
  abel

/-- Lemma 2.8. The block equation is expressed through the actual
splitting equivalence. The quotient equation identifies Θ with the
induced operator minus d. Both smoothness assertions and the normalized
real-part identity hold for every corresponding almost complex structure. -/
theorem matrixFormJ (H : RealConnection G) (d : Dbar G) :
    OperatorLaw G (induced G H) ∧
    (∀ v : B, (part01 v).val = (2 : ℂ)⁻¹ •
      (vec v (0 : B) + Complex.I • vec (Complex.I • v) (0 : B))) ∧
    (∃ A : Almost G, Corresponds G A.val d.val) ∧
    ∀ A : Almost G, Corresponds G A.val d.val →
      (∀ (x : X) (z : CVec (RealT B V x)),
        z ∈ reflected (A.val x) ↔ totalJ G A x (vr z) = vi z) ∧
      (∀ (x : X) (a : RealT B V x), totalJ G A x (totalJ G A x a) = -a) ∧
      (∀ (x : X) (a : RealT B V x),
        proj G x (totalJ G A x a) = Complex.I • proj G x a) ∧
      (∀ (x : X) (k l : (proj G x).ker),
        vec k.val l.val ∈ vertical01 G x ↔ fiberJ G A x k = l) ∧
      (∀ (x : X) (k : (proj G x).ker) (v : B),
        totalJ G A x (splitAt G H x (k, v)) =
          splitAt G H x (fiberJ G A x k + phi G H A x v, Complex.I • v)) ∧
      ∃ Θ : VerticalForm G,
        (∀ (x : X) (u : Base01 B), (vertical01 G x).mkQ (Θ x u).val =
          induced G H x u - d.val x u) ∧
        SmoothBlocks G H A Θ ∧
        ∀ (x : X) (v : B), (phi G H A x v).val =
          (4 : ℝ) • vr (Complex.I • (Θ x (part01 v)).val) := by
  refine ⟨inducedLaw G H d, part01_formula, ?_, ?_⟩
  · obtain ⟨e, he, _⟩ := canonicalEquivalence G
    have hm := (he (e.symm d)).1
    rw [e.apply_symm_apply] at hm
    exact ⟨e.symm d, hm⟩
  · intro A m
    refine ⟨graphJ G A, squareJ G A, projectsJ G A, fiberGraph G d A m,
      blockAction G H A, ?_⟩
    exact ⟨difference G H d A m, difference_spec G H d A m,
      blocksSmooth G H d A m, phiFormula G H d A m⟩

end NzLean.DifferentialGeometry.Lemma28

end
