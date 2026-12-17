import ComplexFiberBundle.Geometry.HolomorphicConnections.RelativeHolomorphicAffineSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.AffineRH218
open scoped Manifold ContDiff Topology ComplexConjugate BigOperators

namespace NzLean.RelativelyKahlerFibrations.Compatibility46

/- Li–Sheng, arXiv:2602.13838v3, §4, Lemma 4.6,
lem:omega_compatible_dbar, eq:nabla_omega_pure_condition and eq:omega_conn_loc.
We use the real tangent sequence, adapted coordinates and vertical quotient
of Bundle214. The quotient splitting determines the almost complex structure
on the total space. W denotes the real two-form ω in the paper. -/

universe u

variable {B V S X Y : Type u}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
  [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) ∞ S]
  [TopologicalSpace X] [ChartedSpace (B × V) X]
  [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Y] [ChartedSpace V Y]
  {f : X → S}
  (G : ComplexFiberBundle (B := B) (V := V) (Y := Y) f)

abbrev Tan (_G : ComplexFiberBundle (B := B) (V := V) (Y := Y) f)
    (x : X) := RealT B V x

abbrev Vert (x : X) : Type u := (proj G x).ker

abbrev RealLiftField := (x : X) → B →ₗ[ℝ] Tan G x

abbrev RealForms := (x : X) → Tan G x →ₗ[ℝ] Tan G x →ₗ[ℝ] ℝ

/-- The musical isomorphism of the nondegenerate vertical two-form sends
k to the functional l ↦ ω_{X/S}(k,l). -/
abbrev VerticalForms := (x : X) → Vert G x ≃ₗ[ℝ] (Vert G x →ₗ[ℝ] ℝ)

private lemma realAction {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Module ℂ E] [IsScalarTower ℝ ℂ E] (r : ℝ) (v : E) :
    (r : ℂ) • v = r • v :=
  IsScalarTower.algebraMap_smul ℂ r v

/-- A smooth conjugate-linear splitting of the quotient tangent sequence.
The coordinate test writes the input in the holomorphic base frame. -/
structure Operator (d : DbarField G) : Prop where
  add : ∀ (x : X) (b t : B), d x (b + t) = d x b + d x t
  hom : ∀ (x : X) (a : ℂ) (b : B), d x (a • b) = conj a • d x b
  over : ∀ (x : X) (b : B), ∃ z : CVec (Tan G x),
    cMap (proj G x) z = incl01 b ∧ (vertical01 G x).mkQ z = d x b
  smooth : ∀ c : Coord G, ∃ g : (B × V) × B → V,
    ContDiffOn ℝ ∞ g (c.total.target ×ˢ Set.univ) ∧
    ∀ (x : X) (hx : x ∈ c.total.source) (b : B) (z : CVec (Tan G x)),
      (vertical01 G x).mkQ z = d x b →
      readCoord (fiberD c.total x) z = g (c.total x, baseFrame G c x hx b)

/-- In the imported complexification, vec u w represents (u + i w)/2. -/
def GraphPair (d : DbarField G) (x : X) (u w : Tan G x) : Prop :=
  proj G x w = Complex.I • proj G x u ∧
  (vertical01 G x).mkQ (vec u w) = d x (proj G x u)

structure Associated (d : DbarField G) (A : EndField G) : Prop where
  graph : ∀ (x : X) (u : Tan G x), GraphPair G d x u (A x u)
  square : ∀ (x : X) (u : Tan G x), A x (A x u) = -u
  vertical : ∀ (x : X) (k : Vert G x), A x k.val = (G.J x k).val

private lemma quotientPair (x : X) (u w v t : Tan G x) :
    (vertical01 G x).mkQ (vec u w) = (vertical01 G x).mkQ (vec v t) ↔
    ∃ k : Vert G x, u - v = k.val ∧ w - t = (G.J x k).val := by
  have hs : vec u w - vec v t = vec (u - v) (w - t) := by
    apply sub_eq_iff_eq_add.mpr
    apply vec_ext
    · rw [vr_add]
      exact (sub_add_cancel u v).symm
    · rw [vi_add]
      exact (sub_add_cancel w t).symm
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker,
    Submodule.ker_mkQ, hs]
  change (∃ k : Vert G x, vec (u - v) (w - t) =
    vec k.val (G.J x k).val) ↔ _
  constructor
  · rintro ⟨k, h⟩
    exact ⟨k, congrArg vr h, congrArg vi h⟩
  · rintro ⟨k, hk, hj⟩
    refine ⟨k, ?_⟩
    rw [hk, hj]

private lemma pairUnique (d : DbarField G) (x : X) {u v w : Tan G x}
    (hv : GraphPair G d x u v) (hw : GraphPair G d x u w) : v = w := by
  obtain ⟨k, hr, hi⟩ := (quotientPair G x u v u w).mp (hv.2.trans hw.2.symm)
  have hk : k = 0 := Subtype.ext (hr.symm.trans (sub_self u))
  apply sub_eq_zero.mp
  simpa [hk] using hi

private lemma pairExists (d : DbarField G) (hd : Operator G d)
    (x : X) (u : Tan G x) : ∃ w, GraphPair G d x u w := by
  obtain ⟨z, hz, hq⟩ := hd.over x (proj G x u)
  have ez : z = vec (vr z) (vi z) := by apply vec_ext <;> rfl
  rw [ez] at hz hq
  have hu : proj G x (vr z) = proj G x u := congrArg vr hz
  have hw : proj G x (vi z) = Complex.I • proj G x u := congrArg vi hz
  let k : Vert G x := ⟨u - vr z, by
    change proj G x (u - vr z) = 0
    rw [map_sub, hu, sub_self]⟩
  have hj : proj G x (G.J x k).val = 0 := (G.J x k).property
  refine ⟨vi z + (G.J x k).val, ?_, ?_⟩
  · rw [map_add, hj, add_zero, hw]
  · rw [← hq]
    apply (quotientPair G x _ _ _ _).mpr
    exact ⟨k, rfl, by abel⟩

/-- Construct the almost complex structure from the prescribed quotient
splitting by choosing the unique representative with a given real part. -/
private theorem associatedExists (d : DbarField G) (hd : Operator G d) :
    ∃ A : EndField G, Associated G d A ∧
      ∀ C : EndField G, Associated G d C → C = A := by
  let j := fun (x : X) (u : Tan G x) => (pairExists G d hd x u).choose
  have hj (x : X) (u : Tan G x) : GraphPair G d x u (j x u) :=
    (pairExists G d hd x u).choose_spec
  let A : EndField G := fun x =>
    { toFun := j x
      map_add' := by
        intro u v
        apply pairUnique G d x (hj x (u + v))
        have e : vec (u + v) (j x u + j x v) =
            vec u (j x u) + vec v (j x v) := by
          apply vec_ext
          · rw [vr_add] <;> rfl
          · rw [vi_add] <;> rfl
        constructor
        · rw [map_add, (hj x u).1, (hj x v).1, map_add, smul_add]
        · rw [e, map_add, (hj x u).2, (hj x v).2, map_add, hd.add]
      map_smul' := by
        intro r u
        change j x (r • u) = r • j x u
        apply pairUnique G d x (hj x (r • u))
        have e : (r : ℂ) • vec u (j x u) = vec (r • u) (r • j x u) := by
          simpa using (complexificationRules (proj G x) u (j x u) (r : ℂ) (0 : B)).2.1
        constructor
        · rw [map_smul, (hj x u).1, map_smul,
            ← realAction r (Complex.I • proj G x u),
            ← realAction r (proj G x u), smul_smul, smul_smul, mul_comm]
        · rw [← e, map_smul, (hj x u).2, map_smul,
            ← realAction r (proj G x u), hd.hom] <;> simp }
  have ha (x : X) (u : Tan G x) : GraphPair G d x u (A x u) := hj x u
  refine ⟨A, ⟨ha, ?_, ?_⟩, ?_⟩
  · intro x u
    apply pairUnique G d x (ha x (A x u))
    have e : (-Complex.I) • vec u (A x u) = vec (A x u) (-u) := by
      simpa using (complexificationRules (proj G x) u (A x u) (-Complex.I) (0 : B)).2.1
    constructor
    · rw [map_neg, (ha x u).1, smul_smul, Complex.I_mul_I, neg_one_smul]
    · rw [← e, map_smul, (ha x u).2, (ha x u).1, hd.hom] <;> simp
  · intro x k
    apply pairUnique G d x (ha x k.val)
    have hp : proj G x k.val = 0 := k.property
    have hjk : proj G x (G.J x k).val = 0 := (G.J x k).property
    have dz : d x 0 = 0 := by simpa using hd.hom x (0 : ℂ) (0 : B)
    constructor
    · rw [hp, hjk, smul_zero]
    · rw [hp, dz, ← LinearMap.mem_ker, Submodule.ker_mkQ]
      change ∃ l : Vert G x, vec k.val (G.J x k).val = vec l.val (G.J x l).val
      exact ⟨k, rfl⟩
  · intro C hC
    funext x
    apply LinearMap.ext
    intro u
    exact pairUnique G d x (hC.graph x u) (ha x u)

/-- Components of a real tangent field in an adapted chart. The fields
are tested only over the indicated open coordinate domain. -/
def baseComponent (c : Coord G) (b : X → B) (w : B × V) : B :=
  baseD c.base (f (c.total.symm w)) (b (c.total.symm w))

def fiberComponent (c : Coord G) (a : (x : X) → Tan G x) (w : B × V) : V :=
  fiberD c.total (c.total.symm w) (a (c.total.symm w))

def InFrame (c : Coord G) (U : Set (B × V)) (a : (x : X) → Tan G x) : Prop :=
  ContDiffOn ℝ ∞ (baseComponent G c (fun x => proj G x (a x))) U ∧
  ContDiffOn ℝ ∞ (fiberComponent G c a) U

structure RealTwoForm (W : RealForms G) : Prop where
  skew : ∀ (x : X) (u v : Tan G x), W x u v = -W x v u
  smooth : ∀ (c : Coord G) (U : Set (B × V)), IsOpen U → U ⊆ c.total.target →
    ∀ a b : (x : X) → Tan G x, InFrame G c U a → InFrame G c U b →
      ContDiffOn ℝ ∞ (fun w => W (c.total.symm w)
        (a (c.total.symm w)) (b (c.total.symm w))) U

def LiftOver (H : RealLiftField G) : Prop :=
  ∀ (x : X) (b : B), proj G x (H x b) = b

structure RealConnection (H : RealLiftField G) : Prop where
  right : LiftOver G H
  smooth : ∀ (c : Coord G) (U : Set (B × V)), IsOpen U → U ⊆ c.total.target →
    ∀ b : X → B, ContDiffOn ℝ ∞ (baseComponent G c b) U →
      ContDiffOn ℝ ∞ (fiberComponent G c (fun x => H x (b x))) U

/-- Evaluation of i g_{αβ̄} dz^α ∧ dż^β on two real fiber velocities. -/
def fiberWedge {κ : Type} [Fintype κ] (Z : Module.Basis κ ℂ V)
    (g : κ → κ → ℂ) (u v : V) : ℂ :=
  ∑ a, ∑ b, Complex.I * g a b *
    (Z.coord a u * conj (Z.coord b v) - Z.coord a v * conj (Z.coord b u))

def Presents (Ω : VerticalForms G) (c : Coord G) {κ : Type} [Fintype κ]
    (Z : Module.Basis κ ℂ V) (g : B × V → κ → κ → ℂ) : Prop :=
  ∀ (x : X), x ∈ c.total.source → ∀ k l : Vert G x,
    ((Ω x k l : ℝ) : ℂ) = fiberWedge Z (g (c.total x))
      (fiberD c.total x k.val) (fiberD c.total x l.val)

/-- Vertical closedness is the cyclic formula for the exterior derivative
in fixed fiber-coordinate directions. -/
structure MetricCoefficients (c : Coord G) {κ : Type} [Fintype κ]
    (Z : Module.Basis κ ℂ V) (g : B × V → κ → κ → ℂ) : Prop where
  smooth : ∀ a b, ContDiffOn ℝ ∞ (fun w => g w a b) c.total.target
  hermitian : ∀ w ∈ c.total.target, ∀ a b, conj (g w a b) = g w b a
  closed : ∀ w ∈ c.total.target, ∀ r s t : V,
    fderiv ℝ (fun y => fiberWedge Z (g y) s t) w (0, r) +
    fderiv ℝ (fun y => fiberWedge Z (g y) t r) w (0, s) +
    fderiv ℝ (fun y => fiberWedge Z (g y) r s) w (0, t) = 0

structure FiberKahler (Ω : VerticalForms G) : Prop where
  skew : ∀ (x : X) (k l : Vert G x), Ω x k l = -Ω x l k
  positive : ∀ (x : X) (k : Vert G x), k ≠ 0 → 0 < Ω x k (G.J x k)
  invariant : ∀ (x : X) (k l : Vert G x),
    Ω x (G.J x k) (G.J x l) = Ω x k l
  charts : ∀ (c : Coord G) (κ : Type) [Fintype κ] (Z : Module.Basis κ ℂ V),
    ∃ g : B × V → κ → κ → ℂ,
      MetricCoefficients G c Z g ∧ Presents G Ω c Z g

def Restricts (Ω : VerticalForms G) (W : RealForms G) : Prop :=
  ∀ (x : X) (k l : Vert G x), W x k.val l.val = Ω x k l

def FiberOrthogonal (W : RealForms G) (x : X) (u : Tan G x) : Prop :=
  ∀ k : Vert G x, W x u k.val = 0

structure OrthogonalLift (W : RealForms G) (H : RealLiftField G) : Prop where
  right : LiftOver G H
  perpendicular : ∀ x b, FiberOrthogonal G W x (H x b)

private lemma orthUnique (Ω : VerticalForms G) (W : RealForms G)
    (r : Restricts G Ω W) (x : X) {u v : Tan G x}
    (hp : proj G x u = proj G x v)
    (hu : FiberOrthogonal G W x u) (hv : FiberOrthogonal G W x v) : u = v := by
  let k : Vert G x := ⟨u - v, by
    change proj G x (u - v) = 0
    rw [map_sub, hp, sub_self]⟩
  have h : Ω x k = 0 := by
    apply LinearMap.ext
    intro l
    change Ω x k l = 0
    rw [← r x k l]
    change W x (u - v) l.val = 0
    rw [map_sub, LinearMap.sub_apply, hu l, hv l, sub_self]
  have hk : k = 0 := (Ω x).injective (h.trans (map_zero (Ω x)).symm)
  exact sub_eq_zero.mp (congrArg (fun l : Vert G x => l.val) hk)

/-- Subtract the vertical vector dual to the vertical restriction of
ι_u ω. Uniqueness makes the resulting lift real linear and independent
of the initial representative. -/
private theorem orthExists (d : DbarField G) (hd : Operator G d)
    (Ω : VerticalForms G) (W : RealForms G) (r : Restricts G Ω W) :
    ∃ L : RealLiftField G, OrthogonalLift G W L ∧
      ∀ H : RealLiftField G, OrthogonalLift G W H → H = L := by
  have aux (x : X) (b : B) :
      ∃ u : Tan G x, proj G x u = b ∧ FiberOrthogonal G W x u := by
    obtain ⟨z, hz, _⟩ := hd.over x b
    have ez : z = vec (vr z) (vi z) := by apply vec_ext <;> rfl
    rw [ez] at hz
    have hp : proj G x (vr z) = b := congrArg vr hz
    let φ : Vert G x →ₗ[ℝ] ℝ := (W x (vr z)).comp (proj G x).ker.subtype
    let k := (Ω x).symm φ
    have hk : Ω x k = φ := (Ω x).apply_symm_apply φ
    have hk0 : proj G x k.val = 0 := k.property
    refine ⟨vr z - k.val, ?_, ?_⟩
    · rw [map_sub, hp, hk0, sub_zero]
    · intro l
      rw [map_sub, LinearMap.sub_apply, r x k l, hk]
      exact sub_self (φ l)
  let t := fun (x : X) (b : B) => (aux x b).choose
  have ht (x : X) (b : B) : proj G x (t x b) = b ∧ FiberOrthogonal G W x (t x b) :=
    (aux x b).choose_spec
  let L : RealLiftField G := fun x =>
    { toFun := t x
      map_add' := by
        intro a b
        apply orthUnique G Ω W r x (u := t x (a + b)) (v := t x a + t x b)
        · rw [(ht x (a + b)).1, map_add, (ht x a).1, (ht x b).1]
        · exact (ht x (a + b)).2
        · intro k
          rw [map_add, LinearMap.add_apply, (ht x a).2 k, (ht x b).2 k, add_zero]
      map_smul' := by
        intro a b
        change t x (a • b) = a • t x b
        apply orthUnique G Ω W r x
        · rw [(ht x (a • b)).1, map_smul, (ht x b).1]
        · exact (ht x (a • b)).2
        · intro k
          rw [map_smul, LinearMap.smul_apply, (ht x b).2 k, smul_zero] }
  have hl : OrthogonalLift G W L :=
    ⟨fun x b => (ht x b).1, fun x b => (ht x b).2⟩
  refine ⟨L, hl, ?_⟩
  intro H hH
  funext x
  apply LinearMap.ext
  intro b
  exact orthUnique G Ω W r x ((hH.right x b).trans (hl.right x b).symm)
    (hH.perpendicular x b) (hl.perpendicular x b)

/-- The (0,1) part of the complexified lift, modulo vertical (0,1)
vectors, is the specified Dolbeault operator. The displayed vector is
the complexification of H applied to incl01 b. -/
def Induces (d : DbarField G) (H : RealLiftField G) : Prop :=
  ∀ (x : X) (b : B),
    (vertical01 G x).mkQ (vec (H x b) (H x (Complex.I • b))) = d x b

private lemma inducesIff (d : DbarField G) (A : EndField G)
    (a : Associated G d A) (H : RealLiftField G) (s : LiftOver G H) :
    Induces G d H ↔ ∀ x b, A x (H x b) = H x (Complex.I • b) := by
  constructor
  · intro h x b
    apply pairUnique G d x (a.graph x (H x b))
    constructor
    · rw [s x (Complex.I • b), s x b]
    · rw [s x b, h x b]
  · intro h x b
    rw [← h x b, (a.graph x (H x b)).2, s x b]

/-- The real vertical projection in eq:omega_conn. -/
def projectV (H : RealLiftField G) (s : LiftOver G H) (x : X) :
    Tan G x →ₗ[ℝ] Vert G x where
  toFun u := ⟨u - H x (proj G x u), by
    change proj G x (u - H x (proj G x u)) = 0
    rw [map_sub, s x, sub_self]⟩
  map_add' := by
    intro u v
    apply Subtype.ext
    change u + v - H x (proj G x (u + v)) =
      (u - H x (proj G x u)) + (v - H x (proj G x v))
    rw [map_add, map_add]
    abel
  map_smul' := by
    intro r u
    apply Subtype.ext
    change r • u - H x (proj G x (r • u)) = r • (u - H x (proj G x u))
    rw [map_smul, map_smul, smul_sub]

private lemma projectV_id (H : RealLiftField G) (s : LiftOver G H)
    (x : X) (k : Vert G x) : projectV G H s x k.val = k := by
  apply Subtype.ext
  change k.val - H x (proj G x k.val) = k.val
  have hz : proj G x k.val = 0 := k.property
  rw [hz, map_zero, sub_zero]

private lemma projectV_commutes (d : DbarField G) (A : EndField G)
    (a : Associated G d A) (H : RealLiftField G) (s : LiftOver G H)
    (h : ∀ x b, A x (H x b) = H x (Complex.I • b))
    (x : X) (u : Tan G x) :
    projectV G H s x (A x u) = G.J x (projectV G H s x u) := by
  apply Subtype.ext
  rw [← a.vertical x]
  change A x u - H x (proj G x (A x u)) = A x (u - H x (proj G x u))
  rw [(a.graph x u).1, map_sub, h x]

/-- Complex bilinear extension of a real two-form in the (u+i w)/2
normalization of CVec. -/
def onComplex (W : RealForms G) (x : X) (u v : CVec (Tan G x)) : ℂ :=
  ⟨(W x (vr u) (vr v) - W x (vi u) (vi v)) / 4,
   (W x (vr u) (vi v) + W x (vi u) (vr v)) / 4⟩

def barT (A : EndField G) (x : X) : Set (CVec (Tan G x)) :=
  {z | vi z = A x (vr z)}

def MixedZero (A : EndField G) (W : RealForms G) : Prop :=
  ∀ (x : X) (u v : CVec (Tan G x)),
    u ∈ barT G A x → v ∈ vertical01 G x → onComplex G W x u v = 0

/-- The projection (1+iA)/2 on the complexified tangent. -/
def part01 (A : EndField G) (x : X) (z : CVec (Tan G x)) : CVec (Tan G x) :=
  let u := (2 : ℝ)⁻¹ • (vr z - A x (vi z))
  vec u (A x u)

def component02 (A : EndField G) (W : RealForms G) (x : X)
    (u v : CVec (Tan G x)) : ℂ :=
  onComplex G W x (part01 G A x u) (part01 G A x v)

def ContractionsZero (A : EndField G) (W : RealForms G) : Prop :=
  ∀ (x : X) (v : CVec (Tan G x)), v ∈ vertical01 G x →
    component02 G A W x v = 0

private lemma part01_fixed (d : DbarField G) (A : EndField G)
    (a : Associated G d A) (x : X) (z : CVec (Tan G x))
    (hz : z ∈ barT G A x) : part01 G A x z = z := by
  change vi z = A x (vr z) at hz
  have h : (2 : ℝ)⁻¹ • (vr z - A x (vi z)) = vr z := by
    rw [hz, a.square x, sub_neg_eq_add, smul_add, ← add_smul,
      show (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 by norm_num, one_smul]
  change vec ((2 : ℝ)⁻¹ • (vr z - A x (vi z)))
    (A x ((2 : ℝ)⁻¹ • (vr z - A x (vi z)))) = z
  rw [h]
  apply vec_ext
  · rfl
  · exact hz.symm

private lemma flipZero (W : RealForms G) (hW : RealTwoForm G W)
    (x : X) (u v : CVec (Tan G x)) (h : onComplex G W x u v = 0) :
    onComplex G W x v u = 0 := by
  have e : onComplex G W x v u = -onComplex G W x u v := by
    apply Complex.ext
    · change (W x (vr v) (vr u) - W x (vi v) (vi u)) / 4 =
        -((W x (vr u) (vr v) - W x (vi u) (vi v)) / 4)
      rw [hW.skew x (vr v) (vr u), hW.skew x (vi v) (vi u)]
      ring
    · change (W x (vr v) (vi u) + W x (vi v) (vr u)) / 4 =
        -((W x (vr u) (vi v) + W x (vi u) (vr v)) / 4)
      rw [hW.skew x (vr v) (vi u), hW.skew x (vi v) (vr u)]
      ring
  rw [e, h, neg_zero]

private theorem mixedIffContractions (d : DbarField G) (A : EndField G)
    (a : Associated G d A) (W : RealForms G) (hW : RealTwoForm G W) :
    MixedZero G A W ↔ ContractionsZero G A W := by
  have verticalBar (x : X) (v : CVec (Tan G x)) (hv : v ∈ vertical01 G x) :
      v ∈ barT G A x := by
    obtain ⟨k, hk⟩ : ∃ k : Vert G x, v = vec k.val (G.J x k).val := hv
    subst v
    exact (a.vertical x k).symm
  constructor
  · intro h x v hv
    funext u
    change onComplex G W x (part01 G A x v) (part01 G A x u) = 0
    rw [part01_fixed G d A a x v (verticalBar x v hv)]
    have hu : part01 G A x u ∈ barT G A x := rfl
    exact flipZero G W hW x (part01 G A x u) v (h x _ _ hu hv)
  · intro h x u v hu hv
    have e := congrFun (h x v hv) u
    change onComplex G W x (part01 G A x v) (part01 G A x u) = 0 at e
    rw [part01_fixed G d A a x v (verticalBar x v hv),
      part01_fixed G d A a x u hu] at e
    exact flipZero G W hW x v u e

/-- The mixed condition is precisely preservation of the almost complex
structure by the orthogonal lift. In the reverse implication its imaginary
part proves that the image under A of a horizontal vector is horizontal. -/
private theorem orthogonalCriterion (d : DbarField G) (A : EndField G)
    (a : Associated G d A) (Ω : VerticalForms G) (hΩ : FiberKahler G Ω)
    (W : RealForms G) (r : Restricts G Ω W) (L : RealLiftField G)
    (l : OrthogonalLift G W L) : Induces G d L ↔ MixedZero G A W := by
  rw [inducesIff G d A a L l.right]
  constructor
  · intro h
    have ev (x : X) (u : Tan G x) (k : Vert G x) :
        W x u k.val = Ω x (projectV G L l.right x u) k := by
      rw [← r x (projectV G L l.right x u) k]
      change W x u k.val = W x (u - L x (proj G x u)) k.val
      rw [map_sub, LinearMap.sub_apply, l.perpendicular x (proj G x u) k, sub_zero]
    have jj (x : X) (u : Tan G x) (k : Vert G x) :
        W x (A x u) (G.J x k).val = W x u k.val := by
      rw [ev x (A x u) (G.J x k), ev x u k,
        projectV_commutes G d A a L l.right h x u, hΩ.invariant x]
    intro x u v hu hv
    obtain ⟨k, hk⟩ : ∃ k : Vert G x, v = vec k.val (G.J x k).val := hv
    subst v
    change vi u = A x (vr u) at hu
    have hi := jj x (vr u) (G.J x k)
    rw [G.square x k] at hi
    change W x (A x (vr u)) (-k.val) = W x (vr u) (G.J x k).val at hi
    rw [map_neg] at hi
    apply Complex.ext
    · change (W x (vr u) k.val - W x (vi u) (G.J x k).val) / 4 = 0
      rw [hu, jj x (vr u) k, sub_self, zero_div]
    · change (W x (vr u) (G.J x k).val + W x (vi u) k.val) / 4 = 0
      rw [hu, ← hi, neg_add_cancel, zero_div]
  · intro h x b
    apply orthUnique G Ω W r x
    · rw [(a.graph x (L x b)).1, l.right x b, l.right x (Complex.I • b)]
    · intro k
      have hv : vec k.val (G.J x k).val ∈ vertical01 G x := by
        change ∃ t : Vert G x, vec k.val (G.J x k).val = vec t.val (G.J x t).val
        exact ⟨k, rfl⟩
      have hu : vec (L x b) (A x (L x b)) ∈ barT G A x := rfl
      have hi := congrArg Complex.im (h x _ _ hu hv)
      change (W x (L x b) (G.J x k).val + W x (A x (L x b)) k.val) / 4 = 0 at hi
      rw [l.perpendicular x b (G.J x k), zero_add] at hi
      exact ((div_eq_iff (by norm_num : (4 : ℝ) ≠ 0)).mp hi).trans (zero_mul _)
    · exact l.perpendicular x (Complex.I • b)

/-- Pullback of the fiberwise form by the real vertical projection. -/
def connectionForm (Ω : VerticalForms G) (H : RealLiftField G)
    (s : LiftOver G H) : RealForms G := fun x =>
  let P := projectV G H s x
  { toFun := fun u => (Ω x (P u)).comp P
    map_add' := by
      intro u v
      apply LinearMap.ext
      intro w
      change Ω x (P (u + v)) (P w) = Ω x (P u) (P w) + Ω x (P v) (P w)
      rw [map_add, map_add, LinearMap.add_apply]
    map_smul' := by
      intro t u
      apply LinearMap.ext
      intro w
      change Ω x (P (t • u)) (P w) = t • Ω x (P u) (P w)
      rw [map_smul, map_smul, LinearMap.smul_apply] }

/-- For a real two-form, invariance under A in both arguments is the
real characterization of type (1,1). -/
def TypeEleven (A : EndField G) (η : RealForms G) : Prop :=
  ∀ (x : X) (u v : Tan G x), η x (A x u) (A x v) = η x u v

private theorem verticalSmooth (H : RealLiftField G) (hH : RealConnection G H)
    (c : Coord G) (U : Set (B × V)) (ho : IsOpen U) (hs : U ⊆ c.total.target)
    (u : (x : X) → Tan G x) (hu : InFrame G c U u) :
    InFrame G c U (fun x => (projectV G H hH.right x (u x)).val) := by
  let p : (x : X) → Vert G x := fun x => projectV G H hH.right x (u x)
  let b : X → B := fun x => proj G x (u x)
  constructor
  · have hz : baseComponent G c (fun x => proj G x (p x).val) =
        (fun _ : B × V => (0 : B)) := by
      funext w
      let x := c.total.symm w
      have he : proj G x (p x).val = 0 := (p x).property
      change baseD c.base (f x) (proj G x (p x).val) = 0
      rw [he, map_zero]
    change ContDiffOn ℝ ∞ (baseComponent G c (fun x => proj G x (p x).val)) U
    rw [hz]
    exact contDiffOn_const
  · have ht := hH.smooth c U ho hs b hu.1
    have he : fiberComponent G c (fun x => (p x).val) =
        fiberComponent G c u - fiberComponent G c (fun x => H x (b x)) := by
      funext w
      let x := c.total.symm w
      exact map_sub (fiberD c.total x) (u x) (H x (b x))
    change ContDiffOn ℝ ∞ (fiberComponent G c (fun x => (p x).val)) U
    rw [he]
    exact hu.2.sub ht

private theorem connectionForm_real (Ω : VerticalForms G) (hΩ : FiberKahler G Ω)
    (W : RealForms G) (hW : RealTwoForm G W) (r : Restricts G Ω W)
    (H : RealLiftField G) (hH : RealConnection G H) :
    RealTwoForm G (connectionForm G Ω H hH.right) := by
  constructor
  · intro x u v
    exact hΩ.skew x (projectV G H hH.right x u) (projectV G H hH.right x v)
  · intro c U ho hs u v hu hv
    let P := projectV G H hH.right
    let u' : (x : X) → Tan G x := fun x => (P x (u x)).val
    let v' : (x : X) → Tan G x := fun x => (P x (v x)).val
    have e : (fun w : B × V =>
        connectionForm G Ω H hH.right (c.total.symm w)
          (u (c.total.symm w)) (v (c.total.symm w))) =
        (fun w : B × V =>
          W (c.total.symm w) (u' (c.total.symm w)) (v' (c.total.symm w))) := by
      funext w
      exact (r (c.total.symm w) (P (c.total.symm w) (u (c.total.symm w)))
        (P (c.total.symm w) (v (c.total.symm w)))).symm
    rw [e]
    exact hW.smooth c U ho hs u' v'
      (verticalSmooth G H hH c U ho hs u hu)
      (verticalSmooth G H hH c U ho hs v hv)

/- In an adapted chart a real-linear fiber coefficient F has a complex
linear block and a conjugate-linear block. Expanding the two blocks in a
base basis yields the two sums in each corrected coordinate differential. -/

private def linearBlock (F : B →ₗ[ℝ] ℂ) (b : B) : ℂ :=
  (F b - Complex.I * F (Complex.I • b)) / 2

private def conjugateBlock (F : B →ₗ[ℝ] ℂ) (b : B) : ℂ :=
  (F b + Complex.I * F (Complex.I • b)) / 2

private lemma blockTerm (F : B →ₗ[ℝ] ℂ) (z : ℂ) (b : B) :
    F (z • b) = linearBlock F b * z + conjugateBlock F b * conj z := by
  have ha : z • b = z.re • b + z.im • (Complex.I • b) := by
    calc
      z • b = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) • b :=
        congrArg (fun t : ℂ => t • b) (Complex.re_add_im z).symm
      _ = _ := by rw [add_smul, mul_smul, realAction, realAction]
  have hc : (z.re : ℂ) - (z.im : ℂ) * Complex.I = conj z := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [ha, map_add, map_smul, map_smul,
    ← realAction z.re (F b), ← realAction z.im (F (Complex.I • b)),
    smul_eq_mul, smul_eq_mul]
  calc
    _ = (z.re : ℂ) * F b - (z.im : ℂ) * (Complex.I * Complex.I) *
        F (Complex.I • b) := by rw [Complex.I_mul_I]; ring
    _ = linearBlock F b * ((z.re : ℂ) + (z.im : ℂ) * Complex.I) +
        conjugateBlock F b * ((z.re : ℂ) - (z.im : ℂ) * Complex.I) := by
      unfold linearBlock conjugateBlock
      ring
    _ = _ := by rw [Complex.re_add_im, hc]

private lemma blockExpansion {ι : Type} [Fintype ι] (e : Module.Basis ι ℂ B)
    (F : B →ₗ[ℝ] ℂ) (b : B) :
    F b = (∑ i, linearBlock F (e i) * e.coord i b) +
      (∑ i, conjugateBlock F (e i) * conj (e.coord i b)) := by
  calc
    F b = F (∑ i, e.coord i b • e i) := congrArg F (e.sum_repr b).symm
    _ = _ := by
      rw [map_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      exact blockTerm F (e.coord i b) (e i)

section Coordinates

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private def slope (H : RealLiftField G) (c : Coord G) (x : X)
    (hx : x ∈ c.total.source) (Z : Module.Basis κ ℂ V) (a : κ) : B →ₗ[ℝ] ℂ :=
  let D : Tan G x →ₗ[ℝ] V := fiberD c.total x
  ((Z.coord a).restrictScalars ℝ).comp
    (D.comp ((H x).comp ((baseFrame G c x hx).symm.toLinearMap.restrictScalars ℝ)))

/-- Γ_i^α is read from the (1,0) lift of the base-frame vector. -/
def gamma10 (H : RealLiftField G) (c : Coord G) (x : X)
    (hx : x ∈ c.total.source) (Z : Module.Basis κ ℂ V) (a : κ) (b : B) : ℂ :=
  let t := (baseFrame G c x hx).symm b
  Z.coord a (readCoord (fiberD c.total x)
    (vec (H x t) (-(H x (Complex.I • t)))))

/-- Γ_{ī}^α is read from the (0,1) lift in the same frame. -/
def gamma01 (H : RealLiftField G) (c : Coord G) (x : X)
    (hx : x ∈ c.total.source) (Z : Module.Basis κ ℂ V) (a : κ) (b : B) : ℂ :=
  let t := (baseFrame G c x hx).symm b
  Z.coord a (readCoord (fiberD c.total x)
    (vec (H x t) (H x (Complex.I • t))))

private lemma gamma10_slope (H : RealLiftField G) (c : Coord G) (x : X)
    (hx : x ∈ c.total.source) (Z : Module.Basis κ ℂ V) (a : κ) (b : B) :
    gamma10 G H c x hx Z a b = linearBlock (slope G H c x hx Z a) b := by
  let e := baseFrame G c x hx
  let D : Tan G x →ₗ[ℝ] V := fiberD c.total x
  change Z.coord a ((2 : ℂ)⁻¹ • (D (H x (e.symm b)) +
      Complex.I • D (-(H x (Complex.I • e.symm b))))) =
    (Z.coord a (D (H x (e.symm b))) -
      Complex.I * Z.coord a (D (H x (e.symm (Complex.I • b))))) / 2
  simp only [map_smul, map_add, map_neg, smul_eq_mul]
  ring

private lemma gamma01_slope (H : RealLiftField G) (c : Coord G) (x : X)
    (hx : x ∈ c.total.source) (Z : Module.Basis κ ℂ V) (a : κ) (b : B) :
    gamma01 G H c x hx Z a b = conjugateBlock (slope G H c x hx Z a) b := by
  let e := baseFrame G c x hx
  let D : Tan G x →ₗ[ℝ] V := fiberD c.total x
  change Z.coord a ((2 : ℂ)⁻¹ • (D (H x (e.symm b)) +
      Complex.I • D (H x (Complex.I • e.symm b)))) =
    (Z.coord a (D (H x (e.symm b))) +
      Complex.I * Z.coord a (D (H x (e.symm (Complex.I • b))))) / 2
  simp only [map_smul, map_add, smul_eq_mul]
  ring

/-- dz^α minus the two horizontal coefficient sums. -/
def theta (H : RealLiftField G) (c : Coord G) (x : X) (hx : x ∈ c.total.source)
    (e : Module.Basis ι ℂ B) (Z : Module.Basis κ ℂ V) (a : κ) (u : Tan G x) : ℂ :=
  Z.coord a (fiberD c.total x u) -
    (∑ i, gamma10 G H c x hx Z a (e i) * e.coord i (baseFrame G c x hx (proj G x u))) -
    (∑ i, gamma01 G H c x hx Z a (e i) *
      conj (e.coord i (baseFrame G c x hx (proj G x u))))

/-- The barred coefficients interchange the two blocks under conjugation
because the original connection is real. -/
def thetaBar (H : RealLiftField G) (c : Coord G) (x : X) (hx : x ∈ c.total.source)
    (e : Module.Basis ι ℂ B) (Z : Module.Basis κ ℂ V) (a : κ) (u : Tan G x) : ℂ :=
  conj (Z.coord a (fiberD c.total x u)) -
    (∑ i, conj (gamma01 G H c x hx Z a (e i)) *
      e.coord i (baseFrame G c x hx (proj G x u))) -
    (∑ i, conj (gamma10 G H c x hx Z a (e i)) *
      conj (e.coord i (baseFrame G c x hx (proj G x u))))

private lemma thetaBar_eq (H : RealLiftField G) (c : Coord G) (x : X)
    (hx : x ∈ c.total.source) (e : Module.Basis ι ℂ B) (Z : Module.Basis κ ℂ V)
    (a : κ) (u : Tan G x) :
    thetaBar G H c x hx e Z a u = conj (theta G H c x hx e Z a u) := by
  have cj (w : ℂ) : conj (conj w) = w := star_star w
  unfold thetaBar theta
  simp only [map_sub, map_sum, map_mul, cj]
  abel

private lemma theta_eq (H : RealLiftField G) (s : LiftOver G H)
    (c : Coord G) (x : X) (hx : x ∈ c.total.source)
    (e : Module.Basis ι ℂ B) (Z : Module.Basis κ ℂ V) (a : κ) (u : Tan G x) :
    theta G H c x hx e Z a u =
      Z.coord a (fiberD c.total x (projectV G H s x u).val) := by
  have he := blockExpansion e (slope G H c x hx Z a)
    (baseFrame G c x hx (proj G x u))
  have hs (b : B) : slope G H c x hx Z a (baseFrame G c x hx b) =
      Z.coord a (fiberD c.total x (H x b)) := by
    change Z.coord a (fiberD c.total x
      (H x ((baseFrame G c x hx).symm (baseFrame G c x hx b)))) = _
    rw [LinearEquiv.symm_apply_apply]
  rw [hs] at he
  change theta G H c x hx e Z a u =
    Z.coord a (fiberD c.total x (u - H x (proj G x u)))
  rw [map_sub, map_sub, he]
  simp only [theta, gamma10_slope, gamma01_slope]
  abel

/-- The wedge identity is evaluated on arbitrary real tangent vectors,
which determine the complexified form uniquely. -/
def LocalFormula (η : RealForms G) (H : RealLiftField G) (c : Coord G)
    (e : Module.Basis ι ℂ B) (Z : Module.Basis κ ℂ V)
    (g : B × V → κ → κ → ℂ) : Prop :=
  ∀ (x : X) (hx : x ∈ c.total.source) (u v : Tan G x),
    ((η x u v : ℝ) : ℂ) =
      ∑ a, ∑ b, Complex.I * g (c.total x) a b *
        (theta G H c x hx e Z a u * thetaBar G H c x hx e Z b v -
         theta G H c x hx e Z a v * thetaBar G H c x hx e Z b u)

private theorem localFormula_of_presentation (Ω : VerticalForms G)
    (H : RealLiftField G) (s : LiftOver G H) (c : Coord G)
    (e : Module.Basis ι ℂ B) (Z : Module.Basis κ ℂ V)
    (g : B × V → κ → κ → ℂ) (hg : Presents G Ω c Z g) :
    LocalFormula G (connectionForm G Ω H s) H c e Z g := by
  intro x hx u v
  change ((Ω x (projectV G H s x u) (projectV G H s x v) : ℝ) : ℂ) = _
  rw [hg x hx]
  simp only [fiberWedge, thetaBar_eq, theta_eq G H s]

end Coordinates

/-- Lemma 4.6. The first two unique objects are the almost complex
structure associated to d and the horizontal lift determined by W.
The two equivalences give the mixed vanishing test and the contraction
test. For every compatible real connection the last assertion gives the
real smooth form, its fiber restriction, type (1,1), and the complete
local wedge expression in every adapted coordinate frame. -/
theorem omegaCompatibleDbar (d : DbarField G) (hd : Operator G d)
    (Ω : VerticalForms G) (hΩ : FiberKahler G Ω)
    (W : RealForms G) (hW : RealTwoForm G W) (r : Restricts G Ω W) :
    ∃ A : EndField G, Associated G d A ∧
      (∀ C : EndField G, Associated G d C → C = A) ∧
      (∃ L : RealLiftField G, OrthogonalLift G W L ∧
        (∀ M : RealLiftField G, OrthogonalLift G W M → M = L) ∧
        (Induces G d L ↔ MixedZero G A W) ∧
        (Induces G d L ↔ ContractionsZero G A W)) ∧
      ∀ (H : RealLiftField G) (hH : RealConnection G H), Induces G d H →
        let η := connectionForm G Ω H hH.right
        RealTwoForm G η ∧ Restricts G Ω η ∧ TypeEleven G A η ∧
        ∀ (c : Coord G) (ι κ : Type) [Fintype ι] [Fintype κ]
          (e : Module.Basis ι ℂ B) (Z : Module.Basis κ ℂ V),
          (∃ g : B × V → κ → κ → ℂ,
            MetricCoefficients G c Z g ∧ Presents G Ω c Z g ∧
            LocalFormula G η H c e Z g) ∧
          (∀ g : B × V → κ → κ → ℂ,
            Presents G Ω c Z g → LocalFormula G η H c e Z g) := by
  obtain ⟨A, a, ua⟩ := associatedExists G d hd
  obtain ⟨L, l, ul⟩ := orthExists G d hd Ω W r
  have test := orthogonalCriterion G d A a Ω hΩ W r L l
  refine ⟨A, a, ua, ⟨L, l, ul, test,
    test.trans (mixedIffContractions G d A a W hW)⟩, ?_⟩
  intro H hH hi
  have h := (inducesIff G d A a H hH.right).mp hi
  refine ⟨connectionForm_real G Ω hΩ W hW r H hH, ?_, ?_, ?_⟩
  · intro x k m
    change Ω x (projectV G H hH.right x k.val) (projectV G H hH.right x m.val) = Ω x k m
    rw [projectV_id G H hH.right x k, projectV_id G H hH.right x m]
  · intro x u v
    change Ω x (projectV G H hH.right x (A x u))
      (projectV G H hH.right x (A x v)) =
      Ω x (projectV G H hH.right x u) (projectV G H hH.right x v)
    rw [projectV_commutes G d A a H hH.right h x u,
      projectV_commutes G d A a H hH.right h x v, hΩ.invariant x]
  · intro c ι κ fi fk e Z
    obtain ⟨g, hg, hp⟩ := hΩ.charts c κ Z
    have formula (t : B × V → κ → κ → ℂ) (ht : Presents G Ω c Z t) :
        LocalFormula G (connectionForm G Ω H hH.right) H c e Z t :=
      localFormula_of_presentation G Ω H hH.right c e Z t ht
    exact ⟨⟨g, hg, hp, formula g hp⟩, formula⟩

end NzLean.RelativelyKahlerFibrations.Compatibility46

end
