import NonlinearBKNMorphism.Geometry.Energy.HiggsCocycles

/-!
First-order principal Higgs structures in the fixed-curve proof of
Li–Sheng, near line 2749. The relative principal structure is given
by its horizontal graph over the antiholomorphic tangent direction.
The graph is recovered from its lift of the unit direction. Pullback
compares these graphs and the inverse adjoint action on the Higgs field.
-/

noncomputable section

open Complex LieAlgebra Filter Set
open scoped Topology ContDiff Classical

namespace ComplexFiberBundle.Geometry.Energy.HiggsJets

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable {G L : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
  {X ι Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {j : CurveAtlas X ι} {C : GroupFrame G L n} {P : Principal C j Y}
  {H : FixedPair P}

/-- Ordinary and nilpotent coefficients of multiplication in ℂ[ε]/(ε²). -/
def dualMul (x y : ℂ × ℂ) : ℂ × ℂ :=
  (x.1 * y.1, x.2 * y.1 + x.1 * y.2)

theorem epsilon_squared : dualMul (0, 1) (0, 1) = (0, 0) := by
  simp only [dualMul, zero_mul, mul_zero, add_zero]

def dualScale (c : ℂ × ℂ) (x : L × L) : L × L :=
  (c.1 • x.1, c.2 • x.1 + c.1 • x.2)

theorem dualScale_mul (r s : ℂ × ℂ) (x : L × L) :
    dualScale (dualMul r s) x = dualScale r (dualScale s x) := by
  simp only [dualScale, dualMul, add_smul, mul_smul, smul_add, add_assoc]

def dualBracket (x y : L × L) : L × L :=
  (⁅x.1, y.1⁆, ⁅x.2, y.1⁆ + ⁅x.1, y.2⁆)

theorem dualBracket_scale (c : ℂ × ℂ) (x y : L × L) :
    dualBracket (dualScale c x) y = dualScale c (dualBracket x y) ∧
    dualBracket x (dualScale c y) = dualScale c (dualBracket x y) := by
  constructor
  · simp only [dualBracket, dualScale, add_lie, smul_lie, smul_add, add_assoc]
  · apply Prod.ext
    · simp only [dualBracket, dualScale, lie_smul]
    · simp only [dualBracket, dualScale, lie_add, lie_smul, smul_add]
      exact add_left_comm _ _ _

theorem adjoint_variation (b a v : L) :
    dualBracket ((0 : L), b) (a, v) = (0, ⁅b, a⁆) := by
  simp only [dualBracket, zero_lie, add_zero]

theorem induced_bracket (C : GroupFrame G L n) (b a v : L) (l : L →ₗ[ℂ] ℂ) :
    l (dualBracket ((0 : L), b) (a, v)).2 =
      fderiv ℂ (orbitIn C.c C.B a l) 0 (C.B.equivFun b) := by
  obtain ⟨D, hD, h⟩ := C.lie a l
  rw [adjoint_variation, hD.fderiv]
  exact (h b).symm

/-- The horizontal distribution in a reference principal frame. Its
projection to a base (0,1) vector is bijective, it is closed under
dual scalars, and reduction gives the reference horizontal lift. -/
structure Plane (ι L : Type*) [LieRing L] [LieAlgebra ℂ L] where
  line : ι → ℂ → (ℂ × ℂ) → (L × L) → Prop
  project : ∀ i z c, ∃! v, line i z c v
  homogeneous : ∀ i z c v, line i z c v → ∀ r,
    line i z (dualMul r c) (dualScale r v)
  special : ∀ i z v, line i z (1, 0) v → v.1 = 0

namespace Plane

variable (D : Plane ι L)

def lift (i : ι) (z : ℂ) : L × L :=
  Classical.choose (D.project i z (1, 0)).exists

theorem lift_mem (i : ι) (z : ℂ) : D.line i z (1, 0) (D.lift i z) :=
  Classical.choose_spec (D.project i z (1, 0)).exists

def beta : Table ι L := fun i z => -(D.lift i z).2

def connection (i : ι) (z : ℂ) : L × L := -D.lift i z

theorem lift_eq (i : ι) (z : ℂ) : D.lift i z = ((0 : L), -D.beta i z) := by
  apply Prod.ext
  · exact D.special i z _ (D.lift_mem i z)
  · change (D.lift i z).2 = -(-(D.lift i z).2)
    rw [neg_neg]

theorem connection_eq (i : ι) (z : ℂ) : D.connection i z = (0, D.beta i z) := by
  unfold connection
  rw [D.lift_eq]
  apply Prod.ext
  · exact neg_zero
  · exact neg_neg _

/-- The graph property derives the affine coordinate of every relative
operator from its horizontal distribution. -/
theorem equation (i : ι) (z : ℂ) (c : ℂ × ℂ) (v : L × L) :
    D.line i z c v ↔ v = (0, -(c.1 • D.beta i z)) := by
  obtain ⟨r, s⟩ := c
  have h := D.homogeneous i z (1, 0) _ (D.lift_mem i z) (r, s)
  rw [D.lift_eq] at h
  have hm : D.line i z (r, s) (0, -(r • D.beta i z)) := by
    simpa only [dualMul, dualScale, mul_one, mul_zero, add_zero,
      smul_zero, zero_add, smul_neg] using h
  constructor
  · intro hv
    exact (D.project i z (r, s)).unique hv hm
  · intro e
    rw [e]
    exact hm

theorem additive (i : ι) (z : ℂ) (c d : ℂ × ℂ) (v w : L × L)
    (hv : D.line i z c v) (hw : D.line i z d w) : D.line i z (c + d) (v + w) := by
  rw [D.equation] at hv hw ⊢
  rw [hv, hw]
  apply Prod.ext
  · exact zero_add _
  · change -(c.1 • D.beta i z) + -(d.1 • D.beta i z) = -((c.1 + d.1) • D.beta i z)
    rw [add_smul]
    abel

def ofTable (b : Table ι L) : Plane ι L where
  line := fun i z c v => v = (0, -(c.1 • b i z))
  project := by
    intro i z c
    exact ⟨_, rfl, fun _ h => h⟩
  homogeneous := by
    intro i z c v hv r
    change v = (0, -(c.1 • b i z)) at hv
    subst v
    simp only [dualScale, dualMul, smul_zero, zero_add, smul_neg, mul_smul]
  special := by
    intro i z v hv
    change v = (0, -((1 : ℂ) • b i z)) at hv
    rw [hv]

theorem ofTable_beta (b : Table ι L) : (ofTable b).beta = b := by
  funext i z
  have h := (ofTable b).lift_mem i z
  change (ofTable b).lift i z = (0, -((1 : ℂ) • b i z)) at h
  change -((ofTable b).lift i z).2 = b i z
  rw [h]
  simp only [one_smul, neg_neg]

theorem ext {D E : Plane ι L} (h : D.beta = E.beta) : D = E := by
  have e : D.line = E.line := by
    funext i z c v
    apply propext
    rw [D.equation, E.equation, h]
  cases D with
  | mk f a b c =>
    cases E with
    | mk g d k m =>
      change f = g at e
      subst g
      rfl

/-- The pullback of a horizontal graph by a section whose vertical
Dolbeault velocity is εd. The ordinary connection coefficient vanishes
in the reference frame. -/
theorem transport_iff (E : Plane ι L) (i : ι) (z : ℂ) (d : L) :
    (∀ c v, E.line i z c v ↔ D.line i z c (v + dualScale c (0, d))) ↔
      d = E.beta i z - D.beta i z := by
  constructor
  · intro h
    have h0 := E.lift_mem i z
    rw [E.lift_eq] at h0
    have k := (h (1, 0) _).mp h0
    rw [D.equation] at k
    have e := congrArg Prod.snd k
    change -E.beta i z + ((0 : ℂ) • (0 : L) + (1 : ℂ) • d) =
      -((1 : ℂ) • D.beta i z) at e
    rw [smul_zero, zero_add, one_smul, one_smul] at e
    calc
      d = E.beta i z + (-E.beta i z + d) := by abel
      _ = _ := by rw [e, sub_eq_add_neg]
  · intro h c v
    rw [E.equation, D.equation]
    have k : ((0 : L), -(c.1 • D.beta i z)) =
        ((0 : L), -(c.1 • E.beta i z)) + dualScale c (0, d) := by
      apply Prod.ext
      · change (0 : L) = 0 + c.1 • (0 : L)
        rw [smul_zero, zero_add]
      · change -(c.1 • D.beta i z) =
          -(c.1 • E.beta i z) + (c.2 • (0 : L) + c.1 • d)
        rw [smul_zero, zero_add, h, smul_sub]
        abel
    rw [k]
    constructor
    · intro e
      rw [e]
    · intro e
      exact add_right_cancel e

end Plane

/-- Right multiplication on dual group points in the tangent chart.
GroupFrame.right_jet_velocity computes its second component. -/
def jetProduct (C : GroupFrame G L n) (a b : G × L) : G × L :=
  (a.1 * b.1, C.Ad b.1⁻¹ a.2 + b.2)

/-- An arbitrary equivariant map of a principal dual fiber reducing
to the identity. Invertibility follows from the exponential formula. -/
structure FiberMap (C : GroupFrame G L n) where
  run : G × L → G × L
  reduce : ∀ p, (run p).1 = p.1
  equiv : ∀ p q, run (jetProduct C p q) = jetProduct C (run p) q

namespace FiberMap

variable (g : FiberMap C)

def velocity : L := (g.run (1, 0)).2

theorem expansion (p : G × L) : g.run p = (p.1, C.Ad p.1⁻¹ g.velocity + p.2) := by
  have h := g.equiv (1, 0) p
  have e : jetProduct C (1, 0) p = p := by
    obtain ⟨a, x⟩ := p
    simp only [jetProduct, one_mul, map_zero, zero_add]
  rw [e] at h
  rw [h]
  change ((g.run (1, 0)).1 * p.1, C.Ad p.1⁻¹ (g.run (1, 0)).2 + p.2) = _
  rw [g.reduce]
  simp only [one_mul, velocity]

def exponential (C : GroupFrame G L n) (u : L) : FiberMap C where
  run := fun p => (p.1, C.Ad p.1⁻¹ u + p.2)
  reduce := by intro p; rfl
  equiv := by
    rintro ⟨a, x⟩ ⟨b, y⟩
    simp only [jetProduct, mul_inv_rev, C.Ad_mul, map_add, add_assoc]

theorem velocity_exp (C : GroupFrame G L n) (u : L) :
    (exponential C u).velocity = u := by
  change C.Ad (1 : G)⁻¹ u + 0 = u
  rw [inv_one, C.Ad_one, add_zero]

theorem exp_velocity : exponential C g.velocity = g := by
  have e : (exponential C g.velocity).run = g.run := funext (fun p => (g.expansion p).symm)
  cases g with
  | mk f a b =>
    generalize exponential C (FiberMap.velocity (C := C) ⟨f, a, b⟩) = k at e ⊢
    cases k with
    | mk h d m =>
      change h = f at e
      subst h
      rfl

theorem exp_comp (C : GroupFrame G L n) (u v : L) (p : G × L) :
    (exponential C u).run ((exponential C v).run p) =
      (exponential C (u + v)).run p := by
  simp only [exponential, map_add, add_assoc]

theorem exp_inverse (C : GroupFrame G L n) (u : L) (p : G × L) :
    (exponential C (-u)).run ((exponential C u).run p) = p := by
  rw [exp_comp, neg_add_cancel]
  obtain ⟨a, x⟩ := p
  simp only [exponential, map_zero, zero_add]

end FiberMap

abbrev GaugeTable (C : GroupFrame G L n) (ι : Type*) := ι → ℂ → FiberMap C

def speed (g : GaugeTable C ι) : Table ι L := fun i z => (g i z).velocity

def expTable (C : GroupFrame G L n) (u : Table ι L) : GaugeTable C ι :=
  fun i z => FiberMap.exponential C (u i z)

theorem speed_exp (C : GroupFrame G L n) (u : Table ι L) : speed (expTable C u) = u := by
  funext i z
  exact FiberMap.velocity_exp C (u i z)

theorem exp_speed (g : GaugeTable C ι) : expTable C (speed g) = g := by
  funext i z
  exact (g i z).exp_velocity

/-- Local relative principal structure and dual Higgs tensor with
identified special fiber. No linearized equation is part of these data. -/
structure LocalJet (H : FixedPair P) where
  D : Plane ι L
  F : ι → ℂ → L × L
  marked : ∀ i z, (F i z).1 = H.phi i z

def LocalJet.coeff (Q : LocalJet H) : Coeff ι L :=
  (Q.D.beta, fun i z => (Q.F i z).2)

/-- The relative holomorphicity equation and the two pure exterior
equations, evaluated on arbitrary tangent vectors of the complex curve. -/
structure SolvesAt (Q : LocalJet H) (x : X) : Prop where
  beta : FormAt P star Q.coeff.1 x
  psi : FormAt P id Q.coeff.2 x
  mixed : ∀ i, x ∈ (j.e i).source →
    let z := j.e i x
    let b := dualBracket (Q.D.connection i z) (Q.F i z)
    DbarAt (fun w => (Q.F i w).1) z (-b.1) ∧
      DbarAt (fun w => (Q.F i w).2) z (-b.2)
  pure : ∀ i, x ∈ (j.e i).source →
    ∀ (l : (L × L) →ₗ[ℂ] ℂ) (s t : ℂ),
      let z := j.e i x
      let a := Q.D.connection i
      let f := Q.F i z
      (star s * star t - star t * star s) •
        (dscalar (fun w => l (a w)) z + l (dualBracket (a z) (a z)) / 2) = 0 ∧
      (s * t - t * s) • l (dualBracket f f) = 0

theorem pure_alternation (r : ℂ → ℂ) (c s t : ℂ) :
    (r s * r t - r t * r s) • c = 0 := by
  rw [mul_comm (r s) (r t), sub_self, zero_smul]

theorem solves_iff (Q : LocalJet H) (x : X) : SolvesAt Q x ↔ ClosedAt H Q.coeff x := by
  constructor
  · intro h
    refine ⟨h.beta, h.psi, ?_⟩
    intro i hi
    have k := (h.mixed i hi).2
    simpa only [LocalJet.coeff, Plane.connection_eq, dualBracket, Q.marked,
      zero_lie, add_zero] using k
  · intro h
    refine ⟨h.beta, h.psi, ?_, ?_⟩
    · intro i hi
      simp only [Plane.connection_eq, dualBracket, Q.marked, zero_lie, add_zero, neg_zero]
      refine ⟨?_, h.closed i hi⟩
      intro l
      rw [map_zero]
      exact ScalarBar.ofHol (H.hol x i hi l)
    · intro i hi l s t
      constructor
      · exact pure_alternation star _ s t
      · exact pure_alternation id _ s t

/-- Differential of inverse conjugation, without substituting the
bracket identity into the definition of pullback. -/
def inverseAdjoint (C : GroupFrame G L n) (u : L) (a b : L × L) : Prop :=
  b.1 = a.1 ∧ ∀ l : L →ₗ[ℂ] ℂ, l (b.2 - a.2) =
    fderiv ℂ (orbitIn C.c C.B a.1 l) 0 (C.B.equivFun (-u))

theorem inverseAdjoint_iff (C : GroupFrame G L n) (u : L) (a b : L × L) :
    inverseAdjoint C u a b ↔ b.1 = a.1 ∧ b.2 - a.2 = ⁅a.1, u⁆ := by
  have e (l : L →ₗ[ℂ] ℂ) :
      fderiv ℂ (orbitIn C.c C.B a.1 l) 0 (C.B.equivFun (-u)) = l ⁅a.1, u⁆ := by
    obtain ⟨D, hD, h⟩ := C.lie a.1 l
    rw [hD.fderiv, h (-u), neg_lie, flip_lie]
  unfold inverseAdjoint
  refine and_congr Iff.rfl ?_
  constructor
  · intro h
    exact separate (fun l => (h l).trans (e l))
  · intro h l
    rw [h, e]

def Acts (g : GaugeTable C ι) (Q R : LocalJet H) (x : X) : Prop :=
  ∀ i, x ∈ (j.e i).source → ∃ d : L,
    DbarAt (speed g i) (j.e i x) d ∧
    (∀ c v, R.D.line i (j.e i x) c v ↔
      Q.D.line i (j.e i x) c (v + dualScale c (0, d))) ∧
    inverseAdjoint C (speed g i (j.e i x)) (Q.F i (j.e i x)) (R.F i (j.e i x))

theorem acts_iff (g : GaugeTable C ι) (Q R : LocalJet H) (x : X) :
    Acts g Q R x ↔ Move H Q.coeff R.coeff (speed g) x := by
  constructor
  · intro h i hi
    obtain ⟨d, hd, he, hf⟩ := h i hi
    have e := (Q.D.transport_iff R.D i (j.e i x) d).mp he
    rw [e] at hd
    rw [inverseAdjoint_iff, Q.marked, R.marked] at hf
    exact ⟨hd, hf.2⟩
  · intro h i hi
    obtain ⟨hb, hp⟩ := h i hi
    refine ⟨R.D.beta i (j.e i x) - Q.D.beta i (j.e i x), hb,
      (Q.D.transport_iff R.D i (j.e i x) _).mpr rfl, ?_⟩
    rw [inverseAdjoint_iff, Q.marked, R.marked]
    exact ⟨rfl, hp⟩

/-- The global relative structure in a smooth splitting of the fixed
principal bundle. -/
structure Deformation (H : FixedPair P) where
  jet : LocalJet H
  offB : Off j jet.coeff.1
  offF : Off j jet.coeff.2
  integrable : ∀ x, SolvesAt jet x

def coefficients (Q : Deformation H) : Cycle H :=
  ⟨Q.jet.coeff, Q.offB, Q.offF, fun x => (solves_iff Q.jet x).mp (Q.integrable x)⟩

def makeJet (H : FixedPair P) (v : Coeff ι L) : LocalJet H where
  D := Plane.ofTable v.1
  F := fun i z => (H.phi i z, v.2 i z)
  marked := by intro i z; rfl

theorem makeJet_coeff (H : FixedPair P) (v : Coeff ι L) : (makeJet H v).coeff = v :=
  Prod.ext (Plane.ofTable_beta v.1) rfl

def assemble (v : Cycle H) : Deformation H where
  jet := makeJet H v.val
  offB := by rw [makeJet_coeff]; exact v.offB
  offF := by rw [makeJet_coeff]; exact v.offF
  integrable := by
    intro x
    rw [solves_iff, makeJet_coeff]
    exact v.good x

theorem coefficients_assemble (v : Cycle H) : coefficients (assemble v) = v :=
  cycle_ext (makeJet_coeff H v.val)

theorem localJet_ext {Q R : LocalJet H} (h : Q.coeff = R.coeff) : Q = R := by
  have hd : Q.D = R.D := Plane.ext (congrArg Prod.fst h)
  have hf : Q.F = R.F := by
    funext i z
    apply Prod.ext
    · exact (Q.marked i z).trans (R.marked i z).symm
    · exact congrFun (congrFun (congrArg Prod.snd h) i) z
  cases Q with
  | mk D F a =>
    cases R with
    | mk E K b =>
      change D = E at hd
      change F = K at hf
      subst E
      subst K
      rfl

theorem coefficients_injective {Q R : Deformation H} (h : coefficients Q = coefficients R) :
    Q = R := by
  have e : Q.jet = R.jet := localJet_ext (congrArg Cycle.val h)
  cases Q with
  | mk a b c d =>
    cases R with
    | mk f g k m =>
      change a = f at e
      subst f
      rfl

theorem assemble_coefficients (Q : Deformation H) : assemble (coefficients Q) = Q :=
  coefficients_injective (coefficients_assemble _)

structure IdentityGauge (P : Principal C j Y) where
  frames : GaugeTable C ι
  smooth : GlobalForm P weightZero (speed frames)

def logGauge (g : IdentityGauge P) : ZeroForm P := ⟨speed g.frames, g.smooth⟩

def expGauge (u : ZeroForm P) : IdentityGauge P where
  frames := expTable C u.val
  smooth := by rw [speed_exp]; exact u.property

theorem log_exp (u : ZeroForm P) : logGauge (expGauge u) = u :=
  Subtype.ext (speed_exp C u.val)

theorem gauge_ext {g h : IdentityGauge P} (e : g.frames = h.frames) : g = h := by
  cases g with
  | mk a b =>
    cases h with
    | mk f k =>
      change a = f at e
      subst f
      rfl

theorem exp_log (g : IdentityGauge P) : expGauge (logGauge g) = g :=
  gauge_ext (exp_speed g.frames)

theorem gauge_exponential (g : IdentityGauge P) : ∃! u : ZeroForm P, g = expGauge u := by
  refine ⟨logGauge g, (exp_log g).symm, ?_⟩
  intro u hu
  exact (log_exp u).symm.trans (congrArg (fun a : IdentityGauge P => logGauge a) hu.symm)

def Pulls (g : IdentityGauge P) (Q R : Deformation H) : Prop :=
  ∀ x, Acts g.frames Q.jet R.jet x

theorem pulls_iff (g : IdentityGauge P) (Q R : Deformation H) :
    Pulls g Q R ↔ ∀ x, Move H (coefficients Q).val (coefficients R).val (logGauge g).val x := by
  constructor
  · intro h x
    exact (acts_iff g.frames Q.jet R.jet x).mp (h x)
  · intro h x
    exact (acts_iff g.frames Q.jet R.jet x).mpr (h x)

def shift (Q : Deformation H) (u : ZeroForm P) := assemble (translate (coefficients Q) u)

theorem coeff_shift (Q : Deformation H) (u : ZeroForm P) :
    coefficients (shift Q u) = translate (coefficients Q) u := coefficients_assemble _

theorem pulls_shift (Q : Deformation H) (u : ZeroForm P) :
    Pulls (expGauge u) Q (shift Q u) := by
  rw [pulls_iff, log_exp, coeff_shift]
  exact translate_move _ _

theorem gauge_action (Q : Deformation H) (g : IdentityGauge P) :
    ∃! R : Deformation H, Pulls g Q R := by
  have h := pulls_shift Q (logGauge g)
  rw [exp_log] at h
  refine ⟨shift Q (logGauge g), h, ?_⟩
  intro R hR
  apply coefficients_injective
  exact move_unique (v := coefficients Q) ((pulls_iff g Q R).mp hR)
    ((pulls_iff g Q (shift Q (logGauge g))).mp h)

def GaugeRelated (Q R : Deformation H) : Prop := ∃ g : IdentityGauge P, Pulls g Q R

theorem gauge_iff (Q R : Deformation H) :
    GaugeRelated Q R ↔ Homologous (coefficients Q) (coefficients R) := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨logGauge g, (pulls_iff g Q R).mp hg⟩
  · rintro ⟨u, hu⟩
    refine ⟨expGauge u, ?_⟩
    rw [pulls_iff, log_exp]
    exact hu

/-- The following two elementary quotient constructions will also be
used for deformations presented in several smooth splittings. -/
def comparisonSetoid {D : Type*} (r : D → D → Prop) (f : D → Cycle H)
    (h : ∀ a b, r a b ↔ Homologous (f a) (f b)) : Setoid D where
  r := r
  iseqv := by
    constructor
    · intro a
      exact (h a a).mpr ((dolbeaultSetoid H).iseqv.refl (f a))
    · intro a b e
      exact (h b a).mpr ((dolbeaultSetoid H).iseqv.symm ((h a b).mp e))
    · intro a b c e k
      exact (h a c).mpr ((dolbeaultSetoid H).iseqv.trans ((h a b).mp e) ((h b c).mp k))

def compareQuotients {D : Type*} (S : Setoid D) (f : D → Cycle H) (g : Cycle H → D)
    (h : ∀ a b, S.r a b ↔ Homologous (f a) (f b))
    (ret : ∀ v, Homologous (f (g v)) v) : Quotient S ≃ Quotient (dolbeaultSetoid H) where
  toFun := Quotient.lift (fun a => Quotient.mk (dolbeaultSetoid H) (f a)) (by
    intro a b e
    exact Quotient.sound ((h a b).mp e))
  invFun := Quotient.lift (fun v => Quotient.mk S (g v)) (by
    intro v w e
    apply Quotient.sound
    apply (h (g v) (g w)).mpr
    exact (dolbeaultSetoid H).iseqv.trans (ret v)
      ((dolbeaultSetoid H).iseqv.trans e ((dolbeaultSetoid H).iseqv.symm (ret w))))
  left_inv := by
    intro x
    refine Quotient.inductionOn x ?_
    intro a
    change Quotient.mk S (g (f a)) = Quotient.mk S a
    exact Quotient.sound ((h (g (f a)) a).mpr (ret (f a)))
  right_inv := by
    intro x
    refine Quotient.inductionOn x ?_
    intro v
    change Quotient.mk (dolbeaultSetoid H) (f (g v)) = Quotient.mk (dolbeaultSetoid H) v
    exact Quotient.sound (ret v)

def gaugeSetoid (H : FixedPair P) : Setoid (Deformation H) :=
  comparisonSetoid GaugeRelated coefficients gauge_iff

def classification (H : FixedPair P) :
    Quotient (gaugeSetoid H) ≃ Quotient (dolbeaultSetoid H) :=
  compareQuotients (gaugeSetoid H) coefficients assemble gauge_iff (by
    intro v
    rw [coefficients_assemble]
    exact (dolbeaultSetoid H).iseqv.refl v)

end ComplexFiberBundle.Geometry.Energy.HiggsJets

end
