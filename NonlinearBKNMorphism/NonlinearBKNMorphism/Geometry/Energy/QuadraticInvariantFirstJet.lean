import NonlinearBKNMorphism.Geometry.Energy.KillingContractionSlopes
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
Li–Sheng, arXiv 2602.13838v3, Joint moduli spaces of stable Higgs
bundles, Lemma 6.24 near line 2749, citing CTW25 Proposition 7.4.

We compute the first jet before integration. The principal operator
varies in the fixed smooth bundle. At lines 2677–2683 the paper uses
D'' = ∂̄_A + Φ/(2i). For μ = 0 its closedness equation in the order
dbar z ∧ dz is ∂̄ψ = [Φ,β]/(2i). The principal operator velocity b
satisfies ∂̄ψ = [Φ,b], giving β = 2i b with ψ unchanged. The same
rescaling of the gauge parameter gives the degree-zero D'' boundary.
The D' equation selects harmonic representatives. The calculation
applies to all closed representatives and all holomorphic pairs,
hence in particular to the stable locus.
-/

noncomputable section

open Complex LieAlgebra Filter Set
open scoped Topology ContDiff Classical

namespace ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable {G L : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
  {X ι Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {j : CurveAtlas X ι} {C : GroupFrame G L n} {P : Principal C j Y}
  {H : FixedPair P}

private theorem outside {r : ℂ → ℂ} {a : Table ι L} (h : GlobalForm P r a) :
    Off j a := by
  cases h
  assumption

private theorem tableMem {r : ℂ → ℂ} {a : Table ι L}
    (ho : Off j a) (h : ∀ x, FormAt P r a x) : a ∈ forms P.adjoint r := by
  refine ⟨ho, ?_, ?_⟩
  · intro i z hz l
    have d := (h ((j.e i).symm z)).smooth i ((j.e i).map_target hz) l
    rw [(j.e i).right_inv hz] at d
    exact d
  · intro i k x hi hk
    exact (h x).glue i k hi hk

private theorem formAtOf {r : ℂ → ℂ} {a : Table ι L}
    (h : a ∈ forms P.adjoint r) (x : X) : FormAt P r a x := by
  constructor
  · intro i hi l
    exact h.2.1 i _ ((j.e i).map_source hi) l
  · intro i k hi hk
    exact h.2.2 i k x hi hk

/-- A holomorphic Higgs pair in the smooth frames of the reference
bundle. The principal Dolbeault operator need not be the reference one. -/
structure CurveSolution (P : Principal C j Y) where
  D : PrincipalOperator P
  phi : Table ι L
  form : GlobalForm P id phi
  solves : ∀ x i, x ∈ (j.e i).source →
    DbarAt (phi i) (j.e i x) (-⁅D.coeff i (j.e i x), phi i (j.e i x)⁆)

def reference (H : FixedPair P) : CurveSolution P := by
  let hd := ((fixedCurveDolbeaultJets H).1 (0 : Table ι L)
    (GlobalForm.zero P star)).exists
  refine ⟨Classical.choose hd, H.phi, H.form, ?_⟩
  intro x i hi
  rw [Classical.choose_spec hd]
  simp only [Pi.zero_apply, zero_lie, neg_zero]
  intro l
  rw [map_zero]
  exact ScalarBar.ofHol (H.hol x i hi l)

/-- The scalar Dolbeault product rule with both factors varying. -/
private theorem squareBar (B : Module.Basis (Fin n) ℂ L)
    {f : ℂ → L} {z : ℂ} {b : L} (h : DbarAt f z b) :
    ScalarBar (fun w => killingForm ℂ L (f w) (f w)) z
      (killingForm ℂ L (f z) b + killingForm ℂ L b (f z)) := by
  have e : (fun w => killingForm ℂ L (f w) (f w)) =
      (fun w => ∑ k, B.coord k (f w) * killingForm ℂ L (B k) (f w)) := by
    funext w
    exact killingExpansion B _ _
  rw [e, killingExpansion B (f z) b, killingExpansion B b (f z),
    ← Finset.sum_add_distrib]
  refine ScalarBar.sum (z := z) Finset.univ
    (fun k w => B.coord k (f w) * killingForm ℂ L (B k) (f w))
    (fun k => B.coord k (f z) * killingForm ℂ L (B k) b +
      B.coord k b * killingForm ℂ L (B k) (f z)) ?_
  intro k
  exact (h (B.coord k)).mul (h (killingForm ℂ L (B k)))

private theorem squareMem (S : CurveSolution P) :
    (fun i z => killingForm ℂ L (S.phi i z) (S.phi i z)) ∈ quadratic j := by
  refine ⟨?_, ?_, ?_⟩
  · intro i z hz
    change killingForm ℂ L (S.phi i z) (S.phi i z) = 0
    rw [outside S.form i z hz, map_zero]
  · intro i z hz
    have hd := S.solves ((j.e i).symm z) i ((j.e i).map_target hz)
    rw [(j.e i).right_inv hz, flip_lie] at hd
    have h := squareBar C.B hd
    rw [killingSwap (S.phi i z) _, killing_bracket, add_zero] at h
    exact h.hol
  · intro i k x hi hk
    have e : S.phi i (j.e i x) =
        j.jac i k x • P.adjoint.g i k x (S.phi k (j.e k x)) :=
      (S.form.regular x).glue i k hi hk
    change killingForm ℂ L (S.phi i (j.e i x)) (S.phi i (j.e i x)) =
      (j.jac i k x) ^ 2 * killingForm ℂ L (S.phi k (j.e k x)) (S.phi k (j.e k x))
    rw [e]
    simpa only [lie_zero, add_zero] using
      frameChange (P.adjoint.g i k x) (P.adjoint.bracket i k x hi hk)
        (j.jac i k x) (S.phi k (j.e k x)) (S.phi k (j.e k x)) (0 : L)

/-- The unintegrated quadratic invariant in H⁰(Σ,K_j^{⊗2}). -/
def h2 (S : CurveSolution P) : quadratic j :=
  ⟨fun i z => killingForm ℂ L (S.phi i z) (S.phi i z), squareMem S⟩

/-- The only part of a change of gauge used by the invariant is its
induced Lie algebra frame change on each adjoint fiber. -/
def Reframes {Y' : Type*} [TopologicalSpace Y'] {P' : Principal C j Y'}
    (S : CurveSolution P) (T : CurveSolution P') : Prop :=
  ∀ i x, x ∈ (j.e i).source → ∃ A : L ≃ₗ[ℂ] L,
    (∀ a b : L, A ⁅a, b⁆ = ⁅A a, A b⁆) ∧
    T.phi i (j.e i x) = A (S.phi i (j.e i x))

theorem frameIndependent {Y' : Type*} [TopologicalSpace Y']
    {P' : Principal C j Y'} (S : CurveSolution P) (T : CurveSolution P')
    (h : Reframes S T) : h2 S = h2 T := by
  apply Subtype.ext
  funext i z
  by_cases hz : z ∈ (j.e i).target
  · obtain ⟨A, hA, he⟩ := h i ((j.e i).symm z) ((j.e i).map_target hz)
    rw [(j.e i).right_inv hz] at he
    change killingForm ℂ L (S.phi i z) (S.phi i z) =
      killingForm ℂ L (T.phi i z) (T.phi i z)
    rw [he, killing_transport A hA]
  · exact ((h2 S).property.1 i z hz).trans ((h2 T).property.1 i z hz).symm

/-- The formula factors even through the coarser quotient by arbitrary
pointwise Lie frame changes. In particular it is independent of gauge. -/
def onFrames (P : Principal C j Y) :
    Quot (fun S T : CurveSolution P => Reframes S T) → quadratic j :=
  Quot.lift (fun S : CurveSolution P => h2 S)
    (fun S T h => frameIndependent S T h)

/-- In the principal trivializations the adjoint transition is the
actual differential of conjugation by the coordinate of s_k in s_i.
This unfolds Principal.adjoint and Principal.transition. -/
theorem adjointDerivative (P : Principal C j Y) (i k : ι) (x : X) (v : L) :
    C.B.equivFun (P.adjoint.g i k x v) =
      fderiv ℂ (fun w : Axis n =>
        C.c (P.tr i (P.s k x) * C.c.symm w * (P.tr i (P.s k x))⁻¹))
        0 (C.B.equivFun v) :=
  C.ad_coord (P.tr i (P.s k x)) v

/-- The bracket used in the Killing form is the infinitesimal adjoint
representation in the identity chart of G. -/
theorem bracketDerivative (C : GroupFrame G L n) (v : L) (l : L →ₗ[ℂ] ℂ) :
    ∃ D : Axis n →L[ℂ] ℂ,
      HasFDerivAt (fun w : Axis n => l (C.Ad (C.c.symm w) v)) D 0 ∧
      ∀ u : L, D (C.B.equivFun u) = l ⁅u, v⁆ :=
  C.lie v l

/-- The basic Higgs form on the principal bundle, evaluated on a
vector whose projection has dz_i component w. -/
def basicValue (S : CurveSolution P) (i : ι) (p : Y) (w : ℂ) : L :=
  w • C.Ad (P.tr i p)⁻¹ (S.phi i (j.e i (P.π p)))

theorem basicSection (S : CurveSolution P) (i : ι) (x : X)
    (hi : x ∈ (j.e i).source) (w : ℂ) :
    basicValue S i (P.s i x) w = w • S.phi i (j.e i x) := by
  unfold basicValue
  rw [P.project i x hi, P.normal i x hi, inv_one, C.Ad_one]

theorem basicAction (S : CurveSolution P) (i : ι) (p : Y) (g : G)
    (hp : P.π p ∈ (j.e i).source) (w : ℂ) :
    basicValue S i (P.act p g) w = C.Ad g⁻¹ (basicValue S i p w) := by
  unfold basicValue
  rw [P.invariant p g, P.equiv i p g hp, mul_inv_rev, C.Ad_mul, map_smul]

theorem basicOverlap (S : CurveSolution P) (i k : ι) (p : Y)
    (hi : P.π p ∈ (j.e i).source) (hk : P.π p ∈ (j.e k).source) (w : ℂ) :
    basicValue S i p w = basicValue S k p (w * j.jac i k (P.π p)) := by
  have hf : S.phi i (j.e i (P.π p)) =
      j.jac i k (P.π p) • C.Ad (P.tr i (P.s k (P.π p)))
        (S.phi k (j.e k (P.π p))) :=
    (S.form.regular (P.π p)).glue i k hi hk
  have ht : P.tr i p = P.tr i (P.s k (P.π p)) * P.tr k p :=
    P.coordinate_change i k p hi hk
  unfold basicValue
  rw [hf, map_smul, ← C.Ad_mul, ht, mul_inv_rev, mul_assoc,
    inv_mul_cancel, mul_one, smul_smul]

/-- Local group coordinate of a principal bundle map in the section s_i. -/
def gaugeFactor (P : Principal C j Y) (e : Y → Y) (i : ι) (x : X) : G :=
  P.tr i (e (P.s i x))

def gaugeChart (P : Principal C j Y) (e : Y → Y) (i : ι) (x : X)
    (z : ℂ) : Axis n :=
  C.c ((gaugeFactor P e i x)⁻¹ * gaugeFactor P e i ((j.e i).symm z))

/-- A finite smooth principal gauge over the identity of the curve.
Smoothness is tested in the left-translated identity charts of G. -/
structure FiniteGauge (P : Principal C j Y) where
  e : Homeomorph Y Y
  base_eq : ∀ p, P.π (e p) = P.π p
  equivariant : ∀ p g, e (P.act p g) = P.act (e p) g
  smooth : ∀ i x, x ∈ (j.e i).source →
    ContDiffAt ℝ ∞ (gaugeChart P e i x) (j.e i x)

/-- Compute pullback directly on the total space using recovery of a
principal point from its local section and equivariance of the gauge. -/
theorem finitePullback (F : FiniteGauge P) (T : CurveSolution P) (i : ι)
    (p : Y) (hp : P.π p ∈ (j.e i).source) (w : ℂ) :
    basicValue T i (F.e p) w =
      w • C.Ad (P.tr i p)⁻¹
        (C.Ad (gaugeFactor P F.e i (P.π p))⁻¹ (T.phi i (j.e i (P.π p)))) := by
  have ep : P.π (F.e (P.s i (P.π p))) = P.π p :=
    (F.base_eq _).trans (P.project i (P.π p) hp)
  have em : P.π (F.e (P.s i (P.π p))) ∈ (j.e i).source := by
    rw [ep]
    exact hp
  calc
    basicValue T i (F.e p) w =
        basicValue T i (F.e (P.act (P.s i (P.π p)) (P.tr i p))) w := by
      rw [P.recover i p hp]
    _ = _ := by
      rw [F.equivariant, basicAction T i (F.e (P.s i (P.π p))) (P.tr i p) em w]
      unfold basicValue gaugeFactor
      rw [ep, map_smul]

/-- Pullback of basic forms preserves the projected coordinate velocity
because the gauge covers the identity. -/
def PullsHiggs (F : FiniteGauge P) (S T : CurveSolution P) : Prop :=
  ∀ i p, P.π p ∈ (j.e i).source → ∀ w : ℂ,
    basicValue S i p w = basicValue T i (F.e p) w

theorem pullsHiggs_iff (F : FiniteGauge P) (S T : CurveSolution P) :
    PullsHiggs F S T ↔ ∀ i x, x ∈ (j.e i).source →
      S.phi i (j.e i x) = C.Ad (gaugeFactor P F.e i x)⁻¹ (T.phi i (j.e i x)) := by
  constructor
  · intro h i x hi
    have hp : P.π (P.s i x) ∈ (j.e i).source := by
      rw [P.project i x hi]
      exact hi
    have hw := h i (P.s i x) hp 1
    rw [finitePullback F T i (P.s i x) hp 1, basicSection S i x hi 1] at hw
    simpa only [P.project i x hi, P.normal i x hi, inv_one,
      C.Ad_one, one_smul] using hw
  · intro h i p hp w
    rw [finitePullback F T i p hp w]
    unfold basicValue
    rw [h i (P.π p) hp]

theorem finiteReframes (F : FiniteGauge P) (S T : CurveSolution P)
    (h : PullsHiggs F S T) : Reframes S T := by
  intro i x hi
  let g := gaugeFactor P F.e i x
  have hg : S.phi i (j.e i x) = C.Ad g⁻¹ (T.phi i (j.e i x)) :=
    (pullsHiggs_iff F S T).mp h i x hi
  refine ⟨C.aut g, C.Ad_bracket g, ?_⟩
  change T.phi i (j.e i x) = C.Ad g (S.phi i (j.e i x))
  rw [hg, ← C.Ad_mul, mul_inv_cancel, C.Ad_one]

/-- Isomorphism of pairs by a finite principal gauge. The operator
identity is A_S = Ad(g⁻¹) A_T + g⁻¹ ∂̄g. Its last term is computed
in the chart centered at g(x), using the tangent basis of G. -/
def GaugeIdentified (S T : CurveSolution P) : Prop :=
  ∃ F : FiniteGauge P, PullsHiggs F S T ∧
    ∀ i x, x ∈ (j.e i).source →
      DbarAt (fun z => C.B.equivFun.symm (gaugeChart P F.e i x z)) (j.e i x)
        (S.D.coeff i (j.e i x) -
          C.Ad (gaugeFactor P F.e i x)⁻¹ (T.D.coeff i (j.e i x)))

/-- The invariant on the finite gauge quotient of fixed-curve solutions.
Its restriction to stable classes gives the assignment on the fiber. -/
def onGauge (P : Principal C j Y) :
    Quot (fun S T : CurveSolution P => GaugeIdentified S T) → quadratic j :=
  Quot.lift (fun S : CurveSolution P => onFrames P (Quot.mk _ S))
    (fun S T (h : GaugeIdentified S T) => by
      obtain ⟨F, hf, _⟩ := h
      exact frameIndependent S T (finiteReframes F S T hf))

/-- The reference field in the holomorphic frames used by descent. -/
def asField (H : FixedPair P) : HiggsField P.adjoint where
  a := H.phi
  off := outside H.form
  hol := by
    intro i z hz
    have h := H.hol ((j.e i).symm z) i ((j.e i).map_target hz)
    rw [(j.e i).right_inv hz] at h
    exact h
  glue := fun i k x hi hk => (H.form.regular x).glue i k hi hk

abbrev Vertical (H : FixedPair P) :=
  NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential.Tangent
    (asField H)

private theorem cancelFactor : higgsFactor * ((2 : ℂ) * I) = 1 := by
  unfold higgsFactor
  exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num) I_ne_zero)

/-- Convert the principal operator velocity to the configuration
coordinate 2iβ. The Higgs velocity is unchanged. -/
def normalizedCycle (v : Cycle H) : cycles (asField H) where
  val := (((2 : ℂ) * I) • v.val.1, v.val.2)
  property := by
    have hb : v.val.1 ∈ forms P.adjoint star :=
      tableMem v.offB (fun x => (v.good x).beta)
    have hf : v.val.2 ∈ forms P.adjoint id :=
      tableMem v.offF (fun x => (v.good x).psi)
    refine ⟨(forms P.adjoint star).smul_mem ((2 : ℂ) * I) hb, hf, ?_⟩
    intro i z hz
    have h := normalized_closed v ((j.e i).symm z) i ((j.e i).map_target hz)
    rw [(j.e i).right_inv hz, ← smul_neg, flip_lie] at h
    exact h

private def unnormalized (u : cycles (asField H)) : Cycle H where
  val := (higgsFactor • u.val.1, u.val.2)
  offB := ((forms P.adjoint star).smul_mem higgsFactor u.property.1).1
  offF := u.property.2.1.1
  good := by
    intro x
    refine ⟨formAtOf (P := P)
      ((forms P.adjoint star).smul_mem higgsFactor u.property.1) x,
      formAtOf (P := P) u.property.2.1 x, ?_⟩
    intro i hi
    change DbarAt (u.val.2 i) (j.e i x)
      (-⁅higgsFactor • u.val.1 i (j.e i x), H.phi i (j.e i x)⁆)
    rw [flip_lie, lie_smul]
    exact u.property.2.2 i _ ((j.e i).map_source hi)

private theorem normalize_back (u : cycles (asField H)) :
    normalizedCycle (unnormalized u) = u := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  change ((2 : ℂ) * I) • (higgsFactor • u.val.1) = u.val.1
  rw [smul_smul, mul_comm _ higgsFactor, cancelFactor, one_smul]

def tangentOf (v : Cycle H) : Vertical H :=
  (gauges (asField H)).mkQ (normalizedCycle v)

theorem tangent_hom {v w : Cycle H} (h : Homologous v w) :
    tangentOf v = tangentOf w := by
  obtain ⟨u, hw⟩ := (homologous_iff v w).mp h
  symm
  unfold tangentOf
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  let c := (2 : ℂ) * I
  have hu : u.val ∈ forms P.adjoint (fun _ => 1) :=
    tableMem (P := P) (r := weightZero) (outside u.property) u.property.regular
  refine ⟨c • u.val, (forms P.adjoint (fun _ => 1)).smul_mem c hu, ?_, ?_⟩
  · intro i z hz
    change DbarAt (fun t => c • u.val i t) z
      (c • w.val.1 i z - c • v.val.1 i z)
    rw [hw]
    change DbarAt (fun t => c • u.val i t) z
      (c • (v.val.1 i z + dZero P u.val i z) - c • v.val.1 i z)
    rw [smul_add, add_sub_cancel_left]
    have hd := dZero_spec (u.property.regular ((j.e i).symm z)) i
      ((j.e i).map_target hz)
    rw [(j.e i).right_inv hz] at hd
    exact DbarAt.scale hd c
  · intro i z
    change w.val.2 i z - v.val.2 i z =
      higgsFactor • ⁅H.phi i z, c • u.val i z⁆
    rw [hw]
    change v.val.2 i z + ⁅H.phi i z, u.val i z⁆ - v.val.2 i z =
      higgsFactor • ⁅H.phi i z, c • u.val i z⁆
    have hc : higgsFactor * c = 1 := cancelFactor
    rw [add_sub_cancel_left, lie_smul, smul_smul, hc, one_smul]

/-- The intrinsic mixed contraction supplied by the descent theorem. -/
def mixed (H : FixedPair P) : Vertical H →ₗ[ℂ] (quadratic j) := by
  letI : FiniteDimensional ℂ L := Module.Finite.of_basis C.B
  exact Classical.choose (descent (asField H)).exists

theorem mixed_mk (u : cycles (asField H)) (i : ι) (z : ℂ) :
    (mixed H ((gauges (asField H)).mkQ u)).val i z =
      killingForm ℂ L (u.val.2 i z) (H.phi i z) := by
  letI : FiniteDimensional ℂ L := Module.Finite.of_basis C.B
  exact Classical.choose_spec (descent (asField H)).exists u i z

theorem mixed_cycle (v : Cycle H) (i : ι) (z : ℂ) :
    (mixed H (tangentOf v)).val i z =
      killingForm ℂ L (v.val.2 i z) (H.phi i z) :=
  mixed_mk (normalizedCycle v) i z

def jetClass (R : Deformation H) : Vertical H := tangentOf (coefficients R)

theorem deformation_exists (v : Vertical H) :
    ∃ R : Deformation H, jetClass R = v := by
  obtain ⟨u, hu⟩ := (gauges (asField H)).mkQ_surjective v
  refine ⟨assemble (unnormalized u), ?_⟩
  unfold jetClass tangentOf
  rw [coefficients_assemble, normalize_back, hu]

/- Scalar extension to the genuine dual number algebra. The two
entries of LocalJet.F are the value and the ε coefficient. -/

abbrev DualSection (j : CurveAtlas X ι) :=
  TensorProduct ℂ (quadratic j) (DualNumber ℂ)

/-- The scalar a + εb in the dual number algebra. -/
private def dualScalar (a b : ℂ) : DualNumber ℂ := ⟨a, b⟩

def tensorJet (q d : quadratic j) : DualSection j :=
  TensorProduct.tmul ℂ q (1 : DualNumber ℂ) +
    TensorProduct.tmul ℂ d (dualScalar 0 1)

private theorem dual_mul (a b c d : ℂ) :
    dualScalar a b * dualScalar c d =
      dualScalar (a * c) (a * d + b * c) := by
  first
  | rfl
  | rw [add_comm (a * d) (b * c)] <;> rfl
  | rw [mul_comm b c] <;> rfl
  | rw [add_comm (a * d) (b * c), mul_comm b c] <;> rfl

private theorem dual_sum (s : Finset (Fin n)) (a b : Fin n → ℂ) :
    (∑ k ∈ s, dualScalar (a k) (b k)) =
      dualScalar (∑ k ∈ s, a k) (∑ k ∈ s, b k) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty] <;> rfl
  | @insert k s hk ih => simp only [Finset.sum_insert hk, ih] <;> rfl

/-- Extend the basis expansion of κ using dual number multiplication.
The following calculation removes the basis from the answer. -/
def dualKilling (B : Module.Basis (Fin n) ℂ L) (p q : L × L) : DualNumber ℂ :=
  ∑ k, dualScalar (B.coord k p.1) (B.coord k p.2) *
    dualScalar (killingForm ℂ L (B k) q.1) (killingForm ℂ L (B k) q.2)

theorem dualKilling_coeff (B : Module.Basis (Fin n) ℂ L) (p q : L × L) :
    dualKilling B p q = ⟨killingForm ℂ L p.1 q.1,
      killingForm ℂ L p.1 q.2 + killingForm ℂ L p.2 q.1⟩ := by
  simp only [dualKilling, dual_mul]
  rw [killingExpansion B p.1 q.1, killingExpansion B p.1 q.2,
    killingExpansion B p.2 q.1, ← Finset.sum_add_distrib]
  exact dual_sum Finset.univ
    (fun k => B.coord k p.1 * killingForm ℂ L (B k) q.1)
    (fun k => B.coord k p.1 * killingForm ℂ L (B k) q.2 +
      B.coord k p.2 * killingForm ℂ L (B k) q.1)

def localSquare (R : Deformation H) (i : ι) (z : ℂ) : DualNumber ℂ :=
  dualKilling C.B (R.jet.F i z) (R.jet.F i z)

theorem localSquare_eq (R : Deformation H) (i : ι) (z : ℂ) :
    localSquare R i z = ⟨(h2 (reference H)).val i z,
      ((2 : ℂ) • mixed H (jetClass R) : quadratic j).val i z⟩ := by
  unfold localSquare
  rw [dualKilling_coeff, R.jet.marked i z]
  change (⟨killingForm ℂ L (H.phi i z) (H.phi i z),
    killingForm ℂ L (H.phi i z) ((coefficients R).val.2 i z) +
    killingForm ℂ L ((coefficients R).val.2 i z) (H.phi i z)⟩ : DualNumber ℂ) =
    ⟨killingForm ℂ L (H.phi i z) (H.phi i z),
      (2 : ℂ) * (mixed H (tangentOf (coefficients R))).val i z⟩
  rw [mixed_cycle, killingSwap (H.phi i z) ((coefficients R).val.2 i z), two_mul]

private theorem ordinary_table (R : Deformation H) :
    (fun i z => (localSquare R i z).fst) = (h2 (reference H)).val := by
  funext i z
  exact congrArg (fun x : DualNumber ℂ => x.fst) (localSquare_eq R i z)

private theorem linear_table (R : Deformation H) :
    (fun i z => (localSquare R i z).snd) =
      ((2 : ℂ) • mixed H (jetClass R) : quadratic j).val := by
  funext i z
  exact congrArg (fun x : DualNumber ℂ => x.snd) (localSquare_eq R i z)

private def jetSections (R : Deformation H) : (quadratic j) × (quadratic j) :=
  (⟨fun i z => (localSquare R i z).fst, by
      rw [ordinary_table R]
      exact (h2 (reference H)).property⟩,
   ⟨fun i z => (localSquare R i z).snd, by
      rw [linear_table R]
      exact ((2 : ℂ) • mixed H (jetClass R) : quadratic j).property⟩)

/-- Evaluation on a deformation, assembled from the two holomorphic
coefficient tables of the dual Killing contraction. -/
def jetValue (R : Deformation H) : DualSection j :=
  tensorJet (jetSections R).1 (jetSections R).2

theorem jetExpansion (R : Deformation H) :
    jetValue R = tensorJet (h2 (reference H)) ((2 : ℂ) • mixed H (jetClass R)) := by
  have e₀ : (jetSections R).1 = h2 (reference H) := Subtype.ext (ordinary_table R)
  have e₁ : (jetSections R).2 = (2 : ℂ) • mixed H (jetClass R) :=
    Subtype.ext (linear_table R)
  unfold jetValue
  rw [e₀, e₁]

theorem assemblyExpansion (c : Cycle H) :
    jetValue (assemble c) =
      tensorJet (h2 (reference H)) ((2 : ℂ) • mixed H (tangentOf c)) := by
  rw [jetExpansion]
  unfold jetClass
  rw [coefficients_assemble]

theorem gaugeIndependent (R S : Deformation H) (h : GaugeRelated R S) :
    jetClass R = jetClass S ∧ jetValue R = jetValue S := by
  have hh := ((fixedCurveDolbeaultJets H).2.2.2.2.1 R S).mp h
  have e : jetClass R = jetClass S :=
    tangent_hom ((homologous_iff (coefficients R) (coefficients S)).mpr hh)
  refine ⟨e, ?_⟩
  rw [jetExpansion R, jetExpansion S, e]

/- Genuine smooth families and their first Taylor coefficients. -/

def slice (p : SmoothFamily H) (t : ℝ) (ht : t ∈ p.domain) : CurveSolution P where
  D := p.conn t
  phi := p.higgs t
  form := by
    obtain ⟨d, hd, hs⟩ := p.higgsSmooth
    rw [← hd]
    exact (hs 0 t ht).1
  solves := p.solves t ht

/-- The zero extension outside the parameter neighborhood does not
affect the germ at the origin. -/
def familySection (p : SmoothFamily H) (t : ℝ) : quadratic j :=
  if ht : t ∈ p.domain then onGauge P (Quot.mk _ (slice p t ht)) else 0

theorem familySection_val (p : SmoothFamily H) (t : ℝ) (ht : t ∈ p.domain)
    (i : ι) (z : ℂ) : (familySection p t).val i z =
      killingForm ℂ L (p.higgs t i z) (p.higgs t i z) := by
  unfold familySection
  rw [dif_pos ht] <;> rfl

def Velocity (p : SmoothFamily H) (v : Vertical H) : Prop :=
  ∃ c : Cycle H, HasOperatorDeriv p.conn c.val.1 0 ∧
    HasSectionDeriv j p.higgs c.val.2 0 ∧ tangentOf c = v

theorem velocity_unique (p : SmoothFamily H) : ∃! v : Vertical H, Velocity p v := by
  obtain ⟨e, he, hs⟩ := (fixedCurveDolbeaultJets H).2.2.2.2.2.1
  obtain ⟨R, hr, hu⟩ := hs p
  refine ⟨jetClass R, ⟨coefficients R, hr.1, hr.2.1, rfl⟩, ?_⟩
  rintro w ⟨c, hc, hd, rfl⟩
  have h : assemble c = R := by
    apply hu
    refine ⟨?_, ?_, he (assemble c)⟩
    · rw [coefficients_assemble]
      exact hc
    · rw [coefficients_assemble]
      exact hd
  unfold jetClass
  rw [← h, coefficients_assemble]

/-- The first Taylor coefficient in H⁰, with convergence in the
compact-open topology of holomorphic coordinate coefficients. -/
def HasFirstJet (a : ℝ → quadratic j) (q d : quadratic j) : Prop :=
  a 0 = q ∧ ∀ (i : ι) (K : Set ℂ), IsCompact K → K ⊆ (j.e i).target →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ z ∈ K,
      ‖slope (fun s => (a s).val i z) 0 t - d.val i z‖ < ε

theorem chartDerivative {a : ℝ → quadratic j} {q d : quadratic j}
    (h : HasFirstJet a q d) (i : ι) (z : ℂ) :
    HasDerivAt (fun t => (a t).val i z) (d.val i z) (0 : ℝ) := by
  by_cases hz : z ∈ (j.e i).target
  · rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
    intro ε he
    have hs : ({z} : Set ℂ) ⊆ (j.e i).target := Set.singleton_subset_iff.mpr hz
    filter_upwards [h.2 i {z} isCompact_singleton hs ε he] with t ht
    rw [dist_eq_norm]
    exact ht z (by simp)
  · have e : (fun t => (a t).val i z) = fun _ => (0 : ℂ) :=
      funext fun t => (a t).property.1 i z hz
    rw [e, d.property.1 i z hz]
    apply hasDerivAt_const

theorem familyExpansion {p : SmoothFamily H} {v : Vertical H} (h : Velocity p v) :
    HasFirstJet (familySection p) (h2 (reference H)) ((2 : ℂ) • mixed H v) := by
  obtain ⟨c, _, hd, rfl⟩ := h
  have h0 : 0 ∈ p.domain := mem_of_mem_nhds p.around
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ p.domain := p.around
  have hp : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ∈ p.domain :=
    hn.filter_mono nhdsWithin_le_nhds
  constructor
  · apply Subtype.ext
    funext i z
    rw [familySection_val p 0 h0, p.higgs0] <;> rfl
  · intro i K hK hsub ε he
    have hb : ∀ x, FormAt P id (p.higgs 0) x := by
      rw [p.higgs0]
      exact H.form.regular
    have hv : ∀ x, FormAt P id c.val.2 x := fun x => (c.good x).psi
    have hs := contractionSlope hd hb hv i K hK hsub ε he
    filter_upwards [hs, hp] with t ht hu
    intro z hz
    change ‖(t - 0)⁻¹ • ((familySection p t).val i z - (familySection p 0).val i z) -
      (2 : ℂ) * (mixed H (tangentOf c)).val i z‖ < ε
    rw [familySection_val p t hu, familySection_val p 0 h0, mixed_cycle, ← p.higgs0]
    exact ht z hz

/-- The quadratic invariant and its first jet on the fixed curve.
The value on a dual deformation is h₂ ⊗ 1 + 2Q(v) ⊗ ε.
The last assertion also permits arbitrary smooth splittings of marked
principal lifts on the compact curve. -/
theorem firstJet (H : FixedPair P) :
    (∀ (P' : Principal C j Y) (S : CurveSolution P') (i : ι) (z : ℂ),
      (onGauge P' (Quot.mk _ S)).val i z =
        killingForm ℂ L (S.phi i z) (S.phi i z)) ∧
    (∀ (P' : Principal C j Y) (F : FiniteGauge P') (S T : CurveSolution P'),
      PullsHiggs F S T → Reframes S T ∧ h2 S = h2 T) ∧
    (∀ (P₁ P₂ : Principal C j Y) (S : CurveSolution P₁) (T : CurveSolution P₂),
      Reframes S T → h2 S = h2 T) ∧
    (∀ u : cycles (asField H),
      (∀ i z, z ∈ (j.e i).target →
        DbarAt (u.val.2 i) z
          ((1 / ((2 : ℂ) * I)) • ⁅H.phi i z, u.val.1 i z⁆)) ∧
      (∀ w : cycles (asField H),
        (gauges (asField H)).mkQ u = (gauges (asField H)).mkQ w ↔
          ∃ a : Table ι L, a ∈ forms P.adjoint (fun _ => 1) ∧
            (∀ i z, z ∈ (j.e i).target →
              DbarAt (a i) z (u.val.1 i z - w.val.1 i z)) ∧
            ∀ i z, u.val.2 i z - w.val.2 i z =
              (1 / ((2 : ℂ) * I)) • ⁅H.phi i z, a i z⁆) ∧
      (∃ R : Deformation H,
        (coefficients R).val = ((1 / ((2 : ℂ) * I)) • u.val.1, u.val.2) ∧
        jetClass R = (gauges (asField H)).mkQ u) ∧
      ∀ (i : ι) (z : ℂ),
        (mixed H ((gauges (asField H)).mkQ u)).val i z =
          killingForm ℂ L (u.val.2 i z) (H.phi i z)) ∧
    (∀ R S : Deformation H, GaugeRelated R S →
      jetClass R = jetClass S ∧ jetValue R = jetValue S) ∧
    (∀ p : SmoothFamily H, ∃! v : Vertical H, Velocity p v) ∧
    (∀ v : Vertical H,
      (∃ R : Deformation H, jetClass R = v) ∧
      (∀ R : Deformation H, jetClass R = v →
        jetValue R = tensorJet (h2 (reference H)) ((2 : ℂ) • mixed H v)) ∧
      ∀ p : SmoothFamily H, Velocity p v →
        HasFirstJet (familySection p) (h2 (reference H)) ((2 : ℂ) • mixed H v) ∧
        ∀ (i : ι) (z : ℂ), HasDerivAt (fun t => (familySection p t).val i z)
          ((2 : ℂ) * (mixed H v).val i z) (0 : ℝ)) ∧
    ∀ [T2Space X] [CompactSpace X] (M : Marked H),
      (∃ c : Cycle H, Represents M c) ∧
      ∃! W : DualSection j, ∀ (N : Marked H) (c : Cycle H),
        Isomorphic M N → Represents N c →
          jetValue (assemble c) = W ∧
          W = tensorJet (h2 (reference H)) ((2 : ℂ) • mixed H (tangentOf c)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P' S i z
    rfl
  · intro P' F S T h
    have e := finiteReframes F S T h
    exact ⟨e, frameIndependent S T e⟩
  · intro P₁ P₂ S T h
    exact frameIndependent S T h
  · intro u
    refine ⟨u.property.2.2, ?_, ⟨assemble (unnormalized u), ?_, ?_⟩, mixed_mk u⟩
    · intro w
      rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ] <;>
        exact Iff.rfl
    · rw [coefficients_assemble] <;> rfl
    · unfold jetClass tangentOf
      rw [coefficients_assemble, normalize_back]
  · intro R S h
    exact gaugeIndependent R S h
  · intro p
    exact velocity_unique p
  · intro v
    refine ⟨deformation_exists v, ?_, ?_⟩
    · intro R h
      rw [jetExpansion R, h]
    · intro p h
      have hf := familyExpansion h
      exact ⟨hf, fun i z => chartDerivative hf i z⟩
  · intro hT hC M
    obtain ⟨rep, iso, _⟩ := (fixedCurveDolbeaultJets H).2.2.2.2.2.2
    obtain ⟨c, hc⟩ := rep M
    have hcc : Homologous c c := (dolbeaultSetoid H).iseqv.refl c
    have hself := (iso M M c c hc hc).mpr hcc
    refine ⟨⟨c, hc⟩, jetValue (assemble c), ?_, ?_⟩
    · intro N d h hd
      have e := tangent_hom ((iso M N c d hc hd).mp h)
      have hw : jetValue (assemble c) =
          tensorJet (h2 (reference H)) ((2 : ℂ) • mixed H (tangentOf d)) := by
        rw [assemblyExpansion, e]
      exact ⟨(assemblyExpansion d).trans hw.symm, hw⟩
    · intro W hW
      exact (hW M c hself hc).1.symm

end ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant

end