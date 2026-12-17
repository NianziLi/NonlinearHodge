import ComplexFiberBundle.Geometry.HolomorphicConnections.InducedPureConnection
import ComplexFiberBundle.Geometry.HolomorphicConnections.RelativeHolomorphicAffineSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel

noncomputable section

namespace ComplexFiberBundle.Geometry.HolomorphicConnections

open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.AffineRH218
open NonlinearHodge.PaperGeometry.ComplexConnections (toConj)
open scoped Manifold ContDiff Topology BigOperators

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/- Li–Sheng, arXiv:2602.13838v3, §2, proof of Proposition 2.24,
   line 783, applying Lemma 2.14. The complexification in Bundle214
   represents (u + i w)/2 by vec u w. Consequently the real tangent
   represented by z + barV z is vr z. -/

section LinearAlgebra

variable {E B V : Type*}
  [AddCommGroup E] [Module ℝ E]
  [AddCommGroup B] [Module ℝ B] [Module ℂ B] [IsScalarTower ℝ ℂ B]
  [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]

private def realLiftMap (r : B →ₗ[ℂ] CVec E) : B →ₗ[ℝ] E where
  toFun b := vr (r b)
  map_add' := by
    intro b d
    change vr (r (b + d)) = vr (r b) + vr (r d)
    rw [map_add, vr_add]
  map_smul' := by
    intro a b
    change vr (r (a • b)) = a • vr (r b)
    have ha : (a : ℂ) • b = a • b := IsScalarTower.algebraMap_smul ℂ a b
    rw [← ha, map_smul, vr_smul, Complex.ofReal_re, Complex.ofReal_im,
      zero_smul, sub_zero]

private lemma realLiftMap_types (r : B →ₗ[ℂ] CVec E) (b : B) :
    cMap (realLiftMap r) (incl10 b) = r b ∧
    cMap (realLiftMap r) (incl01 b) = barV (r b) := by
  have hi : realLiftMap r (Complex.I • b) = -vi (r b) := by
    change vr (r (Complex.I • b)) = -vi (r b)
    rw [map_smul, vr_smul, Complex.I_re, Complex.I_im, zero_smul,
      one_smul, zero_sub]
  constructor
  · apply vec_ext
    · rfl
    · change realLiftMap r (-(Complex.I • b)) = vi (r b)
      rw [map_neg, hi, neg_neg]
  · apply vec_ext
    · rfl
    · exact hi

private lemma real_fiber_value (L : E →ₗ[ℝ] V) (z : CVec E) :
    L (vr z) = readCoord L z + readCoord L (barV z) := by
  unfold readCoord
  rw [vr_barV, vi_barV, map_neg, smul_neg, ← smul_add,
    add_add_add_comm, add_neg_cancel, add_zero, half_complex]

/-- Complex-linear evaluation of a fiber coordinate on the complexified
real tangent, with the normalization of Bundle214.readCoord. -/
private def liftCoordinateMap (L : E →ₗ[ℝ] V) : CVec E →ₗ[ℂ] V := by
  have hadd (z w : CVec E) :
      readCoord L (z + w) = readCoord L z + readCoord L w := by
    simp only [readCoord, vr_add, vi_add, map_add, smul_add]
    abel
  have hreal (a : ℝ) (z : CVec E) :
      readCoord L ((a : ℂ) • z) = (a : ℂ) • readCoord L z := by
    have hs (v : V) : a • v = (a : ℂ) • v :=
      (IsScalarTower.algebraMap_smul ℂ a v).symm
    simp only [readCoord, vr_smul, vi_smul, Complex.ofReal_re,
      Complex.ofReal_im, zero_smul, sub_zero, add_zero, map_smul]
    rw [hs, hs, smul_comm Complex.I (a : ℂ), ← smul_add,
      smul_comm (2 : ℂ)⁻¹ (a : ℂ)]
  have hI (z : CVec E) :
      readCoord L (Complex.I • z) = Complex.I • readCoord L z := by
    simp only [readCoord, vr_smul, vi_smul, Complex.I_re, Complex.I_im,
      zero_smul, one_smul, zero_sub, zero_add, map_neg]
    rw [smul_comm Complex.I (2 : ℂ)⁻¹, smul_add Complex.I,
      smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul, add_comm]
  refine { toFun := readCoord L, map_add' := hadd, map_smul' := ?_ }
  intro a z
  change readCoord L (a • z) = a • readCoord L z
  rw [← Complex.re_add_im a, add_smul, mul_smul, hadd, hreal, hreal,
    hI, add_smul, mul_smul]

/-- Expansion in a complex base frame. Conjugation of the second block
accounts for the conjugated scalar multiplying its coefficient. -/
private lemma coordinate_sum {n : ℕ} (e : Module.Basis (Fin n) ℂ B)
    (L : E →ₗ[ℝ] V) (r : B →ₗ[ℂ] CVec E) (dz : V →ₗ[ℂ] ℂ) (u : B) :
    dz (L (vr (r u))) =
      ∑ i, (dz (readCoord L (r (e i))) * e.repr u i +
        dz (readCoord L (barV (r (e i)))) * starRingEnd ℂ (e.repr u i)) := by
  let T : B →ₗ[ℝ] V := L.comp (realLiftMap r)
  let D : CVec E →ₗ[ℂ] ℂ := dz.comp (liftCoordinateMap L)
  change dz (T u) = _
  calc
    dz (T u) = dz (T (∑ i, e.repr u i • e i)) :=
      congrArg (fun b : B => dz (T b)) (e.sum_repr u).symm
    _ = ∑ i, dz (T (e.repr u i • e i)) := by
      rw [map_sum, map_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      let a : ℂ := e.repr u i
      change dz (L (vr (r (a • e i)))) =
        D (r (e i)) * a + D (barV (r (e i))) * starRingEnd ℂ a
      rw [real_fiber_value, map_add]
      change D (r (a • e i)) + D (barV (r (a • e i))) = _
      rw [map_smul r, barV_smul, map_smul D, map_smul D,
        smul_eq_mul, smul_eq_mul, mul_comm a, mul_comm (starRingEnd ℂ a)]

end LinearAlgebra

universe v

variable {B V : Type v}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (B × V) X]
  {S : Type*} [TopologicalSpace S] [ChartedSpace B S]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace V Y]
  {f : X → S}
  (G : NzLean.DifferentialGeometry.Bundle214.ComplexFiberBundle
    (B := B) (V := V) (Y := Y) f)
  [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  [IsManifold 𝓘(ℝ, B × V) ∞ X] [IsManifold 𝓘(ℂ, B) ∞ S]
  [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V]
  [SMulCommClass ℝ ℂ B] [SMulCommClass ℝ ℂ V]

/-- The real pullback tangent has model B at f x. -/
abbrev RealHorizontalLift
    (_G : NzLean.DifferentialGeometry.Bundle214.ComplexFiberBundle
      (B := B) (V := V) (Y := Y) f) :=
  (x : X) → B →ₗ[ℝ] RealT B V x

/-- Smoothness of the splitting in all adapted charts. The projection
identity makes the full tangent coordinate of the lift equal to (u,g(w,u)),
where w is the total-space coordinate and u is the base velocity. -/
def SmoothRealSplitting (A : RealHorizontalLift G) : Prop :=
  (∀ (x : X) (b : B), proj G x (A x b) = b) ∧
  ∀ c : Coord G, ∃ g : (B × V) × B → V,
    ContDiffOn ℝ ∞ (fun w : (B × V) × B => (w.2, g w))
      (c.total.target ×ˢ Set.univ) ∧
    ∀ x ∈ c.total.source, ∀ b : B,
      fiberD c.total x (A x b) = g (c.total x, baseD c.base (f x) b)

/-- Mixed relative holomorphicity tests the unbarred fiber coefficient
of the lift on conjugate base vectors. FiberHolomorphic is the same
fiberwise complex differentiability test as in the imported RelHol. -/
def MixedRelHol (q : Lift01 G) : Prop :=
  ∀ c : Coord G, ∃ g : (B × V) × B → V,
    ContDiffOn ℝ ∞ g (c.total.target ×ˢ Set.univ) ∧
    FiberHolomorphic c.total.target g ∧
    ∀ x ∈ c.total.source, ∀ b : B,
      readCoord (fiberD c.total x) (q x (toConj b)) =
        g (c.total x, baseD c.base (f x) b)

/-- The unbarred vertical coefficient evaluated on a base coordinate vector. -/
def liftGamma10 (p : Lift10 G) (c : Coord G) (x : X)
    (hx : x ∈ c.total.source) (u : B) : V :=
  readCoord (fiberD c.total x) (p x ((baseFrame G c x hx).symm u))

/-- The mixed coefficient evaluated on the conjugate of a base coordinate vector. -/
def liftGamma01 (q : Lift01 G) (c : Coord G) (x : X)
    (hx : x ∈ c.total.source) (u : B) : V :=
  readCoord (fiberD c.total x)
    (q x (toConj ((baseFrame G c x hx).symm u)))

/-- The vector identity and its component expansion. Taking dz to be the
alpha-th coordinate functional gives the paper's displayed formula with
u^i equal to the i-th component of ds(v). -/
def HorizontalLiftFormula (p : Lift10 G) (q : Lift01 G)
    (A : RealHorizontalLift G) : Prop :=
  ∀ (c : Coord G) (x : X) (hx : x ∈ c.total.source) (v : B),
    fiberD c.total x (A x v) =
      readCoord (fiberD c.total x) (p x v) +
      readCoord (fiberD c.total x) (q x (toConj v)) ∧
    ∀ (n : ℕ) (e : Module.Basis (Fin n) ℂ B) (dz : V →ₗ[ℂ] ℂ),
      let u := baseD c.base (f x) v
      dz (fiberD c.total x (A x v)) =
        ∑ i, (dz (liftGamma10 G p c x hx (e i)) * e.repr u i +
          dz (liftGamma01 G q c x hx (e i)) * starRingEnd ℂ (e.repr u i))

private def conjugateLift (r : Lift10 G) : Lift01 G := fun x =>
  { toFun := fun w => barV (r x w)
    map_add' := by
      intro u w
      let b : B := u
      let d : B := w
      change barV (r x (b + d)) = barV (r x b) + barV (r x d)
      rw [map_add, barV_add]
    map_smul' := by
      intro a w
      let b : B := w
      change barV (r x (starRingEnd ℂ a • b)) = a • barV (r x b)
      have ha : starRingEnd ℂ (starRingEnd ℂ a) = a := star_star a
      rw [map_smul, barV_smul, ha] }

private lemma conjugateLift_isLift (r : Lift10 G) (hr : IsLift10 G r) :
    IsLift01 G (conjugateLift G r) := by
  refine ⟨?_, hr.2.2, ?_⟩
  · intro x b
    change cMap (proj G x) (barV (r x b)) = incl01 b
    rw [cMap_barV, hr.1 x b]
    exact barV_barV (incl01 b)
  · intro c
    obtain ⟨g,hg,eg⟩ := hr.2.1 c
    refine ⟨g,hg,?_⟩
    intro x hx b
    change readCoord (fiberD c.total x) (barV (barV (r x b))) = _
    rw [barV_barV]
    exact eg x hx b

/-- The real horizontal splitting associated to the two relatively
holomorphic connection types in the converse of Proposition 2.24.
The two witnesses r and t are the actual restrictions of the complexified
real splitting. The last equality records its real reconstruction. -/
theorem realLiftFromConnectionPair [ConnectedSpace S]
    (p : Lift10 G) (q : Lift01 G)
    (hp : IsLift10 G p) (hq : IsLift01 G q)
    (hpHol : RelHol G p) (hqHol : MixedRelHol G q) :
    ∃ (A : RealHorizontalLift G) (r : Lift10 G) (t : Lift01 G),
      SmoothRealSplitting G A ∧ HorizontalLiftFormula G p q A ∧
      IsLift10 G r ∧ RelHol G r ∧ IsLift01 G t ∧ MixedRelHol G t ∧
      ∀ (x : X) (v : B),
        cMap (A x) (incl10 v) = r x v ∧
        cMap (A x) (incl01 v) = t x (toConj v) ∧
        t x (toConj v) = barV (r x v) ∧
        vec (A x v + A x v) 0 = r x v + t x (toConj v) := by
  obtain ⟨r, _K, hr, hf, _⟩ := lemma214_inducedPureConnection G p q hp hq
  let A : RealHorizontalLift G := fun x => realLiftMap (r x)
  let t : Lift01 G := conjugateLift G r
  have hcoeff (c : Coord G) (x : X) (hx : x ∈ c.total.source) (b : B) :
      readCoord (fiberD c.total x) (r x b) =
        readCoord (fiberD c.total x) (p x b) ∧
      readCoord (fiberD c.total x) (barV (r x b)) =
        readCoord (fiberD c.total x) (q x (toConj b)) := by
    have h := hf.1 c x hx b
    have h₁ := congrArg (fun w : (B × V) × (B × V) => w.1.2) h
    have h₂ := congrArg (fun w : (B × V) × (B × V) => w.2.2) h
    exact ⟨h₁,h₂⟩
  have hver (c : Coord G) (x : X) (hx : x ∈ c.total.source) (b : B) :
      fiberD c.total x (A x b) =
        readCoord (fiberD c.total x) (p x b) +
        readCoord (fiberD c.total x) (q x (toConj b)) := by
    change fiberD c.total x (vr (r x b)) = _
    rw [real_fiber_value, (hcoeff c x hx b).1, (hcoeff c x hx b).2]
  refine ⟨A,r,t,?_,?_,hr,?_,conjugateLift_isLift G r hr,?_,?_⟩
  · constructor
    · intro x b
      exact congrArg vr (hr.1 x b)
    · intro c
      obtain ⟨g,hg,eg⟩ := hp.2.1 c
      obtain ⟨k,hk,ek⟩ := hq.2.1 c
      refine ⟨fun w => g w + k w, ?_, ?_⟩
      · have hu : ContDiffOn ℝ ∞ (fun w : (B × V) × B => w.2)
            (c.total.target ×ˢ Set.univ) := contDiff_snd.contDiffOn
        exact hu.prodMk (hg.add hk)
      · intro x hx b
        rw [hver c x hx b, eg x hx b, ek x hx b]
  · intro c x hx v
    refine ⟨hver c x hx v,?_⟩
    intro n e dz u
    let F := baseFrame G c x hx
    let R : B →ₗ[ℂ] CVec (RealT B V x) := (r x).comp F.symm.toLinearMap
    have hv : F.symm u = v := F.symm_apply_apply v
    have hR : R u = r x v := congrArg (r x) hv
    have he := coordinate_sum e (fiberD c.total x) R dz u
    rw [hR] at he
    change dz (fiberD c.total x (vr (r x v))) = _
    refine he.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    have hk := hcoeff c x hx (F.symm (e i))
    have h₁ : readCoord (fiberD c.total x) (R (e i)) =
        liftGamma10 G p c x hx (e i) := hk.1
    have h₂ : readCoord (fiberD c.total x) (barV (R (e i))) =
        liftGamma01 G q c x hx (e i) := hk.2
    rw [h₁,h₂]
  · intro c
    obtain ⟨g,hg,ho,eg⟩ := hpHol c
    refine ⟨g,hg,ho,?_⟩
    intro x hx b
    exact (hcoeff c x hx b).1.trans (eg x hx b)
  · intro c
    obtain ⟨g,hg,ho,eg⟩ := hqHol c
    refine ⟨g,hg,ho,?_⟩
    intro x hx b
    exact (hcoeff c x hx b).2.trans (eg x hx b)
  · intro x b
    obtain ⟨h₁,h₂⟩ := realLiftMap_types (r x) b
    refine ⟨h₁,h₂,rfl,?_⟩
    change vec (vr (r x b) + vr (r x b)) (0 : RealT B V x) =
      r x b + barV (r x b)
    apply vec_ext
    · rw [vr_vec, vr_add, vr_barV]
    · rw [vi_vec, vi_add, vi_barV, add_neg_cancel]

end ComplexFiberBundle.Geometry.HolomorphicConnections

end
