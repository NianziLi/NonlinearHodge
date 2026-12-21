import NonlinearBKNMorphism.Geometry.Energy.PrincipalJetFrames
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The local smooth adjoint-valued forms used in the fixed-curve
Dolbeault calculation of Li–Sheng, near line 2749. ScalarBar and
DbarAt are the real-differential tests from the quadratic differential
module. Local regularity is kept separate from extension by zero so
that changes of smooth splitting can be made on arbitrary open sets.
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

def weightZero (_ : ℂ) : ℂ := 1

def Off (j : CurveAtlas X ι) (a : Table ι L) : Prop :=
  ∀ i z, z ∉ (j.e i).target → a i z = 0

/-- Smoothness and the coframe and adjoint transition laws at a point.
The weights for degrees zero, (0,1) and (1,0) are respectively the
constant one, complex conjugation and the identity. -/
structure FormAt (P : Principal C j Y) (r : ℂ → ℂ) (a : Table ι L) (x : X) : Prop where
  smooth : ∀ i, x ∈ (j.e i).source → ∀ l : L →ₗ[ℂ] ℂ,
    ContDiffAt ℝ ∞ (fun w => l (a i w)) (j.e i x)
  glue : ∀ i k, x ∈ (j.e i).source → x ∈ (j.e k).source →
    a i (j.e i x) = r (j.jac i k x) • P.adjoint.g i k x (a k (j.e k x))

structure GlobalForm (P : Principal C j Y) (r : ℂ → ℂ) (a : Table ι L) : Prop where
  off : Off j a
  regular : ∀ x, FormAt P r a x

abbrev ZeroForm (P : Principal C j Y) := {u : Table ι L // GlobalForm P weightZero u}

def SameAt (j : CurveAtlas X ι) (x : X) (a b : Table ι L) : Prop :=
  ∀ i, x ∈ (j.e i).source → a i (j.e i x) = b i (j.e i x)

def SameNear (j : CurveAtlas X ι) (x : X) (a b : Table ι L) : Prop :=
  ∀ i, x ∈ (j.e i).source → a i =ᶠ[𝓝 (j.e i x)] b i

theorem near_coords (j : CurveAtlas X ι) (i : ι) (x : X)
    (hi : x ∈ (j.e i).source) {U : Set X} (hU : U ∈ 𝓝 x) :
    ∀ᶠ w in 𝓝 (j.e i x), w ∈ (j.e i).target ∧ (j.e i).symm w ∈ U := by
  have ht := (j.e i).map_source hi
  have h : U ∈ 𝓝 ((j.e i).symm (j.e i x)) := by
    rw [(j.e i).left_inv hi]
    exact hU
  have h₁ : ∀ᶠ w in 𝓝 (j.e i x), w ∈ (j.e i).target :=
    (j.e i).open_target.mem_nhds ht
  exact h₁.and (((j.e i).symm.continuousAt ht).tendsto.eventually h)

theorem SameNear.values {a b : Table ι L} {x : X} (h : SameNear j x a b) :
    SameAt j x a b := fun i hi => (h i hi).eq_of_nhds

theorem sameNear_of_local {a b : Table ι L} {x : X} {U : Set X}
    (hU : U ∈ 𝓝 x) (h : ∀ y ∈ U, SameAt j y a b) : SameNear j x a b := by
  intro i hi
  refine (near_coords j i x hi hU).mono ?_
  intro w hw
  have e := h _ hw.2 i ((j.e i).map_target hw.1)
  rw [(j.e i).right_inv hw.1] at e
  exact e

/-- Glue tables by taking the chart indexed by the base point. The
local agreement lemma ensures this operation preserves all germs. -/
def patch (j : CurveAtlas X ι) (a : X → Table ι L) : Table ι L := fun i z =>
  if z ∈ (j.e i).target then a ((j.e i).symm z) i z else 0

theorem patch_off (j : CurveAtlas X ι) (a : X → Table ι L) : Off j (patch j a) := by
  intro i z hz
  simp only [patch, if_neg hz]

theorem patch_near {a : X → Table ι L} {b : Table ι L} {x : X} {U : Set X}
    (hU : U ∈ 𝓝 x) (h : ∀ y ∈ U, SameAt j y (a y) b) :
    SameNear j x (patch j a) b := by
  intro i hi
  refine (near_coords j i x hi hU).mono ?_
  intro w hw
  have e := h _ hw.2 i ((j.e i).map_target hw.1)
  rw [(j.e i).right_inv hw.1] at e
  simp only [patch, if_pos hw.1]
  exact e

namespace FormAt

variable {r : ℂ → ℂ} {a b : Table ι L} {x : X}

theorem zero (P : Principal C j Y) (r : ℂ → ℂ) (x : X) :
    FormAt P r 0 x := by
  constructor
  · intro i hi l
    change ContDiffAt ℝ ∞ (fun _ : ℂ => l (0 : L)) (j.e i x)
    exact contDiffAt_const
  · intro i k hi hk
    simp only [Pi.zero_apply, map_zero, smul_zero]

theorem add (ha : FormAt P r a x) (hb : FormAt P r b x) :
    FormAt P r (a + b) x := by
  constructor
  · intro i hi l
    simp only [Pi.add_apply, map_add]
    exact (ha.smooth i hi l).add (hb.smooth i hi l)
  · intro i k hi hk
    simp only [Pi.add_apply, ha.glue i k hi hk, hb.glue i k hi hk, map_add, smul_add]

theorem neg (ha : FormAt P r a x) : FormAt P r (-a) x := by
  constructor
  · intro i hi l
    simp only [Pi.neg_apply, map_neg]
    exact (ha.smooth i hi l).neg
  · intro i k hi hk
    simp only [Pi.neg_apply, ha.glue i k hi hk, map_neg, smul_neg]

theorem congr (hb : FormAt P r b x) (e : SameNear j x a b) : FormAt P r a x := by
  constructor
  · intro i hi l
    exact (hb.smooth i hi l).congr_of_eventuallyEq
      ((e i hi).mono (fun _ h => congrArg l h))
  · intro i k hi hk
    rw [e.values i hi, e.values k hk]
    exact hb.glue i k hi hk

theorem sum {κ : Type*} (f : κ → Table ι L) (h : ∀ k, FormAt P r (f k) x)
    (s : Finset κ) : FormAt P r (∑ k ∈ s, f k) x := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact zero P r x
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (h k).add ih

end FormAt

namespace GlobalForm

variable {r : ℂ → ℂ} {a b : Table ι L}

theorem zero (P : Principal C j Y) (r : ℂ → ℂ) : GlobalForm P r 0 :=
  ⟨fun _ _ _ => rfl, FormAt.zero P r⟩

theorem add (ha : GlobalForm P r a) (hb : GlobalForm P r b) :
    GlobalForm P r (a + b) := by
  refine ⟨?_, fun x => (ha.regular x).add (hb.regular x)⟩
  intro i z hz
  simp only [Pi.add_apply, ha.off i z hz, hb.off i z hz, add_zero]

theorem neg (ha : GlobalForm P r a) : GlobalForm P r (-a) := by
  refine ⟨?_, fun x => (ha.regular x).neg⟩
  intro i z hz
  simp only [Pi.neg_apply, ha.off i z hz, neg_zero]

end GlobalForm

theorem tables_equal {a b : Table ι L} (ha : Off j a) (hb : Off j b)
    (h : ∀ x, SameAt j x a b) : a = b := by
  funext i z
  by_cases hz : z ∈ (j.e i).target
  · have e := h _ i ((j.e i).map_target hz)
    rw [(j.e i).right_inv hz] at e
    exact e
  · rw [ha i z hz, hb i z hz]

def dscalar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + I * fderiv ℝ f z I)

theorem scalar_spec {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    ScalarBar f z (dscalar f z) := by
  refine ⟨_, hf.hasFDerivAt, ?_⟩
  unfold dscalar
  calc
    fderiv ℝ f z I = -(I * I) * fderiv ℝ f z I := by rw [I_mul_I, neg_neg, one_mul]
    _ = _ := by ring

theorem scalar_unique {f : ℂ → ℂ} {z b c : ℂ}
    (hb : ScalarBar f z b) (hc : ScalarBar f z c) : b = c := by
  obtain ⟨D, hD, eD⟩ := hb
  obtain ⟨F, hF, eF⟩ := hc
  have e := hD.unique hF
  subst F
  have k := mul_left_cancel₀ I_ne_zero (eD.symm.trans eF)
  have t := congrArg (fun x : ℂ => D 1 - x) k
  change D 1 - (D 1 - 2 * b) = D 1 - (D 1 - 2 * c) at t
  rw [sub_sub_cancel, sub_sub_cancel] at t
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) t

theorem bar_unique {f : ℂ → L} {z : ℂ} {b c : L}
    (hb : DbarAt f z b) (hc : DbarAt f z c) : b = c := by
  apply separate
  intro l
  exact scalar_unique (hb l) (hc l)

theorem bar_congr {f g : ℂ → L} {z : ℂ} {b : L}
    (hf : DbarAt f z b) (e : g =ᶠ[𝓝 z] f) : DbarAt g z b := by
  intro l
  obtain ⟨D, hD, h⟩ := hf l
  exact ⟨D, hD.congr_of_eventuallyEq (e.mono (fun _ he => congrArg l he)), h⟩

theorem bar_zero (z : ℂ) : DbarAt (fun _ => (0 : L)) z 0 := by
  intro l
  simp only [map_zero]
  exact ScalarBar.ofHol (by apply differentiableAt_const)

theorem bar_add {f g : ℂ → L} {z : ℂ} {b c : L}
    (hf : DbarAt f z b) (hg : DbarAt g z c) :
    DbarAt (fun w => f w + g w) z (b + c) := by
  intro l
  obtain ⟨D, hD, eD⟩ := hf l
  obtain ⟨F, hF, eF⟩ := hg l
  simp only [map_add]
  refine ⟨_, hD.add hF, ?_⟩
  change D I + F I = I * (D 1 + F 1 - 2 * (l b + l c))
  rw [eD, eF]
  ring

theorem bar_neg {f : ℂ → L} {z : ℂ} {b : L} (hf : DbarAt f z b) :
    DbarAt (fun w => -f w) z (-b) := by
  intro l
  obtain ⟨D, hD, eD⟩ := hf l
  simp only [map_neg]
  refine ⟨_, hD.neg, ?_⟩
  change -(D I) = I * (-(D 1) - 2 * (-l b))
  rw [eD]
  ring

theorem scalar_smooth {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (dscalar f) z := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) z := hf.fderiv_right (by simp)
  have h1 : ContDiffAt ℝ ∞ (fun w => fderiv ℝ f w 1) z :=
    hd.clm_apply contDiffAt_const
  have hi : ContDiffAt ℝ ∞ (fun w => fderiv ℝ f w I) z :=
    hd.clm_apply contDiffAt_const
  unfold dscalar
  exact contDiffAt_const.mul (h1.add (contDiffAt_const.mul hi))

theorem scalar_mul_hol {f g : ℂ → ℂ} {z b : ℂ}
    (hf : ScalarBar f z b) (hg : DifferentiableAt ℂ g z) :
    ScalarBar (fun w => f w * g w) z (b * g z) := by
  obtain ⟨D, hD, eD⟩ := hf
  obtain ⟨F, hF, eF⟩ := ScalarBar.ofHol hg
  refine ⟨_, hD.mul hF, ?_⟩
  simp [eD, eF, smul_eq_mul] <;> ring

theorem scalar_sum (f : Fin n → ℂ → ℂ) (b : Fin n → ℂ) (z : ℂ)
    (h : ∀ k, ScalarBar (f k) z (b k)) (s : Finset (Fin n)) :
    ScalarBar (fun w => ∑ k ∈ s, f k w) z (∑ k ∈ s, b k) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ScalarBar.ofHol (by apply differentiableAt_const)
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    obtain ⟨D, hD, eD⟩ := h k
    obtain ⟨F, hF, eF⟩ := ih
    refine ⟨_, hD.add hF, ?_⟩
    simp [eD, eF] <;> ring

theorem smooth_sum {κ V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : κ → ℂ → V) (z : ℂ) (h : ∀ k, ContDiffAt ℝ ∞ (f k) z) (s : Finset κ) :
    ContDiffAt ℝ ∞ (fun w => ∑ k ∈ s, f k w) z := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact contDiffAt_const
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k).add ih

/-- The conjugate Jacobian in the transformation of a Dolbeault derivative. -/
theorem scalar_comp_hol {f g : ℂ → ℂ} {z b : ℂ}
    (hf : ScalarBar f (g z) b) (hg : DifferentiableAt ℂ g z) :
    ScalarBar (fun w => f (g w)) z (star (deriv g z) * b) := by
  obtain ⟨D, hD, eD⟩ := hf
  refine ⟨_, hD.comp z (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ), ?_⟩
  change D (I * deriv g z) = I * (D (1 * deriv g z) - 2 * (star (deriv g z) * b))
  rw [one_mul]
  let r := deriv g z
  have sr (a : ℝ) (u : ℂ) : a • u = (a : ℂ) * u := Algebra.smul_def a u
  have e1 : D r = r.re • D 1 + r.im • D I := by
    calc
      D r = D (r.re • (1 : ℂ) + r.im • I) := by
        apply congrArg D
        apply Complex.ext <;> simp [sr, Complex.mul_re, Complex.mul_im]
      _ = _ := by rw [map_add, map_smul, map_smul]
  have e2 : D (I * r) = r.re • D I - r.im • D 1 := by
    calc
      D (I * r) = D (r.re • I - r.im • (1 : ℂ)) := by
        apply congrArg D
        apply Complex.ext <;> simp [sr, Complex.mul_re, Complex.mul_im]
      _ = _ := by rw [map_sub, map_smul, map_smul]
  change D (I * r) = I * (D r - 2 * (star r * b))
  rw [e2, e1, eD]
  apply Complex.ext <;>
    simp [sr, Complex.star_def, Complex.mul_re, Complex.mul_im] <;> ring

def dvalue (B : Module.Basis (Fin n) ℂ L) (u : ℂ → L) (z : ℂ) : L :=
  ∑ k, dscalar (fun w => B.coord k (u w)) z • B k

theorem dvalue_spec (B : Module.Basis (Fin n) ℂ L) (u : ℂ → L) (z : ℂ)
    (h : ∀ l : L →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun w => l (u w)) z) :
    DbarAt u z (dvalue B u z) := by
  intro l
  have e : (fun w => l (u w)) = fun w => ∑ k, B.coord k (u w) * l (B k) :=
    funext (fun w => basis_eval B l (u w))
  rw [e]
  simp only [dvalue, map_sum, map_smul, smul_eq_mul]
  refine scalar_sum (fun k w => B.coord k (u w) * l (B k))
    (fun k => dscalar (fun w => B.coord k (u w)) z * l (B k)) z ?_ Finset.univ
  intro k
  exact scalar_mul_hol (scalar_spec ((h (B.coord k)).differentiableAt (by simp)))
    (by apply differentiableAt_const)

theorem dvalue_smooth (B : Module.Basis (Fin n) ℂ L) (u : ℂ → L) (z : ℂ)
    (h : ∀ l : L →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun w => l (u w)) z)
    (l : L →ₗ[ℂ] ℂ) : ContDiffAt ℝ ∞ (fun w => l (dvalue B u w)) z := by
  simp only [dvalue, map_sum, map_smul, smul_eq_mul]
  refine smooth_sum (fun k w => dscalar (fun t => B.coord k (u t)) w * l (B k))
    z ?_ Finset.univ
  intro k
  exact (scalar_smooth (h (B.coord k))).mul contDiffAt_const

theorem hol_action (B : Module.Basis (Fin n) ℂ L) (T : ℂ → L →ₗ[ℂ] L)
    (u : ℂ → L) (z : ℂ) (d : L)
    (hT : ∀ (v : L) (l : L →ₗ[ℂ] ℂ), DifferentiableAt ℂ (fun w => l (T w v)) z)
    (hu : DbarAt u z d) : DbarAt (fun w => T w (u w)) z (T z d) := by
  intro l
  change ScalarBar (fun w => l (T w (u w))) z (l (T z d))
  have e : (fun w => l (T w (u w))) =
      fun w => ∑ k, B.coord k (u w) * l (T w (B k)) := by
    funext w
    exact basis_eval B (l.comp (T w)) (u w)
  have e' : l (T z d) = ∑ k, B.coord k d * l (T z (B k)) :=
    basis_eval B (l.comp (T z)) d
  rw [e, e']
  refine scalar_sum (fun k w => B.coord k (u w) * l (T w (B k)))
    (fun k => B.coord k d * l (T z (B k))) z ?_ Finset.univ
  intro k
  exact scalar_mul_hol (hu (B.coord k)) (hT (B k) l)

theorem smooth_action (B : Module.Basis (Fin n) ℂ L) (T : ℂ → L →ₗ[ℂ] L)
    (u : ℂ → L) (z : ℂ)
    (hT : ∀ (v : L) (l : L →ₗ[ℂ] ℂ), ContDiffAt ℝ ∞ (fun w => l (T w v)) z)
    (hu : ∀ l : L →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun w => l (u w)) z)
    (l : L →ₗ[ℂ] ℂ) : ContDiffAt ℝ ∞ (fun w => l (T w (u w))) z := by
  have e : (fun w => l (T w (u w))) =
      fun w => ∑ k, B.coord k (u w) * l (T w (B k)) := by
    funext w
    exact basis_eval B (l.comp (T w)) (u w)
  rw [e]
  refine smooth_sum (fun k w => B.coord k (u w) * l (T w (B k))) z ?_ Finset.univ
  intro k
  exact (hu (B.coord k)).mul (hT (B k) l)

/-- The reference principal Dolbeault derivative of a gauge parameter. -/
def dZero (P : Principal C j Y) (u : Table ι L) : Table ι L := fun i z =>
  if z ∈ (j.e i).target then dvalue C.B (u i) z else 0

theorem dZero_spec {u : Table ι L} {x : X} (h : FormAt P weightZero u x)
    (i : ι) (hi : x ∈ (j.e i).source) :
    DbarAt (u i) (j.e i x) (dZero P u i (j.e i x)) := by
  simp only [dZero, if_pos ((j.e i).map_source hi)]
  exact dvalue_spec C.B (u i) _ (h.smooth i hi)

theorem dZero_form {u : Table ι L} {U : Set X} (hU : IsOpen U)
    (hu : ∀ x ∈ U, FormAt P weightZero u x) (x : X) (hx : x ∈ U) :
    FormAt P star (dZero P u) x := by
  constructor
  · intro i hi l
    have h := dvalue_smooth C.B (u i) (j.e i x) ((hu x hx).smooth i hi) l
    have hn : ∀ᶠ w in 𝓝 (j.e i x), w ∈ (j.e i).target :=
      (j.e i).open_target.mem_nhds ((j.e i).map_source hi)
    refine h.congr_of_eventuallyEq ?_
    refine hn.mono ?_
    intro w hw
    simp only [dZero, if_pos hw]
  · intro i k hi hk
    let τ := fun w => j.e k ((j.e i).symm w)
    let T := fun w => (P.adjoint.g i k ((j.e i).symm w)).toLinearMap
    have ht : DifferentiableAt ℂ τ (j.e i x) := j.compatible i k x hi hk
    have et : τ (j.e i x) = j.e k x := by
      dsimp only [τ]
      rw [(j.e i).left_inv hi]
    have h0 : DbarAt (u k) (τ (j.e i x)) (dZero P u k (j.e k x)) := by
      rw [et]
      exact dZero_spec (hu x hx) k hk
    have hc : DbarAt (fun w => u k (τ w)) (j.e i x)
        (star (j.jac i k x) • dZero P u k (j.e k x)) := by
      intro l
      rw [map_smul]
      exact scalar_comp_hol (f := fun w => l (u k w)) (g := τ) (h0 l) ht
    have hT : ∀ (v : L) (l : L →ₗ[ℂ] ℂ),
        DifferentiableAt ℂ (fun w => l (T w v)) (j.e i x) :=
      fun v l => P.adjoint.hol i k x hi hk v l
    have hd := hol_action C.B T (fun w => u k (τ w)) (j.e i x)
      (star (j.jac i k x) • dZero P u k (j.e k x)) hT hc
    have hn := near_coords j i x hi
      (inter_mem (hU.mem_nhds hx) ((j.e k).open_source.mem_nhds hk))
    have he : u i =ᶠ[𝓝 (j.e i x)] (fun w => T w (u k (τ w))) := by
      refine hn.mono ?_
      intro w hw
      have h := (hu _ hw.2.1).glue i k ((j.e i).map_target hw.1) hw.2.2
      simp only [(j.e i).right_inv hw.1, weightZero, one_smul] at h
      exact h
    have h := bar_congr hd he
    have eT : T (j.e i x) = (P.adjoint.g i k x).toLinearMap := by
      dsimp only [T]
      rw [(j.e i).left_inv hi]
    rw [eT, map_smul] at h
    exact bar_unique (dZero_spec (hu x hx) i hi) h

end ComplexFiberBundle.Geometry.Energy.HiggsJets

end
