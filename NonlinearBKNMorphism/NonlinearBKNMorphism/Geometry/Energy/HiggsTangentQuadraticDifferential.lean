import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Tactic.Ring

/-!
Li–Sheng, arXiv:2602.13838v3, Joint moduli spaces of stable Higgs
bundles, line 2749, the quadratic differential in Lemma 6.24,
citing CTW25, Proposition 7.4.

A holomorphic coordinate cover represents j. The transition functions
of ad P in holomorphic principal frames represent the part of J used
by the deformation complex. The computation applies to every such
holomorphic Lie algebra bundle, including those arising from stable
G-Higgs bundles.

The vertical tangent classes are written in the Dolbeault presentation
ker D'' / im D''. The coefficient 1/(2i) follows the convention of the
paper. We calculate the antiholomorphic derivative of the pairing in
an arbitrary smooth splitting. Its only possible contribution is the
infinitesimal frame-change term, which vanishes by cyclicity of trace.
The frameChange identity includes the coordinate change and the
simultaneous adjoint action.

All local coefficients are extended by zero off their coordinate
patch. This makes equality of their tables equality of sections.
This uses the scalar restriction lemmas from Mathlib.
-/

noncomputable section

open Complex LieAlgebra
open scoped BigOperators ContDiff

namespace NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

/-- The equation ∂̄f(z) = b, written using the real differential.
For D = df(z), it is equivalent to (D(1) + i D(i))/2 = b. -/
def ScalarBar (f : ℂ → ℂ) (z b : ℂ) : Prop :=
  ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt f D z ∧ D I = I * (D 1 - 2 * b)

namespace ScalarBar

variable {f g : ℂ → ℂ} {z b d : ℂ}

theorem ofHol (h : DifferentiableAt ℂ f z) : ScalarBar f z 0 := by
  let A := fderiv ℂ f z
  refine ⟨A.restrictScalars ℝ, ?_, ?_⟩
  · exact h.hasFDerivAt.restrictScalars ℝ
  · change A I = I * (A 1 - 2 * 0)
    simpa only [smul_eq_mul, mul_one, mul_zero, sub_zero] using
      (map_smul A I (1 : ℂ))

/-- The Cauchy–Riemann implication, by expressing the real differential
on the real basis (1,i) as multiplication by D(1). -/
theorem hol (h : ScalarBar f z 0) : DifferentiableAt ℂ f z := by
  obtain ⟨D, hD, e⟩ := h
  rw [mul_zero, sub_zero] at e
  let A : ℂ →L[ℂ] ℂ := (D 1) • ContinuousLinearMap.id ℂ ℂ
  have sr (r : ℝ) (u : ℂ) : r • u = (r : ℂ) * u :=
    Algebra.smul_def r u
  have eq : A.restrictScalars ℝ = D := by
    apply ContinuousLinearMap.ext
    intro w
    change D 1 * w = D w
    calc
      D 1 * w = D 1 * ((w.re : ℂ) + (w.im : ℂ) * I) := by
        rw [Complex.re_add_im]
      _ = w.re • D 1 + w.im • D I := by
        rw [e, sr, sr]
        ring
      _ = D (w.re • (1 : ℂ) + w.im • I) := by
        rw [map_add, map_smul, map_smul]
      _ = D w := by
        rw [sr, sr, mul_one, Complex.re_add_im]
  have hA : HasFDerivAt f A z :=
    hasFDerivAt_of_restrictScalars (𝕜 := ℝ) (f' := A) hD eq
  exact hA.differentiableAt

theorem fixed (z c : ℂ) : ScalarBar (fun _ => c) z 0 := by
  apply ofHol
  apply differentiableAt_const

theorem add (hf : ScalarBar f z b) (hg : ScalarBar g z d) :
    ScalarBar (fun w => f w + g w) z (b + d) := by
  obtain ⟨D, hD, eD⟩ := hf
  obtain ⟨E, hE, eE⟩ := hg
  refine ⟨_, hD.add hE, ?_⟩
  simp only [add_apply, eD, eE]
  ring

theorem mul (hf : ScalarBar f z b) (hg : ScalarBar g z d) :
    ScalarBar (fun w => f w * g w) z (f z * d + b * g z) := by
  obtain ⟨D, hD, eD⟩ := hf
  obtain ⟨E, hE, eE⟩ := hg
  refine ⟨_, hD.mul hE, ?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul, eD, eE]
  ring

theorem scale (hf : ScalarBar f z b) (c : ℂ) :
    ScalarBar (fun w => c * f w) z (c * b) := by
  simpa only [zero_mul, add_zero] using (fixed z c).mul hf

theorem sum {ι : Type*} (s : Finset ι) (u : ι → ℂ → ℂ) (t : ι → ℂ)
    (h : ∀ i, ScalarBar (u i) z (t i)) :
    ScalarBar (fun w => ∑ i ∈ s, u i w) z (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using fixed z 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end ScalarBar

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- Holomorphicity in every linear coordinate of the Lie algebra. -/
def HolAt (f : ℂ → L) (z : ℂ) : Prop :=
  ∀ l : L →ₗ[ℂ] ℂ, DifferentiableAt ℂ (fun w => l (f w)) z

/-- The Lie-algebra-valued Dolbeault derivative, tested in linear
coordinates. The finite-dimensional pairing calculation below uses a
basis to pass from these coordinates to a varying second argument. -/
def DbarAt (f : ℂ → L) (z : ℂ) (b : L) : Prop :=
  ∀ l : L →ₗ[ℂ] ℂ, ScalarBar (fun w => l (f w)) z (l b)

namespace DbarAt

variable {f g : ℂ → L} {z : ℂ} {b d : L}

theorem zero (z : ℂ) : DbarAt (fun _ => (0 : L)) z 0 := by
  intro l
  simp only [map_zero]
  exact ScalarBar.fixed z 0

theorem add (hf : DbarAt f z b) (hg : DbarAt g z d) :
    DbarAt (fun w => f w + g w) z (b + d) := by
  intro l
  simp only [map_add]
  exact (hf l).add (hg l)

theorem scale (hf : DbarAt f z b) (c : ℂ) :
    DbarAt (fun w => c • f w) z (c • b) := by
  intro l
  simp only [map_smul, smul_eq_mul]
  exact (hf l).scale c

/-- Leibniz rule with a holomorphic second factor. -/
theorem pair [FiniteDimensional ℂ L] (B : L →ₗ[ℂ] L →ₗ[ℂ] ℂ)
    (hf : DbarAt f z b) (hg : HolAt g z) :
    ScalarBar (fun w => B (f w) (g w)) z (B b (g z)) := by
  let e := Module.finBasis ℂ L
  have expand (x y : L) : B x y = ∑ i, e.coord i y * B x (e i) := by
    calc
      B x y = B x (∑ i, e.coord i y • e i) :=
        congrArg (B x) (e.sum_repr y).symm
      _ = ∑ i, e.coord i y * B x (e i) := by
        simp only [map_sum, map_smul, smul_eq_mul]
  have he : (fun w => B (f w) (g w)) =
      (fun w => ∑ i, e.coord i (g w) * B (f w) (e i)) :=
    funext (fun w => expand (f w) (g w))
  rw [he, expand b (g z)]
  refine ScalarBar.sum (z := z) Finset.univ
    (fun i w => e.coord i (g w) * B (f w) (e i))
    (fun i => e.coord i (g z) * B b (e i)) ?_
  intro i
  have h := (ScalarBar.ofHol (hg (e.coord i))).mul (hf (B.flip (e i)))
  rw [zero_mul, add_zero] at h
  exact h

end DbarAt

section Killing

/-- Infinitesimal frame changes pair to zero with the Higgs coefficient.
Here κ is Mathlib's Killing form, computed as the trace of two adjoints. -/
theorem killing_bracket (a u : L) :
    killingForm ℂ L ⁅a, u⁆ a = 0 := by
  let A := ad ℂ L a
  let U := ad ℂ L u
  have e : ad ℂ L ⁅a, u⁆ = A * U - U * A := by
    apply LinearMap.ext
    intro x
    change ⁅⁅a, u⁆, x⁆ = ⁅a, ⁅u, x⁆⁆ - ⁅u, ⁅a, x⁆⁆
    rw [leibniz_lie, add_sub_cancel_right]
  change LinearMap.trace ℂ L (ad ℂ L ⁅a, u⁆ * A) = 0
  rw [e, sub_mul, map_sub, mul_assoc A U A,
    LinearMap.trace_mul_comm, sub_self]

/-- Invariance of κ under each Lie algebra frame isomorphism, proved
by conjugating the product of the two adjoint endomorphisms. -/
theorem killing_transport (T : L ≃ₗ[ℂ] L)
    (hT : ∀ p a : L, T ⁅p, a⁆ = ⁅T p, T a⁆) (p a : L) :
    killingForm ℂ L (T p) (T a) = killingForm ℂ L p a := by
  let F : Module.End ℂ L := T.toLinearMap
  let S : Module.End ℂ L := T.symm.toLinearMap
  let M : Module.End ℂ L := ad ℂ L p * ad ℂ L a
  have e : ad ℂ L (T p) * ad ℂ L (T a) = F * (M * S) := by
    apply LinearMap.ext
    intro x
    change ⁅T p, ⁅T a, x⁆⁆ = T ⁅p, ⁅a, T.symm x⁆⁆
    rw [hT, hT, T.apply_symm_apply]
  have inv : S * F = 1 := by
    apply LinearMap.ext
    intro x
    exact T.symm_apply_apply x
  change LinearMap.trace ℂ L (ad ℂ L (T p) * ad ℂ L (T a)) =
    LinearMap.trace ℂ L M
  rw [e, LinearMap.trace_mul_comm, mul_assoc M S F, inv, mul_one]

theorem killing_smul (c : ℂ) (p a : L) :
    killingForm ℂ L (c • p) a = c * killingForm ℂ L p a := by
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- For the first-order field (a + εp) dz, the new variation is
r Ad(g)p + [r Ad(g)a,u], where r is the coordinate Jacobian. The
quadratic coefficient acquires exactly the square of that Jacobian. -/
theorem frameChange (T : L ≃ₗ[ℂ] L)
    (hT : ∀ p a : L, T ⁅p, a⁆ = ⁅T p, T a⁆)
    (r : ℂ) (p a u : L) :
    killingForm ℂ L (r • T p + ⁅r • T a, u⁆) (r • T a) =
      r ^ 2 * killingForm ℂ L p a := by
  rw [map_add, LinearMap.add_apply, killing_bracket, add_zero,
    killing_smul, map_smul, smul_eq_mul, killing_transport T hT]
  ring

end Killing

/-- A holomorphic coordinate cover of the fixed Riemann surface. -/
structure CurveAtlas (X : Type*) [TopologicalSpace X] (ι : Type*) where
  e : ι → OpenPartialHomeomorph X ℂ
  cover : ∀ x : X, ∃ i, x ∈ (e i).source
  compatible : ∀ i k x, x ∈ (e i).source → x ∈ (e k).source →
    DifferentiableAt ℂ (fun z => e k ((e i).symm z)) (e i x)

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- dz_k/dz_i at a point of the overlap. -/
def CurveAtlas.jac (j : CurveAtlas X ι) (i k : ι) (x : X) : ℂ :=
  deriv (fun z => j.e k ((j.e i).symm z)) (j.e i x)

/-- Coordinate description of H⁰(Σ,K_j^{⊗2}). -/
def quadratic (j : CurveAtlas X ι) : Submodule ℂ (ι → ℂ → ℂ) where
  carrier := {q | (∀ i z, z ∉ (j.e i).target → q i z = 0) ∧
    (∀ i z, z ∈ (j.e i).target → DifferentiableAt ℂ (q i) z) ∧
    ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
      q i (j.e i x) = (j.jac i k x) ^ 2 * q k (j.e k x)}
  zero_mem' := by
    refine ⟨?_, ?_, ?_⟩
    · intro i z hz
      rfl
    · intro i z hz
      change DifferentiableAt ℂ (fun _ : ℂ => (0 : ℂ)) z
      apply differentiableAt_const
    · intro i k x hi hk
      simp only [Pi.zero_apply, mul_zero]
  add_mem' := by
    intro q r hq hr
    refine ⟨?_, ?_, ?_⟩
    · intro i z hz
      change q i z + r i z = 0
      rw [hq.1 i z hz, hr.1 i z hz, zero_add]
    · intro i z hz
      exact (hq.2.1 i z hz).add (hr.2.1 i z hz)
    · intro i k x hi hk
      simp only [Pi.add_apply, hq.2.2 i k x hi hk,
        hr.2.2 i k x hi hk, mul_add]
  smul_mem' := by
    intro c q hq
    refine ⟨?_, ?_, ?_⟩
    · intro i z hz
      change c • q i z = 0
      rw [hq.1 i z hz, smul_zero]
    · intro i z hz
      have hc : DifferentiableAt ℂ (fun _ : ℂ => c) z := by
        apply differentiableAt_const
      exact hc.mul (hq.2.1 i z hz)
    · intro i k x hi hk
      simp only [Pi.smul_apply, smul_eq_mul, hq.2.2 i k x hi hk]
      ring

variable {j : CurveAtlas X ι}

/-- The holomorphic transition cocycle of the adjoint bundle in
principal frames over j. For a principal G-bundle these maps are
Ad(g_ik). Their preservation of the Lie bracket is part of being Lie
algebra frame changes. Preservation of the Killing form was proved above. -/
structure AdjointFrames (j : CurveAtlas X ι) (V : Type*)
    [LieRing V] [LieAlgebra ℂ V] where
  g : ι → ι → X → (V ≃ₗ[ℂ] V)
  unitLaw : ∀ i x, x ∈ (j.e i).source → ∀ v, g i i x v = v
  cocycle : ∀ i k m x, x ∈ (j.e i).source → x ∈ (j.e k).source →
    x ∈ (j.e m).source → ∀ v, g i k x (g k m x v) = g i m x v
  bracket : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
    ∀ v w : V, g i k x ⁅v, w⁆ = ⁅g i k x v, g i k x w⁆
  hol : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
    ∀ v : V, HolAt (fun z => g i k ((j.e i).symm z) v) (j.e i x)

/-- A holomorphic section Φ of ad P ⊗ K_j, written a_i dz_i. -/
structure HiggsField (J : AdjointFrames j L) where
  a : ι → ℂ → L
  off : ∀ i z, z ∉ (j.e i).target → a i z = 0
  hol : ∀ i z, z ∈ (j.e i).target → HolAt (a i) z
  glue : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
    a i (j.e i x) = j.jac i k x • J.g i k x (a k (j.e k x))

/-- Smooth adjoint-valued coefficients. The weights 1, id, and star give
zero-forms, (1,0)-forms, and (0,1)-forms respectively. -/
def forms (J : AdjointFrames j L) (r : ℂ → ℂ) :
    Submodule ℂ (ι → ℂ → L) where
  carrier := {f | (∀ i z, z ∉ (j.e i).target → f i z = 0) ∧
    (∀ i z, z ∈ (j.e i).target → ∀ l : L →ₗ[ℂ] ℂ,
      ContDiffAt ℝ ∞ (fun w => l (f i w)) z) ∧
    ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
      f i (j.e i x) = r (j.jac i k x) • J.g i k x (f k (j.e k x))}
  zero_mem' := by
    refine ⟨?_, ?_, ?_⟩
    · intro i z hz
      rfl
    · intro i z hz l
      simp only [Pi.zero_apply, map_zero]
      apply contDiffAt_const
    · intro i k x hi hk
      simp only [Pi.zero_apply, map_zero, smul_zero]
  add_mem' := by
    intro f g hf hg
    refine ⟨?_, ?_, ?_⟩
    · intro i z hz
      change f i z + g i z = 0
      rw [hf.1 i z hz, hg.1 i z hz, zero_add]
    · intro i z hz l
      simp only [Pi.add_apply, map_add]
      exact (hf.2.1 i z hz l).add (hg.2.1 i z hz l)
    · intro i k x hi hk
      simp only [Pi.add_apply, hf.2.2 i k x hi hk,
        hg.2.2 i k x hi hk, map_add, smul_add]
  smul_mem' := by
    intro c f hf
    refine ⟨?_, ?_, ?_⟩
    · intro i z hz
      change c • f i z = 0
      rw [hf.1 i z hz, smul_zero]
    · intro i z hz l
      simp only [Pi.smul_apply, map_smul, smul_eq_mul]
      have hc : ContDiffAt ℝ ∞ (fun _ : ℂ => c) z := by
        apply contDiffAt_const
      exact hc.mul (hf.2.1 i z hz l)
    · intro i k x hi hk
      simp only [Pi.smul_apply, hf.2.2 i k x hi hk, map_smul]
      exact smul_comm c (r (j.jac i k x)) _

variable {J : AdjointFrames j L}

/-- Normalization in D'' = ∂̄_{A_J} + Φ/(2i). -/
def higgsFactor : ℂ := 1 / (2 * I)

/-- Vertical deformation cocycles (β,ψ). In a holomorphic frame the
coefficient of dbar(z) ∧ dz in D''(β,ψ) is
∂̄ψ − (1/(2i))[a,β]. Harmonic gauge is unnecessary for descent. -/
def cycles (H : HiggsField J) :
    Submodule ℂ ((ι → ℂ → L) × (ι → ℂ → L)) where
  carrier := {v | v.1 ∈ forms J star ∧ v.2 ∈ forms J id ∧
    ∀ i z, z ∈ (j.e i).target →
      DbarAt (v.2 i) z (higgsFactor • ⁅H.a i z, v.1 i z⁆)}
  zero_mem' := by
    refine ⟨(forms J star).zero_mem, (forms J id).zero_mem, ?_⟩
    intro i z hz
    change DbarAt (fun _ => (0 : L)) z
      (higgsFactor • ⁅H.a i z, (0 : L)⁆)
    rw [lie_zero, smul_zero]
    exact DbarAt.zero z
  add_mem' := by
    intro v w hv hw
    refine ⟨(forms J star).add_mem hv.1 hw.1,
      (forms J id).add_mem hv.2.1 hw.2.1, ?_⟩
    intro i z hz
    change DbarAt (fun t => v.2 i t + w.2 i t) z
      (higgsFactor • ⁅H.a i z, v.1 i z + w.1 i z⁆)
    rw [lie_add, smul_add]
    exact DbarAt.add (hv.2.2 i z hz) (hw.2.2 i z hz)
  smul_mem' := by
    intro c v hv
    refine ⟨(forms J star).smul_mem c hv.1,
      (forms J id).smul_mem c hv.2.1, ?_⟩
    intro i z hz
    change DbarAt (fun t => c • v.2 i t) z
      (higgsFactor • ⁅H.a i z, c • v.1 i z⁆)
    rw [lie_smul, smul_comm higgsFactor c]
    exact DbarAt.scale (hv.2.2 i z hz) c

/-- Exact cocycles D''u coming from smooth infinitesimal gauge changes.
Both components of the deformation are retained in the equivalence
relation. -/
def gauges (H : HiggsField J) : Submodule ℂ (cycles H) where
  carrier := {v | ∃ u : ι → ℂ → L, u ∈ forms J (fun _ => 1) ∧
    (∀ i z, z ∈ (j.e i).target → DbarAt (u i) z (v.val.1 i z)) ∧
    ∀ i z, v.val.2 i z = higgsFactor • ⁅H.a i z, u i z⁆}
  zero_mem' := by
    refine ⟨0, (forms J (fun _ => 1)).zero_mem, ?_, ?_⟩
    · intro i z hz
      exact DbarAt.zero z
    · intro i z
      change (0 : L) = higgsFactor • ⁅H.a i z, (0 : L)⁆
      rw [lie_zero, smul_zero]
  add_mem' := by
    intro v w hv hw
    obtain ⟨u, hu, bu, pu⟩ := hv
    obtain ⟨t, ht, bt, pt⟩ := hw
    refine ⟨u + t, (forms J (fun _ => 1)).add_mem hu ht, ?_, ?_⟩
    · intro i z hz
      exact DbarAt.add (bu i z hz) (bt i z hz)
    · intro i z
      change v.val.2 i z + w.val.2 i z =
        higgsFactor • ⁅H.a i z, u i z + t i z⁆
      rw [pu i z, pt i z, lie_add, smul_add]
  smul_mem' := by
    intro c v hv
    obtain ⟨u, hu, bu, pu⟩ := hv
    refine ⟨c • u, (forms J (fun _ => 1)).smul_mem c hu, ?_, ?_⟩
    · intro i z hz
      exact DbarAt.scale (bu i z hz) c
    · intro i z
      change c • v.val.2 i z = higgsFactor • ⁅H.a i z, c • u i z⁆
      rw [pu i z, lie_smul, smul_comm higgsFactor c]

/-- The vertical tangent classes [(β,ψ)] at the fixed Higgs pair. -/
abbrev Tangent (H : HiggsField J) := (↥(cycles H)) ⧸ gauges H

variable [FiniteDimensional ℂ L]

/-- Coefficients of κ(ψ ⊗ Φ) in the chosen frames. -/
def coeff (H : HiggsField J) (v : cycles H) (i : ι) (z : ℂ) : ℂ :=
  killingForm ℂ L (v.val.2 i z) (H.a i z)

/-- The local expression is holomorphic even in a smooth splitting,
and on every overlap it transforms as the square of a covector. -/
theorem coeff_mem (H : HiggsField J) (v : cycles H) :
    coeff H v ∈ quadratic j := by
  refine ⟨?_, ?_, ?_⟩
  · intro i z hz
    unfold coeff
    rw [H.off i z hz, map_zero]
  · intro i z hz
    have hd := DbarAt.pair (killingForm ℂ L)
      (v.property.2.2 i z hz) (H.hol i z hz)
    rw [killing_smul, killing_bracket, mul_zero] at hd
    exact hd.hol
  · intro i k x hi hk
    have hp : v.val.2 i (j.e i x) =
        j.jac i k x • J.g i k x (v.val.2 k (j.e k x)) :=
      v.property.2.1.2.2 i k x hi hk
    unfold coeff
    rw [hp, H.glue i k x hi hk]
    simpa only [lie_zero, add_zero] using
      frameChange (J.g i k x) (J.bracket i k x hi hk) (j.jac i k x)
        (v.val.2 k (j.e k x)) (H.a k (j.e k x)) (0 : L)

/-- Complex linearity on representatives follows from bilinearity. -/
def onCycles (H : HiggsField J) : (cycles H) →ₗ[ℂ] (quadratic j) where
  toFun v := ⟨coeff H v, coeff_mem H v⟩
  map_add' := by
    intro v w
    apply Subtype.ext
    funext i z
    change killingForm ℂ L (v.val.2 i z + w.val.2 i z) (H.a i z) =
      killingForm ℂ L (v.val.2 i z) (H.a i z) +
      killingForm ℂ L (w.val.2 i z) (H.a i z)
    rw [map_add, LinearMap.add_apply]
  map_smul' := by
    intro c v
    apply Subtype.ext
    funext i z
    exact killing_smul c (v.val.2 i z) (H.a i z)

/-- The descent step of Lemma 6.24. There is a unique complex-linear
map on vertical tangent classes to holomorphic quadratic differentials
whose value on every representative is κ(ψ ⊗ Φ). In particular the
formula is independent of the representative and smooth trivialization. -/
theorem descent (H : HiggsField J) :
    ∃! Q : Tangent H →ₗ[ℂ] (quadratic j),
      ∀ (v : cycles H) (i : ι) (z : ℂ),
        (Q ((gauges H).mkQ v)).val i z =
          killingForm ℂ L (v.val.2 i z) (H.a i z) := by
  have hker : gauges H ≤ LinearMap.ker (onCycles H) := by
    intro v hv
    obtain ⟨u, _, _, hu⟩ := hv
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    funext i z
    change killingForm ℂ L (v.val.2 i z) (H.a i z) = 0
    rw [hu i z, killing_smul, killing_bracket, mul_zero]
  let Q := (gauges H).liftQ (onCycles H) hker
  refine ⟨Q, ?_, ?_⟩
  · intro v i z
    rfl
  · intro F hF
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := (gauges H).mkQ_surjective x
    apply Subtype.ext
    funext i z
    exact hF v i z

end NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

end
