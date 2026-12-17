import ComplexFiberBundle.Geometry.Energy.HiggsTangentQuadraticDifferential
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

noncomputable section

open Complex LieAlgebra
open scoped ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap

/- Li–Sheng, arXiv:2602.13838v3, Joint moduli spaces of stable Higgs
bundles, proof of Proposition 6.25, line 2761.

At the fixed stable representative take the compact reduction solving
Hitchin's equations. Its conjugation σ on ad P gives the adjoint v* = -σ(v).
The calculation works for every smooth real form, since stability and
the curvature equation play no further role in the interchange.

We use the project's CurveAtlas, AdjointFrames and HiggsField. The lemma
principalFrames_iff below checks the complete construction of the imported
AdjointFrames from a principal transition cocycle acting through Ad.
The remaining geometric data are the smooth conjugation matrices in these
holomorphic frames. All covariant derivatives are computed from the matrices.
-/

abbrev Column (n : ℕ) := Fin n → ℂ

private lemma conjugateHalf :
    starRingEnd ℂ ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  simp only [map_inv₀, map_ofNat]

section Coordinates

variable {n : ℕ}

/-- The antiholomorphic Wirtinger derivative in z = x + iy. -/
def barCoord (u : ℂ → Column n) (z : ℂ) : Column n :=
  (2 : ℂ)⁻¹ • (fderiv ℝ u z 1 + I • fderiv ℝ u z I)

/-- The holomorphic Wirtinger derivative. -/
def holCoord (u : ℂ → Column n) (z : ℂ) : Column n :=
  (2 : ℂ)⁻¹ • (fderiv ℝ u z 1 - I • fderiv ℝ u z I)

/-- In a holomorphic frame the Chern connection matrix of the reduction
is σ(∂̄σ). The derivative of the matrix holds the fiber vector fixed. -/
def chernCoord (s : ℂ → (Column n →L[ℝ] Column n))
    (u : ℂ → Column n) (z : ℂ) : Column n :=
  holCoord u z + s z ((2 : ℂ)⁻¹ •
    (fderiv ℝ s z 1 (u z) + I • fderiv ℝ s z I (u z)))

private lemma derivativeApply
    {s : ℂ → (Column n →L[ℝ] Column n)} {u : ℂ → Column n} {z : ℂ}
    (hs : DifferentiableAt ℝ s z) (hu : DifferentiableAt ℝ u z) (v : ℂ) :
    fderiv ℝ (fun w => s w (u w)) z v =
      s z (fderiv ℝ u z v) + fderiv ℝ s z v (u z) := by
  rw [(hs.hasFDerivAt.clm_apply hu.hasFDerivAt).fderiv]
  simp

private lemma barCoord_smul {u : ℂ → Column n} {z : ℂ}
    (c : ℂ) (hu : DifferentiableAt ℝ u z) :
    barCoord (fun w => c • u w) z = c • barCoord u z := by
  have h : HasFDerivAt (fun w => c • u w) (c • fderiv ℝ u z) z :=
    hu.hasFDerivAt.const_smul c
  unfold barCoord
  rw [h.fderiv]
  change (2 : ℂ)⁻¹ • (c • fderiv ℝ u z 1 + I • (c • fderiv ℝ u z I)) =
    c • ((2 : ℂ)⁻¹ • (fderiv ℝ u z 1 + I • fderiv ℝ u z I))
  rw [smul_comm I c, ← smul_add, smul_comm ((2 : ℂ)⁻¹) c]

/-- The product rule for the varying real-linear matrix σ applied to a
section proves compatibility with conjugation. -/
private lemma barCoord_conjugate
    {s : ℂ → (Column n →L[ℝ] Column n)} {u : ℂ → Column n} {z : ℂ}
    (hs : DifferentiableAt ℝ s z) (hu : DifferentiableAt ℝ u z)
    (ha : ∀ (c : ℂ) (v : Column n), s z (c • v) = starRingEnd ℂ c • s z v)
    (hi : ∀ v : Column n, s z (s z v) = v) :
    barCoord (fun w => s w (u w)) z = s z (chernCoord s u z) := by
  have hh : s z (holCoord u z) = (2 : ℂ)⁻¹ •
      (s z (fderiv ℝ u z 1) + I • s z (fderiv ℝ u z I)) := by
    rw [holCoord, ha, conjugateHalf, map_sub, ha, conj_I, neg_smul,
      sub_neg_eq_add]
  rw [chernCoord, map_add, hh, hi]
  simp only [barCoord, derivativeApply hs hu, smul_add]
  abel

end Coordinates

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- A conjugate-linear involution whose real fixed space is a Lie
subalgebra preserves brackets. Decompose each vector into its two real
parts to derive the identity. -/
private lemma realFormLie (t : L → L)
    (ha : ∀ u v, t (u + v) = t u + t v)
    (hs : ∀ (c : ℂ) (u : L), t (c • u) = starRingEnd ℂ c • t u)
    (hi : ∀ u, t (t u) = u)
    (hc : ∀ u v, t u = u → t v = v → t ⁅u,v⁆ = ⁅u,v⁆)
    (x y : L) : t ⁅x,y⁆ = ⁅t x,t y⁆ := by
  let realPart (v : L) := (2 : ℂ)⁻¹ • (v + t v)
  have fixed (v : L) : t (realPart v) = realPart v := by
    unfold realPart
    rw [hs, conjugateHalf, ha, hi, add_comm (t v) v]
  have parts (v : L) : ∃ a b : L, t a = a ∧ t b = b ∧ v = a + I • b := by
    refine ⟨realPart v, realPart ((-I) • v), fixed v, fixed _, ?_⟩
    unfold realPart
    rw [hs, map_neg, conj_I, neg_neg, smul_comm I ((2 : ℂ)⁻¹),
      smul_add I, smul_smul I (-I), mul_neg, I_mul_I, neg_neg, one_smul,
      smul_smul I I, I_mul_I, neg_one_smul, ← smul_add]
    rw [show (v + t v) + (v + -t v) = v + v by abel,
      ← two_smul ℂ v, smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have onLeft (a : L) (hfa : t a = a) (v : L) :
      t ⁅a,v⁆ = ⁅a,t v⁆ := by
    obtain ⟨b,c,hb,hd,rfl⟩ := parts v
    simp only [lie_add, lie_smul, ha, hs, hc a b hfa hb, hc a c hfa hd, hb, hd]
  obtain ⟨a,b,hfa,hfb,rfl⟩ := parts x
  simp only [add_lie, smul_lie, ha, hs, onLeft a hfa, onLeft b hfb, hfa, hfb]

/-- Read a real-linear matrix in a complex basis of the fiber. -/
def inFiber {n : ℕ} (e : L ≃ₗ[ℂ] Column n)
    (s : Column n →L[ℝ] Column n) (v : L) : L :=
  e.symm (s (e v))

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

section ChartChange

open Filter
open scoped Topology

/-- The imported Jacobian is dz_k/dz_i. The reverse coordinate change
is a local inverse, so the complex chain rule precludes a zero Jacobian. -/
lemma chartJacobian (j : CurveAtlas X ι) (i k : ι) (x : X)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    HasDerivAt (fun z => j.e k ((j.e i).symm z))
      (j.jac i k x) (j.e i x) ∧ j.jac i k x ≠ 0 := by
  let f : ℂ → ℂ := fun z => j.e k ((j.e i).symm z)
  let g : ℂ → ℂ := fun z => j.e i ((j.e k).symm z)
  have hf : HasDerivAt f (j.jac i k x) (j.e i x) := by
    unfold CurveAtlas.jac
    exact (j.compatible i k x hi hk).hasDerivAt
  refine ⟨hf, ?_⟩
  have hg : HasDerivAt g (j.jac k i x) (f (j.e i x)) := by
    have hx : f (j.e i x) = j.e k x := by
      change j.e k ((j.e i).symm (j.e i x)) = j.e k x
      rw [(j.e i).left_inv hi]
    rw [hx]
    unfold CurveAtlas.jac
    exact (j.compatible k i x hk hi).hasDerivAt
  have ht : j.e i x ∈ (j.e i).target := (j.e i).map_source hi
  have hc : Tendsto (j.e i).symm (𝓝 (j.e i x))
      (𝓝 ((j.e i).symm (j.e i x))) :=
    (j.e i).symm.continuousAt ht
  rw [(j.e i).left_inv hi] at hc
  have nearI : ∀ᶠ z in 𝓝 (j.e i x), z ∈ (j.e i).target :=
    (j.e i).open_target.mem_nhds ht
  have nearX : ∀ᶠ y in 𝓝 x, y ∈ (j.e k).source :=
    (j.e k).open_source.mem_nhds hk
  have nearK : ∀ᶠ z in 𝓝 (j.e i x), (j.e i).symm z ∈ (j.e k).source :=
    hc.eventually nearX
  have heq : (g ∘ f) =ᶠ[𝓝 (j.e i x)] id := by
    change ∀ᶠ z in 𝓝 (j.e i x), g (f z) = z
    refine (nearI.and nearK).mono ?_
    intro z hz
    change j.e i ((j.e k).symm (j.e k ((j.e i).symm z))) = z
    rw [(j.e k).left_inv hz.2, (j.e i).right_inv hz.1]
  have hid : HasDerivAt (g ∘ f) 1 (j.e i x) :=
    (hasDerivAt_id (j.e i x)).congr_of_eventuallyEq heq
  have hprod := (hg.comp (j.e i x) hf).deriv.symm.trans hid.deriv
  intro hzero
  simp [hzero] at hprod

end ChartChange

/-- Exact construction criterion for the imported AdjointFrames on a
principal cocycle γ with its adjoint action Ad. In holomorphic principal
frames, the right side expresses holomorphicity of Ad ∘ γ in every
linear coordinate. The cocycle gives the unit law by injectivity.
The construction supplies every field of AdjointFrames explicitly. -/
lemma principalFrames_iff {G : Type*} [Group G] (j : CurveAtlas X ι)
    (Ad : G → (L ≃ₗ[ℂ] L))
    (hmul : ∀ (a b : G) (v : L), Ad (a * b) v = Ad a (Ad b v))
    (hbr : ∀ (a : G) (v w : L), Ad a ⁅v,w⁆ = ⁅Ad a v,Ad a w⁆)
    (γ : ι → ι → X → G)
    (hc : ∀ i k m x, x ∈ (j.e i).source → x ∈ (j.e k).source →
      x ∈ (j.e m).source → γ i k x * γ k m x = γ i m x) :
    (∃ J : AdjointFrames j L, J.g = (fun i k x => Ad (γ i k x))) ↔
      ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
        ∀ (v : L) (l : L →ₗ[ℂ] ℂ), DifferentiableAt ℂ
          (fun z => l (Ad (γ i k ((j.e i).symm z)) v)) (j.e i x) := by
  constructor
  · rintro ⟨J,hg⟩ i k x hi hk v l
    have htest := J.hol i k x hi hk v l
    rw [hg] at htest
    exact htest
  · intro hhol
    have hcomp (i k m : ι) (x : X)
        (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source)
        (ht : x ∈ (j.e m).source) (v : L) :
        Ad (γ i k x) (Ad (γ k m x) v) = Ad (γ i m x) v :=
      (hmul (γ i k x) (γ k m x) v).symm.trans
        (congrArg (fun a : G => Ad a v) (hc i k m x hi hk ht))
    have hunit (i : ι) (x : X) (hi : x ∈ (j.e i).source) (v : L) :
        Ad (γ i i x) v = v := by
      apply (Ad (γ i i x)).injective
      exact hcomp i i i x hi hi hi v
    let J : AdjointFrames j L :=
      { g := fun i k x => Ad (γ i k x)
        unitLaw := hunit
        cocycle := hcomp
        bracket := fun i k x _ _ => hbr (γ i k x)
        hol := hhol }
    exact ⟨J,rfl⟩

/-- The imported adjoint transition maps are holomorphic in every linear
coordinate. The cocycle and unit laws identify the inverse on overlaps. -/
lemma transitionOnOverlap (J : AdjointFrames j L) (i k : ι) (x : X)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) (v : L) :
    (∀ l : L →ₗ[ℂ] ℂ, DifferentiableAt ℂ
      (fun z => l (J.g i k ((j.e i).symm z) v)) (j.e i x)) ∧
    J.g k i x (J.g i k x v) = v := by
  exact ⟨J.hol i k x hi hk v,
    (J.cocycle k i k x hk hi hk v).trans (J.unitLaw k x hk v)⟩

/-- Local matrices of a smooth real form of the holomorphic adjoint
bundle. Its fixed fibers are real Lie subalgebras, as for the compact
reduction. The overlap law is the change of frame of an endomorphism.
All differential expressions below are constructed from rho and J. -/
structure RealFormAtlas (J : AdjointFrames j L) where
  rank : ℕ
  frame : L ≃ₗ[ℂ] Column rank
  rho : ι → ℂ → (Column rank →L[ℝ] Column rank)
  smooth : ∀ i z, z ∈ (j.e i).target → ContDiffAt ℝ ∞ (rho i) z
  anti : ∀ i z, z ∈ (j.e i).target → ∀ (c : ℂ) (v : Column rank),
    rho i z (c • v) = starRingEnd ℂ c • rho i z v
  square : ∀ i z, z ∈ (j.e i).target → ∀ v : Column rank,
    rho i z (rho i z v) = v
  fixedLie : ∀ i z, z ∈ (j.e i).target → ∀ u v : L,
    inFiber frame (rho i z) u = u → inFiber frame (rho i z) v = v →
    inFiber frame (rho i z) ⁅u,v⁆ = ⁅u,v⁆
  overlap : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source → ∀ v : L,
    inFiber frame (rho i (j.e i x)) v =
      J.g i k x (inFiber frame (rho k (j.e k x)) (J.g k i x v))

variable {J : AdjointFrames j L}

/-- Evaluation of the imported Higgs field on a tangent vector v in
chart i agrees with evaluation on (dz_k/dz_i)v in chart k. -/
lemma higgsPullback (Φ : HiggsField J) (i k : ι) (x : X)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) (v : ℂ) :
    v • Φ.a i (j.e i x) =
      J.g i k x ((deriv (fun z => j.e k ((j.e i).symm z)) (j.e i x) * v) •
        Φ.a k (j.e k x)) := by
  change v • Φ.a i (j.e i x) =
    J.g i k x ((j.jac i k x * v) • Φ.a k (j.e k x))
  rw [Φ.glue i k x hi hk, map_smul, smul_smul, mul_comm v (j.jac i k x)]

namespace RealFormAtlas

variable (R : RealFormAtlas J)

def sigma (i : ι) (z : ℂ) (v : L) : L :=
  inFiber R.frame (R.rho i z) v

/-- The Hermitian adjoint is the negative compact conjugate. -/
def adj (i : ι) (z : ℂ) (v : L) : L := -R.sigma i z v

lemma sigma_add (i : ι) (z : ℂ) (u v : L) :
    R.sigma i z (u + v) = R.sigma i z u + R.sigma i z v := by
  simp only [sigma, inFiber, map_add]

lemma sigma_smul (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (c : ℂ) (v : L) :
    R.sigma i z (c • v) = starRingEnd ℂ c • R.sigma i z v := by
  simp only [sigma, inFiber, map_smul, R.anti i z hz]

lemma sigma_square (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (v : L) :
    R.sigma i z (R.sigma i z v) = v := by
  simp only [sigma, inFiber, LinearEquiv.apply_symm_apply, R.square i z hz,
    LinearEquiv.symm_apply_apply]

lemma adj_zero (i : ι) (z : ℂ) : R.adj i z 0 = 0 := by
  simp only [adj, sigma, inFiber, map_zero, neg_zero]

lemma adj_sub (i : ι) (z : ℂ) (u v : L) :
    R.adj i z (u - v) = R.adj i z u - R.adj i z v := by
  simp only [adj, sigma, inFiber, map_sub]
  abel

lemma adj_smul (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (c : ℂ) (v : L) :
    R.adj i z (c • v) = starRingEnd ℂ c • R.adj i z v := by
  simp only [adj, R.sigma_smul i z hz, smul_neg]

lemma adj_adj (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (v : L) :
    R.adj i z (R.adj i z v) = v := by
  have hn (u : L) : R.sigma i z (-u) = -R.sigma i z u := by
    simp only [sigma, inFiber, map_neg]
  simp only [adj, hn, R.sigma_square i z hz, neg_neg]

/-- Reversal of the commutator under the Hermitian adjoint. -/
lemma adj_bracket (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (u v : L) :
    R.adj i z ⁅u,v⁆ = -⁅R.adj i z u,R.adj i z v⁆ := by
  have h := realFormLie (R.sigma i z) (R.sigma_add i z)
    (R.sigma_smul i z hz) (R.sigma_square i z hz) (R.fixedLie i z hz) u v
  simp only [adj, h, neg_lie, lie_neg, neg_neg]

lemma adj_glue (i k : ι) (x : X) (hi : x ∈ (j.e i).source)
    (hk : x ∈ (j.e k).source) (v : L) :
    R.adj i (j.e i x) (J.g i k x v) = J.g i k x (R.adj k (j.e k x) v) := by
  have hback := (transitionOnOverlap J i k x hi hk v).2
  simp only [adj, sigma, R.overlap i k x hi hk, hback, map_neg]

lemma iAdjSquare (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (v : L) :
    I • R.adj i z (I • R.adj i z v) = v := by
  rw [R.adj_smul i z hz, conj_I, R.adj_adj i z hz, smul_smul, mul_neg,
    I_mul_I, neg_neg, one_smul]

/-- Smooth adjoint-valued one-form coefficients. The weight is identity
for dz and conjugation for d z̄. Coefficient tables are extended by zero
outside their coordinate patches, as in the imported HiggsField. -/
def Form (t : ℂ → ℂ) (u : ι → ℂ → L) : Prop :=
  (∀ i z, z ∉ (j.e i).target → u i z = 0) ∧
  (∀ i z, z ∈ (j.e i).target →
    ContDiffAt ℝ ∞ (fun w => R.frame (u i w)) z) ∧
  ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
    u i (j.e i x) = t (j.jac i k x) • J.g i k x (u k (j.e k x))

/-- The coefficient presentation is equivalent to smooth local forms
whose evaluations agree at every surface point and on every tangent
vector. Evaluation at v = 1 recovers the coefficient. -/
lemma form_iff_evaluation (t : ℂ →+* ℂ) (u : ι → ℂ → L) :
    R.Form t u ↔
      (∀ i z, z ∉ (j.e i).target → u i z = 0) ∧
      ∀ x : X, (∃ i, x ∈ (j.e i).source) ∧
        ∀ i, x ∈ (j.e i).source →
          ContDiffAt ℝ ∞ (fun w => R.frame (u i w)) (j.e i x) ∧
          ∀ k, x ∈ (j.e k).source → ∃ d : ℂ,
            HasDerivAt (fun z => j.e k ((j.e i).symm z)) d (j.e i x) ∧
            d ≠ 0 ∧ ∀ v : ℂ,
              t v • u i (j.e i x) =
                J.g i k x (t (d * v) • u k (j.e k x)) := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro x
    refine ⟨j.cover x, ?_⟩
    intro i hi
    refine ⟨h.2.1 i (j.e i x) ((j.e i).map_source hi), ?_⟩
    intro k hk
    obtain ⟨hd,hn⟩ := chartJacobian j i k x hi hk
    refine ⟨j.jac i k x, hd, hn, ?_⟩
    intro v
    rw [h.2.2 i k x hi hk, map_mul, map_smul, smul_smul,
      mul_comm (t v) (t (j.jac i k x))]
  · rintro ⟨ho,h⟩
    refine ⟨ho, ?_, ?_⟩
    · intro i z hz
      have hs := ((h ((j.e i).symm z)).2 i ((j.e i).map_target hz)).1
      rw [(j.e i).right_inv hz] at hs
      exact hs
    · intro i k x hi hk
      obtain ⟨d,hd,_,hv⟩ := ((h x).2 i hi).2 k hk
      have he : j.jac i k x = d := by
        unfold CurveAtlas.jac
        exact hd.deriv
      rw [he]
      simpa only [map_one, one_smul, mul_one, map_smul] using hv 1

def twist (c : ℂ) (u : ι → ℂ → L) (i : ι) (z : ℂ) : L :=
  c • R.adj i z (u i z)

/-- Taking adjoints conjugates the coordinate weight. Applying the
adjoint to the tangent-vector evaluation law proves descent of the
transformed form. Smoothness follows from smoothness of the reduction. -/
lemma form_twist {t t' : ℂ →+* ℂ} {u : ι → ℂ → L} (c : ℂ)
    (h : R.Form t u) (ht : ∀ a, starRingEnd ℂ (t a) = t' a) :
    R.Form t' (R.twist c u) := by
  obtain ⟨hoff,hat⟩ := (R.form_iff_evaluation t u).mp h
  apply (R.form_iff_evaluation t' (R.twist c u)).mpr
  refine ⟨?_, ?_⟩
  · intro i z hz
    rw [twist, hoff i z hz, R.adj_zero, smul_zero]
  · intro x
    refine ⟨(hat x).1, ?_⟩
    intro i hi
    obtain ⟨hu,htrans⟩ := (hat x).2 i hi
    have hz : j.e i x ∈ (j.e i).target := (j.e i).map_source hi
    refine ⟨?_, ?_⟩
    · have hc : ContDiffAt ℝ ∞ (fun _ : ℂ => c) (j.e i x) := by
        apply contDiffAt_const
      have hv : ContDiffAt ℝ ∞
          (fun w => R.rho i w (R.frame (u i w))) (j.e i x) :=
        (R.smooth i (j.e i x) hz).clm_apply hu
      simp only [twist, adj, sigma, inFiber, map_smul, map_neg,
        LinearEquiv.apply_symm_apply]
      exact hc.smul hv.neg
    · intro k hk
      obtain ⟨d,hd,hn,he⟩ := htrans k hk
      refine ⟨d, hd, hn, ?_⟩
      intro v
      have ha := congrArg (R.adj i (j.e i x)) (he v)
      rw [R.adj_smul i (j.e i x) hz, ht, R.adj_glue i k x hi hk,
        R.adj_smul k (j.e k x) ((j.e k).map_source hk), ht] at ha
      unfold twist
      rw [smul_comm (t' v) c, ha, smul_comm (t' (d * v)) c]
      simp only [map_smul]

lemma twist_twice {t : ℂ → ℂ} {u : ι → ℂ → L} (h : R.Form t u) :
    R.twist I (R.twist I u) = u := by
  classical
  funext i z
  by_cases hz : z ∈ (j.e i).target
  · exact R.iAdjSquare i z hz (u i z)
  · simp only [twist, h.1 i z hz, R.adj_zero, smul_zero]

/-- In holomorphic frames the (0,1) connection coefficient vanishes. -/
def covBar (u : ℂ → L) (z : ℂ) : L :=
  R.frame.symm (barCoord (fun w => R.frame (u w)) z)

/-- The (1,0) covariant derivative of the Chern connection. -/
def covZ (i : ι) (u : ℂ → L) (z : ℂ) : L :=
  R.frame.symm (chernCoord (R.rho i) (fun w => R.frame (u w)) z)

/-- The metric connection commutes with taking adjoints, with the
Wirtinger direction conjugated. -/
lemma covBar_twist {t : ℂ → ℂ} {u : ι → ℂ → L} (c : ℂ)
    (h : R.Form t u) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    R.covBar (R.twist c u i) z = c • R.adj i z (R.covZ i (u i) z) := by
  have hs : DifferentiableAt ℝ (R.rho i) z :=
    (R.smooth i z hz).differentiableAt (by simp)
  have hu : DifferentiableAt ℝ (fun w => R.frame (u i w)) z :=
    (h.2.1 i z hz).differentiableAt (by simp)
  have hv : DifferentiableAt ℝ (fun w => R.rho i w (R.frame (u i w))) z :=
    (hs.hasFDerivAt.clm_apply hu.hasFDerivAt).differentiableAt
  have hw : (fun w => R.frame (R.twist c u i w)) =
      (fun w => (-c) • R.rho i w (R.frame (u i w))) := by
    funext w
    simp only [twist, adj, sigma, inFiber, map_smul, map_neg,
      LinearEquiv.apply_symm_apply, neg_smul, smul_neg]
  unfold covBar
  rw [hw, barCoord_smul (-c) hv,
    barCoord_conjugate hs hu (R.anti i z hz) (R.square i z hz)]
  simp only [adj, sigma, inFiber, covZ, LinearEquiv.apply_symm_apply,
    map_smul, map_neg, neg_smul, smul_neg]

end RealFormAtlas

/-- The normalization a = Φ/(2i) used in the paper, constructed in the
imported type of holomorphic adjoint-valued canonical forms. -/
def scaledHiggs (Φ : HiggsField J) : HiggsField J where
  a := fun i z => ((2 : ℂ) * I)⁻¹ • Φ.a i z
  off := by
    intro i z hz
    simp only [Φ.off i z hz, smul_zero]
  hol := by
    intro i z hz l
    have hc : DifferentiableAt ℂ (fun _ : ℂ => ((2 : ℂ) * I)⁻¹) z := by
      apply differentiableAt_const
    simp only [map_smul, smul_eq_mul]
    exact hc.mul (Φ.hol i z hz l)
  glue := by
    intro i k x hi hk
    simp only [Φ.glue i k x hi hk, map_smul]
    exact smul_comm _ _ _

/-- The bracket with the normalized Higgs field has the mixed weight
of dz ∧ d z̄. This uses the bracket-preserving transition maps of the
adjoint bundle and the canonical form descent law of Φ. -/
lemma higgsTermOnOverlap (R : RealFormAtlas J) (Φ : HiggsField J)
    {b : ι → ℂ → L} (hb : R.Form (starRingEnd ℂ) b)
    (i k : ι) (x : X) (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    ⁅(scaledHiggs Φ).a i (j.e i x),b i (j.e i x)⁆ =
      (j.jac i k x * starRingEnd ℂ (j.jac i k x)) •
        J.g i k x ⁅(scaledHiggs Φ).a k (j.e k x),b k (j.e k x)⁆ := by
  rw [(scaledHiggs Φ).glue i k x hi hk, hb.2.2 i k x hi hk,
    smul_lie, lie_smul, smul_smul, J.bracket i k x hi hk]

/-- Coefficient of D''(b,p) in dz ∧ d z̄ for b d z̄ + p dz. -/
def doubleOne (R : RealFormAtlas J) (Φ : HiggsField J)
    (b p : ι → ℂ → L) (i : ι) (z : ℂ) : L :=
  ⁅(scaledHiggs Φ).a i z,b i z⁆ - R.covBar (p i) z

/-- Coefficient of D'(b,p) in the same orientation. Its vanishing
is the adjoint gauge equation ∇_z b = [a*,p]. -/
def primeOne (R : RealFormAtlas J) (Φ : HiggsField J)
    (b p : ι → ℂ → L) (i : ι) (z : ℂ) : L :=
  R.covZ i (b i) z - ⁅R.adj i z ((scaledHiggs Φ).a i z),p i z⁆

/-- For zero Beltrami component, harmonicity consists of the fixed-fiber
linearized Higgs equation and the infinitesimal gauge adjoint equation.
The two coefficient tables represent global smooth forms of types
(0,1) and (1,0), respectively, by form_iff_evaluation. -/
def VerticalHarmonic (R : RealFormAtlas J) (Φ : HiggsField J)
    (b p : ι → ℂ → L) : Prop :=
  R.Form (starRingEnd ℂ) b ∧ R.Form id p ∧
  ∀ i z, z ∈ (j.e i).target →
    doubleOne R Φ b p i z = 0 ∧ primeOne R Φ b p i z = 0

/-- The two residuals interchange under the signed adjoint operation.
These identities hold before either equation is set to zero. -/
lemma interchangeEquations (R : RealFormAtlas J) (Φ : HiggsField J)
    (b p : ι → ℂ → L) (hb : R.Form (starRingEnd ℂ) b) (hp : R.Form id p)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    doubleOne R Φ (R.twist I p) (R.twist (-I) b) i z =
      I • R.adj i z (primeOne R Φ b p i z) ∧
    primeOne R Φ (R.twist I p) (R.twist (-I) b) i z =
      (-I) • R.adj i z (doubleOne R Φ b p i z) := by
  have hIp : R.Form (starRingEnd ℂ) (R.twist I p) :=
    R.form_twist (t := RingHom.id ℂ) (t' := starRingEnd ℂ) I hp (fun _ => rfl)
  have hback := R.covBar_twist I hIp i z hz
  rw [R.twist_twice hp] at hback
  have hprime : R.covZ i (R.twist I p i) z =
      I • R.adj i z (R.covBar (p i) z) := by
    rw [hback, R.iAdjSquare i z hz]
  constructor
  · unfold doubleOne primeOne
    rw [R.covBar_twist (-I) hb i z hz, R.adj_sub i z,
      R.adj_bracket i z hz, R.adj_adj i z hz]
    simp only [RealFormAtlas.twist, lie_smul, neg_smul, smul_neg, smul_sub]
    abel
  · unfold primeOne doubleOne
    rw [hprime, R.adj_sub i z, R.adj_bracket i z hz]
    rw [RealFormAtlas.twist, lie_smul]
    simp only [neg_smul, smul_neg, smul_sub]
    abel

/-- The harmonic vertical deformation (b,p) remains harmonic after
(b,p) ↦ (i p*, -i b*), the operation on representatives used for
J_{X/S}^A in the proof of Proposition 6.25. Both equations hold at
the original Higgs bundle with the same reduction and surface atlas. -/
lemma verticalHarmonicSignedAdjoint
    (R : RealFormAtlas J) (Φ : HiggsField J) (b p : ι → ℂ → L)
    (h : VerticalHarmonic R Φ b p) :
    VerticalHarmonic R Φ (fun i z => I • R.adj i z (p i z))
      (fun i z => (-I) • R.adj i z (b i z)) := by
  change VerticalHarmonic R Φ (R.twist I p) (R.twist (-I) b)
  obtain ⟨hb,hp,he⟩ := h
  have hb' : R.Form (starRingEnd ℂ) (R.twist I p) :=
    R.form_twist (t := RingHom.id ℂ) (t' := starRingEnd ℂ) I hp (fun _ => rfl)
  have hp' : R.Form id (R.twist (-I) b) :=
    R.form_twist (t := starRingEnd ℂ) (t' := RingHom.id ℂ) (-I) hb
      (fun a => star_star a)
  refine ⟨hb', hp', ?_⟩
  intro i z hz
  obtain ⟨ed,ep⟩ := interchangeEquations R Φ b p hb hp i z hz
  obtain ⟨hd,hq⟩ := he i z hz
  constructor
  · rw [ed, hq, R.adj_zero, smul_zero]
  · rw [ep, hd, R.adj_zero, smul_zero]

end NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap

end
