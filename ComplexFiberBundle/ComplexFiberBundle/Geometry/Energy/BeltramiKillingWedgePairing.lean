import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff BigOperators

namespace NzLean.VariationNonabelianHodgeStructure.BeltramiKillingWedgePairing

/- Joint moduli spaces of stable Higgs bundles, Lemma 6.24, line 2749
   (CTW25, Proposition 7.4). This is the intermediate pairing identity.
   Take X to be (Σ,j), L to be the Lie algebra of G, and E to be ad P_J
   for the fixed stable Higgs bundle over j. The calculation holds for
   every such holomorphic Lie algebra bundle independently of Φ and
   stability. It uses the smooth representative μ of [μ].
   LieModule.traceForm ℂ V V is the Killing form of V, obtained from
   its adjoint representation. -/

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

abbrev Tx (x : X) := TangentSpace 𝓘(ℂ, ℂ) x

/-- The first real coordinate vector of an inverse holomorphic chart.
Multiplication by I gives its second oriented coordinate vector. -/
def realAxis (i : X) (z : ℂ) : Tx ((chartAt ℂ i).symm z) :=
  mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ((chartAt ℂ i).symm : ℂ → X) z (1 : ℂ)

def chartPart (i : X) (U : Set X) : Set ℂ :=
  (chartAt ℂ i).target ∩ (chartAt ℂ i).symm ⁻¹' U

/-- An antilinear tangent endomorphism with smooth local coefficient m,
representing m dż ⊗ ∂_z. -/
structure Beltrami (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] where
  val : ∀ x : X, Tx x →ₛₗ[starRingEnd ℂ] Tx x
  smooth : ∀ i : X, ∃ m : ℂ → ℂ, ContDiffOn ℝ ∞ m (chartAt ℂ i).target ∧
    ∀ z ∈ (chartAt ℂ i).target,
      val ((chartAt ℂ i).symm z) (realAxis i z) = m z • realAxis i z

/-- Local Lie algebra frames of the adjoint bundle. Transition maps are
holomorphic in every scalar component. Frames are only used on their
patches, so their values outside those patches can be chosen arbitrarily. -/
structure AdjointAtlas (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    (L : Type*) [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]
    (E : X → Type*) [∀ x, LieRing (E x)] [∀ x, LieAlgebra ℂ (E x)] where
  patch : X → Set X
  open_patch : ∀ i, IsOpen (patch i)
  mem_patch : ∀ i, i ∈ patch i
  patch_subset : ∀ i, patch i ⊆ (chartAt ℂ i).source
  frame : X → (x : X) → E x ≃ₗ⁅ℂ⁆ L
  holomorphic : ∀ (i j : X) (a : L) (ℓ : L →ₗ[ℂ] ℂ),
    DifferentiableOn ℂ
      (fun z : ℂ =>
        let x := (chartAt ℂ i).symm z
        ℓ (frame i x ((frame j x).symm a)))
      (chartPart i (patch i ∩ patch j))

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]
  {E : X → Type*} [∀ x, LieRing (E x)] [∀ x, LieAlgebra ℂ (E x)]

def frameFunctional (B : AdjointAtlas X L E) (i : X) (ℓ : L →ₗ[ℂ] ℂ) (x : X) :
    E x →ₗ[ℂ] ℂ :=
  ℓ.comp ((B.frame i x : E x ≃ₗ[ℂ] L).toLinearMap)

/-- Smoothness of the coefficient in each local frame, tested against
linear functionals on the finite-dimensional model Lie algebra. -/
def SmoothCoefficient (B : AdjointAtlas X L E) (a : (x : X) → Tx x → E x) : Prop :=
  ∀ (i : X) (ℓ : L →ₗ[ℂ] ℂ), ContDiffOn ℝ ∞
    (fun z : ℂ => frameFunctional B i ℓ ((chartAt ℂ i).symm z)
      (a ((chartAt ℂ i).symm z) (realAxis i z))) (chartPart i (B.patch i))

structure Form10 (B : AdjointAtlas X L E) where
  val : ∀ x : X, Tx x →ₗ[ℂ] E x
  smooth : SmoothCoefficient B (fun x v => val x v)

structure Form01 (B : AdjointAtlas X L E) where
  val : ∀ x : X, Tx x →ₛₗ[starRingEnd ℂ] E x
  smooth : SmoothCoefficient B (fun x v => val x v)

variable {B : AdjointAtlas X L E}

/-- The normalized Beltrami contraction. Its local coefficient is
(2i)⁻¹ m a, which proves smoothness of the resulting form. -/
def C (μ : Beltrami X) (α : Form10 B) : Form01 B where
  val x := ((2 * Complex.I)⁻¹ • α.val x).comp (μ.val x)
  smooth := by
    intro i ℓ
    obtain ⟨m, hm, hμ⟩ := μ.smooth i
    have hc : ContDiffOn ℝ ∞ (fun _ : ℂ => (2 * Complex.I)⁻¹)
        (chartPart i (B.patch i)) := contDiffOn_const
    have hm' : ContDiffOn ℝ ∞ m (chartPart i (B.patch i)) :=
      hm.mono (fun _ hz => hz.1)
    refine (hc.mul (hm'.mul (α.smooth i ℓ))).congr ?_
    intro z hz
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, hμ z hz.1,
      map_smul, smul_eq_mul]
    exact mul_left_comm _ _ _

theorem C_apply (μ : Beltrami X) (α : Form10 B) (x : X) (v : Tx x) :
    (C μ α).val x v = (2 * Complex.I)⁻¹ • α.val x (μ.val x v) := rfl

/-- Evaluation of the Killing wedge on two real tangent vectors. -/
def killingWedge (χ : Form10 B) (η : Form01 B) (x : X) (u v : Tx x) : ℂ :=
  LieModule.traceForm ℂ (E x) (E x) (χ.val x u) (η.val x v) -
  LieModule.traceForm ℂ (E x) (E x) (χ.val x v) (η.val x u)

/-- The quadratic covariant tensor κ(χ ⊗ α). -/
def killingTensor (χ α : Form10 B) (x : X) : LinearMap.BilinForm ℂ (Tx x) :=
  (LieModule.traceForm ℂ (E x) (E x)).compl₁₂ (χ.val x) (α.val x)

theorem killingTensor_apply (χ α : Form10 B) (x : X) (u v : Tx x) :
    killingTensor χ α x u v =
      LieModule.traceForm ℂ (E x) (E x) (χ.val x u) (α.val x v) := rfl

/-- Contraction of the second tensor slot followed by alternation.
For q dz ⊗ dz and m dż ⊗ ∂_z this gives q m dz ∧ dż. -/
def tensorMu (Q : (x : X) → LinearMap.BilinForm ℂ (Tx x)) (μ : Beltrami X)
    (x : X) (u v : Tx x) : ℂ :=
  Q x u (μ.val x v) - Q x v (μ.val x u)

/-- Compactness supplies finitely many integration charts. -/
def chartCover (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] [CompactSpace X] :
    Finset X :=
  Classical.choose (isCompact_univ.elim_finite_subcover
    (fun i : X => (chartAt ℂ i).source)
    (fun i => (chartAt ℂ i).open_source)
    (by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x, mem_chart_source ℂ x⟩))

/-- Reciprocal overlap multiplicity, so each point is counted once. -/
def chartWeight (s : Finset X) (x : X) : ℂ := by
  classical
  exact ((s.filter (fun i => x ∈ (chartAt ℂ i).source)).card : ℂ)⁻¹

def planeRegion (i : X) : Set (ℝ × ℝ) :=
  {p | (⟨p.1, p.2⟩ : ℂ) ∈ (chartAt ℂ i).target}

def localDensity (s : Finset X) (W : (x : X) → Tx x → Tx x → ℂ)
    (i : X) (p : ℝ × ℝ) : ℂ :=
  let z : ℂ := ⟨p.1, p.2⟩
  let x := (chartAt ℂ i).symm z
  let u := realAxis i z
  W x u (Complex.I • u) * chartWeight s x

/-- Oriented integration by pullback to a finite holomorphic atlas and
Lebesgue integration in the two real coordinates. In particular dz ∧ dż
is evaluated on the ordered coordinate vectors with coefficient -2i. -/
def surfaceIntegral [CompactSpace X] (W : (x : X) → Tx x → Tx x → ℂ) : ℂ :=
  ∑ i ∈ chartCover X, ∫ p in planeRegion i,
    localDensity (chartCover X) W i p ∂(volume.prod volume)

private theorem surfaceIntegral_mul [CompactSpace X] (r : ℂ)
    (W : (x : X) → Tx x → Tx x → ℂ) :
    surfaceIntegral (X := X) (fun x u v => r * W x u v) = r * surfaceIntegral W := by
  unfold surfaceIntegral
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← MeasureTheory.integral_const_mul]
  simp only [localDensity, mul_assoc]

/-- The integrated Killing wedge pairing of the question. -/
def P [CompactSpace X] (χ : Form10 B) (η : Form01 B) : ℂ :=
  surfaceIntegral (killingWedge χ η)

/-- On a complex line a linear one-form is determined by its coefficient
at 1. Symmetry of the Killing form follows from cyclicity of the adjoint trace. -/
private theorem lineSymmetry {V : Type*} [LieRing V] [LieAlgebra ℂ V]
    (a c : ℂ →ₗ[ℂ] V) (s t : ℂ) :
    LieModule.traceForm ℂ V V (a s) (c t) =
      LieModule.traceForm ℂ V V (c s) (a t) := by
  have atOne (f : ℂ →ₗ[ℂ] V) (z : ℂ) : f z = z • f 1 := by
    simpa only [smul_eq_mul, mul_one] using f.map_smul z (1 : ℂ)
  have hs : LieModule.traceForm ℂ V V (a 1) (c 1) =
      LieModule.traceForm ℂ V V (c 1) (a 1) :=
    LieModule.traceForm_comm ℂ V V (a 1) (c 1)
  rw [atOne a s, atOne c t, atOne c s, atOne a t]
  simp only [map_smul, LinearMap.smul_apply, hs]

theorem killingTensor_symm (α χ : Form10 B) :
    killingTensor α χ = killingTensor χ α := by
  funext x
  apply LinearMap.ext₂
  intro u v
  exact lineSymmetry (V := E x) (α.val x) (χ.val x) u v

/-- The pointwise calculation giving (2i)⁻¹ κ(c,a) m dz ∧ dż. -/
theorem wedge_contraction (μ : Beltrami X) (α χ : Form10 B) :
    killingWedge χ (C μ α) =
      fun x u v => (2 * Complex.I)⁻¹ * tensorMu (killingTensor χ α) μ x u v := by
  funext x u v
  simp only [killingWedge, C_apply, map_smul, smul_eq_mul, tensorMu,
    killingTensor_apply, mul_sub]

/-- Compatibility of Beltrami contraction with the Killing wedge pairing,
the representative-level identity used in Lemma 6.24. -/
theorem compatibility [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ, ℂ) ∞ X]
    (μ : Beltrami X) (α χ : Form10 B) :
    P χ (C μ α) = P α (C μ χ) ∧
    P α (C μ χ) =
      (2 * Complex.I)⁻¹ * surfaceIntegral (tensorMu (killingTensor χ α) μ) := by
  have pair (a c : Form10 B) :
      P c (C μ a) =
        (2 * Complex.I)⁻¹ * surfaceIntegral (tensorMu (killingTensor c a) μ) := by
    unfold P
    rw [wedge_contraction μ a c]
    exact surfaceIntegral_mul (2 * Complex.I)⁻¹ (tensorMu (killingTensor c a) μ)
  have hχ := pair α χ
  have hα := pair χ α
  rw [killingTensor_symm α χ] at hα
  exact ⟨hχ.trans hα.symm, hα⟩

end NzLean.VariationNonabelianHodgeStructure.BeltramiKillingWedgePairing

end
