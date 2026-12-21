import NonlinearBKNMorphism.Analysis.Vanishing.VectorPotential
import NonlinearBKNMorphism.Analysis.Vanishing.VectorTorsion

/-!
# Linear Bochner–Kodaira–Nakano on sections

The two energy expressions have the same curvature integral. The graded
torsion pairing contributes exactly minus n/2 times the exterior degree
of the pullback of the tautological potential form. Only the blocks from
degree zero to one and back act on a section.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector

open Filter Topology Complex ChernLu Bochner Coupling.Global MeasureTheory
open scoped Manifold ContDiff

section Operators

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] {n : ℕ}

local notation "Forms" => E → W × Columns (Fin n) W

/-- Differential from degree zero to one, in the specified complex type. -/
def typeD (A : OneForm E W) (e : Module.Basis (Fin n) ℂ E) (anti : Bool)
    (a : Forms) (x : E) : W × Columns (Fin n) W :=
  (0,WithLp.toLp 2 (fun j =>
    (if anti then bar else prime) A (fun y => (a y).1) x (e j)))

variable [FiniteDimensional ℂ W]

/-- The adjoint of torsion multiplication maps one-forms into zero-forms. -/
def adjointBlock (L : E → Fin n → ℂ) (a : Forms) (x : E) : W × Columns (Fin n) W :=
  (ContinuousLinearMap.adjoint (Torsion.multiply (L x)) (a x).2,0)

theorem graded_on_section (A : OneForm E W) (e : Module.Basis (Fin n) ℂ E)
    (anti : Bool) (L : E → Fin n → ℂ) (a : E → W) (x : E) :
    (Frame.gradedCommutator (typeD A e anti) (adjointBlock L)
      (fun y => (a y,0)) x).1 =
      ContinuousLinearMap.adjoint (Torsion.multiply (L x)) (WithLp.toLp 2
        (fun j => (if anti then bar else prime) A a x (e j))) := by
  simp [Frame.gradedCommutator,typeD,adjointBlock]

end Operators

variable {E W S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [TopologicalSpace S]
    {V : S → Type*} [∀ s, NormedAddCommGroup (V s)] [∀ s, InnerProductSpace ℂ (V s)]
    {n : ℕ} [ChartedSpace E S] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S]
    [FiniteDimensional ℂ W]
    (R : ∀ p : S, ChernFrame W V n (chartAt E p)) (u : ∀ s, V s)
    (Ω : Subfibrations.TwoForm E S) (hΩ : Subfibrations.Hermitian (baseComplex E S) Ω)
    (hR : HolomorphicFrames R) (hu : SmoothSection R u)

local instance : IsManifold 𝓘(ℝ,E) ∞ S := Graphs.realBaseSmooth E S
local instance : CompleteSpace W := FiniteDimensional.completeSpace ℂ W

local notation "ctr" => (fun p : S => chartAt E p p)
local notation "fr" => unitaryFrame Ω hΩ
local notation "dimC" => Module.finrank ℂ E

/-- The two graded commutators evaluated on a zero-form. -/
def gradedTorsion (p : S) : W :=
  let L (k : ℝ) := Frame.lambdaType Ω hΩ k ∘ (chartAt E p).symm
  let a := fun y => ((R p).unitary u y, (0 : Columns (Fin dimC) W))
  (Frame.gradedCommutator (typeD (R p).A (fr p) false) (adjointBlock (L (-1))) a (ctr p)).1 -
    (Frame.gradedCommutator (typeD (R p).A (fr p) true) (adjointBlock (L 1)) a (ctr p)).1

theorem gradedTorsion_eq (p : S) :
    gradedTorsion R u Ω hΩ p = torsion R u Ω hΩ p := by
  dsimp only [gradedTorsion]
  rw [graded_on_section,graded_on_section]
  simp only [Function.comp_apply,(chartAt E p).left_inv (mem_chart_source E p),torsion]
  rfl

/-- Pullback of i∂∂̄ of the squared norm in the centered holomorphic frame. -/
def pulledPotential : Subfibrations.TwoForm E S := fun p =>
  let g := graphChart R u p
  show Coupling.TwoForm E from
    (1/2 : ℝ) • (Subfibrations.levi (potential (R p).J) (g (ctr p))).compContinuousLinearMap
      (fderiv ℝ g (ctr p))

include hR hu in
theorem derivative_eq_pulled : derivativeOne (sectionCurrent R u) = pulledPotential R u := by
  funext p
  exact section_potential R u hR hu p

include hR hu in
theorem pulled_exact : ExactTwo (pulledPotential R u) := by
  rw [← derivative_eq_pulled R u hR hu]
  exact ⟨_,section_primitive hR hu⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [CompactSpace S] [T2Space S]

local notation "vol" => wedgeVolume Ω hΩ

include hR hu in
/-- Remark 3.4 for a smooth section over a compact Hermitian manifold,
including the empty complex frame in dimension zero. -/
theorem section_bkn :
    ((∫ p, barSq R u Ω hΩ p ∂vol : ℝ) : ℂ) =
      ((∫ p, primeSq R u Ω hΩ p ∂vol : ℝ) : ℂ) +
      (1/2 : ℂ) * ((∫ p, curvaturePair R u Ω hΩ p ∂vol : ℝ) : ℂ) +
      (∫ p, inner ℂ (gradedTorsion R u Ω hΩ p) ((R p).unitary u (ctr p)) ∂vol) ∧
    (∫ p, inner ℂ (gradedTorsion R u Ω hΩ p) ((R p).unitary u (ctr p)) ∂vol) =
      -((dimC : ℂ)/2) * (twoDegree Ω hΩ (pulledPotential R u) : ℂ) := by
  simp_rw [gradedTorsion_eq]
  by_cases hn : 0 < dimC
  · rw [← derivative_eq_pulled R u hR hu]
    exact linear_bkn_complex R u hR hu Ω hΩ hn
  have h₀ := Nat.eq_zero_of_not_pos hn
  let _ : IsEmpty (Fin dimC) := by rw [h₀]; infer_instance
  have hc : (dimC : ℂ) = 0 := by exact_mod_cast h₀
  have ht (p : S) : inner ℂ (torsion R u Ω hΩ p) ((R p).unitary u (ctr p)) = 0 := by
    apply Complex.ext
    · change torsionPair R u Ω hΩ p = 0
      simp [torsionPair_eq,leePairing]
    · change (complexTorsionPair R u Ω hΩ p).im = 0
      simp [torsionPair_im,leePairing]
  simp [ht,hc,primeSq,barSq,curvaturePair,mean]

include hR hu in
/-- The torsion pairing integrates to zero on a semi-Kähler base. -/
theorem torsion_integral_zero (hd : ClosedPowerOn Ω (dimC - 1)) :
    (∫ p, inner ℂ (gradedTorsion R u Ω hΩ p) ((R p).unitary u (ctr p)) ∂vol) = 0 := by
  rw [(section_bkn R u Ω hΩ hR hu).2]
  by_cases hn : 0 < dimC
  · rw [twoDegree_exact Ω hΩ hn hd (pulled_exact R u hR hu)]
    simp
  have hc : (dimC : ℂ) = 0 := by exact_mod_cast Nat.eq_zero_of_not_pos hn
  simp [hc]

end NonlinearBKNMorphism.Vanishing.Vector
