import NonlinearBKNMorphism.Analysis.Vanishing.VectorGauge
import NonlinearBKNMorphism.Analysis.Vanishing.HermitianPrimitive

/-!
# The energy and torsion formulas for vector-valued zero-forms

The torsion operator in degree zero is the difference of the adjoints
of multiplication by the two Lee components applied to D'u and D''u.
Its real pairing with the section is half the trace of the Lee form
wedged with the section current.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector

open Filter Topology Complex ChernLu Bochner Coupling.Global MeasureTheory
open scoped RealInnerProductSpace Manifold ContDiff

variable {E W S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [TopologicalSpace S]
    {V : S → Type*} [∀ s, NormedAddCommGroup (V s)] [∀ s, InnerProductSpace ℂ (V s)]
    {n : ℕ} [ChartedSpace E S]

local instance energyReal (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

private theorem pair_aux (a b : ℝ) (z x y : W) :
    (inner ℂ ((2 : ℝ)⁻¹ • (x - I • y)) (((((a:ℂ) + (-1:ℝ) * I * b) / 2) : ℂ) • z)).re -
      (inner ℂ ((2 : ℝ)⁻¹ • (x + I • y)) (((((a:ℂ) + (1:ℝ) * I * b) / 2) : ℂ) • z)).re =
      (1/2 : ℝ) * (a * ⟪I • z,y⟫ - b * ⟪I • z,x⟫) := by
  rw [real_inner_comm y,real_inner_comm x,real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ]
  simp only [← IsScalarTower.algebraMap_smul ℂ ((2 : ℝ)⁻¹), Complex.coe_algebraMap,
    inner_smul_right, inner_smul_left,inner_sub_left,inner_add_left,conj_ofReal,conj_I,
    RCLike.re_to_complex]
  simp [div_eq_mul_inv]
  ring

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] [FiniteDimensional ℂ W]
    (R : ∀ p : S, ChernFrame W V n (chartAt E p)) (u : ∀ s, V s)
    (Ω : Subfibrations.TwoForm E S) (hΩ : Subfibrations.Hermitian (baseComplex E S) Ω)

local instance : IsManifold 𝓘(ℝ,E) ∞ S := Graphs.realBaseSmooth E S
local instance : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E
local instance : CompleteSpace W := FiniteDimensional.completeSpace ℂ W

local notation "dimC" => Module.finrank ℂ E
local notation "fr" => unitaryFrame Ω hΩ
local notation "ctr" => (fun p : S => chartAt E p p)
local notation "f" => (fun p : S => ChernFrame.unitary (R p) u)
local notation "A" => (fun p : S => ChernFrame.A (R p))
local notation "η" => sectionCurrent R u
local notation "α" => derivativeOne (η)

def primeSq (p : S) : ℝ := ∑ j, ‖prime (A p) (f p) (ctr p) (fr p j)‖ ^ 2

def barSq (p : S) : ℝ := ∑ j, ‖bar (A p) (f p) (ctr p) (fr p j)‖ ^ 2

def curvaturePair (p : S) : ℝ :=
  ⟪mean (A p) (ctr p) (fr p) (f p (ctr p)),f p (ctr p)⟫

/-- In degree zero the right order in each graded commutator vanishes. -/
def torsion (p : S) : W :=
  ContinuousLinearMap.adjoint (Torsion.multiply (Frame.lambdaType Ω hΩ (-1) p))
    (WithLp.toLp 2 (fun j => prime (A p) (f p) (ctr p) (fr p j))) -
  ContinuousLinearMap.adjoint (Torsion.multiply (Frame.lambdaType Ω hΩ 1 p))
    (WithLp.toLp 2 (fun j => bar (A p) (f p) (ctr p) (fr p j)))

def torsionPair (p : S) : ℝ := (inner ℂ (torsion R u Ω hΩ p) (f p (ctr p))).re

theorem torsionPair_eq (p : S) :
    torsionPair R u Ω hΩ p = (1/2 : ℝ) * leePairing Ω hΩ (η) p := by
  rw [torsionPair,torsion,inner_sub_left,sub_re,Torsion.adjoint_pair,Torsion.adjoint_pair,
    ← Finset.sum_sub_distrib,leePairing,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Frame.lambdaType_eq _ _ (-1) (by norm_num),Frame.lambdaType_eq _ _ 1 (by norm_num)]
  exact pair_aux _ _ _ _ _

variable (hR : HolomorphicFrames R) (hu : SmoothSection R u)

include hR hu in
theorem trace_section (p : S) :
    barSq R u Ω hΩ p - primeSq R u Ω hΩ p - (1/2 : ℝ) * curvaturePair R u Ω hΩ p =
      -(1/2 : ℝ) * contraction (fr p) (fun v w => val (α) p ![v,w]) := by
  have h := (chartAt E p).map_source (mem_chart_source E p)
  have hf := (smooth_unitary hR hu h).of_le (m := 2) (by simp)
  have he := linear_energy (R p).metric (chartAt E p).open_target h hf (fr p)
  simp only [barSq, primeSq, curvaturePair,contraction,section_exterior hR hu]
  rw [he]
  ring

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [CompactSpace S] [T2Space S]

local notation "vol" => wedgeVolume Ω hΩ

include hR hu in
/-- The two integrals of the torsion term in Remark 3.4, and the
integrated linear energy formula with no balancedness hypothesis. -/
theorem integrated (hn : 0 < dimC) :
    (∫ p, torsionPair R u Ω hΩ p ∂vol) =
      -((dimC : ℝ)/2) * twoDegree Ω hΩ (α) ∧
    (∫ p, barSq R u Ω hΩ p - primeSq R u Ω hΩ p -
       (1/2 : ℝ) * curvaturePair R u Ω hΩ p ∂vol) =
      ∫ p, torsionPair R u Ω hΩ p ∂vol := by
  have he : (∫ p, torsionPair R u Ω hΩ p ∂vol) =
      -((dimC : ℝ)/2) * twoDegree Ω hΩ (α) := by
    simp_rw [torsionPair_eq R u Ω hΩ]
    rw [integral_const_mul]
    have hk := degree_of_primitive Ω hΩ (η) (section_primitive hR hu) hn
    linarith
  refine ⟨he,?_⟩
  simp_rw [trace_section R u Ω hΩ hR hu]
  rw [he, integral_const_mul,twoDegree_eq_integral Ω hΩ hn, integral_div,wedgeVolume_eq_metric hΩ]
  have hn' : (dimC : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

end NonlinearBKNMorphism.Vanishing.Vector
