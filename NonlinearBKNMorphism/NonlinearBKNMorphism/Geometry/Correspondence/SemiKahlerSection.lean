import NonlinearBKNMorphism.Geometry.Correspondence.IntrinsicSection
import Batteries.Tactic.OpenPrivate

/-!
# The section criterion under the semi-Kähler condition

In a real chart write A for the matrix of the negative fundamental
form. The contraction of dΩ against the inverse matrix is a one-form.
Its vanishing suffices for each column of the density-weighted bivector
to have zero divergence. This gives the balanced atlas for the volume
of the original Hermitian metric without requiring dΩ to vanish.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Bundle Filter Matrix Set MeasureTheory TopologicalSpace Coupling Coupling.Global
open scoped Manifold Topology ContDiff

universe u v w z

namespace KahlerMatrix

open private smooth_inv smooth_root from NonlinearBKNMorphism.Analysis.Bochner.KahlerBalance

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {x : E} {A : E → Matrix ι ι ℝ}
    (ha : ∀ i j, ContDiffAt ℝ 1 (fun y => A y i j) x) (hn : (A x).det ≠ 0)


omit [DecidableEq ι] in
private theorem balanced_trace (C : Matrix ι ι ℝ) (d : ι → ι → ι → ℝ)
    (hs : ∀ i j, C i j = -C j i)
    (hd : ∀ b, ∑ i, ∑ a, C i a * (d i a b - d a i b - d b a i) = 0) (b : ι) :
    2 * (∑ i, ∑ a, C i a * d i a b) = ∑ i, ∑ a, C a i * d b i a := by
  have h : (∑ i, ∑ a, C i a * d a i b) = -(∑ i, ∑ a, C i a * d i a b) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hs a i, neg_mul]
  have q := hd b
  simp only [mul_sub, Finset.sum_sub_distrib, h, sub_neg_eq_add, ← two_mul] at q
  rw [Finset.sum_comm (f := fun i a => C a i * d b i a)]
  exact sub_eq_zero.mp q

include ha hn in
/-- The trace of the exterior derivative controls the divergence of the
inverse matrix multiplied by its natural density. -/
theorem divergence_of_trace (b : ι → E) (c : ℝ)
    (hs : ∀ i j, (A x)⁻¹ i j = -(A x)⁻¹ j i)
    (hd : ∀ k, ∑ i, ∑ j, (A x)⁻¹ i j *
      (fderiv ℝ (fun y => A y j k) x (b i) - fderiv ℝ (fun y => A y i k) x (b j) -
        fderiv ℝ (fun y => A y j i) x (b k)) = 0)
    (l : ι) : ∑ i, fderiv ℝ (weighted A c i l) x (b i) = 0 := by
  let d (i a k) := fderiv ℝ (fun y => A y a k) x (b i)
  let C := (A x)⁻¹
  let t (k) := ∑ i, ∑ a, C a i * d k i a
  have h₂ : 2 * (∑ i, fderiv ℝ (fun y => (A y)⁻¹ i l) x (b i)) =
      -∑ k, t k * C k l := by
    simp only [inv_derivative ha hn, Finset.sum_neg_distrib, mul_neg]
    rw [Finset.sum_comm (f := fun i k =>
      (∑ a, C i a * d i a k) * C k l), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, ← mul_assoc]
    exact congrArg (· * C k l) (balanced_trace C d hs hd k)
  have hr := (smooth_root ha hn).differentiableAt (by simp)
  have hi (i) := (smooth_inv ha hn i l).differentiableAt (by simp)
  have hh : 2 * (∑ i, fderiv ℝ (fun y => root A y * (A y)⁻¹ i l) x (b i)) = 0 := by
    simp only [fderiv_fun_mul hr (hi _), add_apply, smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [mul_add, mul_left_comm 2, h₂, mul_neg, neg_add_eq_zero]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm 2, root_derivative ha hn]
    change root A x * (t i * C i l) = C i l * (t i * root A x)
    ring
  have hz := (mul_eq_zero.mp hh).resolve_left (two_ne_zero (α := ℝ))
  unfold weighted
  simp only [fderiv_const_mul (hr.fun_mul (hi _)), smul_apply, smul_eq_mul,
    ← Finset.mul_sum, hz, mul_zero]

end KahlerMatrix

namespace MetricTensor

open private forward minusI_apply back_eq weighted_inverse contraction_bivector invertible inverse_skew
  from NonlinearBKNMorphism.Analysis.Bochner.KahlerBalance

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]
  [IsManifold 𝓘(ℝ, B) ∞ S] {n d : ℕ}
  (g : MetricTensor B S) (b : Module.Basis (Fin d) ℝ B)

local notation "E" => 𝓘(ℝ, B)


/-- The trace condition in coordinates, written only with derivatives
of the covariant matrix of the form. -/
structure HasZeroTrace : Prop where
  smooth : ∀ p i j y, y ∈ (chartAt B p).target →
    ContDiffAt ℝ 1 (fun z => g.skewMatrix b p z i j) y
  trace : ∀ p y, y ∈ (chartAt B p).target → ∀ k,
    ∑ i, ∑ j, (g.skewMatrix b p y)⁻¹ i j *
      (fderiv ℝ (fun z => g.skewMatrix b p z j k) y (b i) -
        fderiv ℝ (fun z => g.skewMatrix b p z i k) y (b j) -
        fderiv ℝ (fun z => g.skewMatrix b p z j i) y (b k)) = 0

/-- Contract the actual exterior derivative of a two-form with the
inverse of the matrix of the Hermitian form. -/
def PrimitiveDifferential (Ω : Subfibrations.TwoForm B S) : Prop :=
  ∀ p y, y ∈ (chartAt B p).target → ∀ w : B,
    ∑ i, ∑ j, (g.skewMatrix b p y)⁻¹ i j *
      extDeriv (plot Ω (chartAt B p).symm) y ![b i,b j,w] = 0

theorem primitive_of_closed [FiniteDimensional ℝ B]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.SmoothTwo Ω)
    (hd : Subfibrations.ClosedTwo Ω) : g.PrimitiveDifferential b Ω := by
  intro p y hy w
  have h := (regularity_plot hΩ (chartAt B p).open_target
    (p := (chartAt B p).symm) contMDiffOn_chart_symm).2 hd y hy
  simp [h]

/-- Identification of the alternating derivative in a real coordinate
basis, including the sign from using the matrix of the negative form. -/
theorem HasZeroTrace.of_form [FiniteDimensional ℝ B]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.SmoothTwo Ω)
    (hd : g.PrimitiveDifferential b Ω)
    (hm : ∀ s u v, g.form s (Complex.I • u) v = val Ω s ![u,v]) : g.HasZeroTrace b := by
  have hp (p : S) := regularity_plot hΩ (chartAt B p).open_target
    (p := (chartAt B p).symm) contMDiffOn_chart_symm
  have he (p : S) (y : B) (hy : y ∈ (chartAt B p).target) (i j : Fin d) :
      (fun z => g.skewMatrix b p z i j) =ᶠ[𝓝 y]
        fun z => -(plot Ω (chartAt B p).symm z ![b i,b j]) := by
    filter_upwards [(chartAt B p).open_target.mem_nhds hy] with z hz
    have h := back_eq p _ ((chartAt B p).map_target hz)
    rw [(chartAt B p).right_inv hz] at h
    simp only [skewMatrix, LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.comp_apply,
      LinearMap.comp_apply, minusI_apply, map_neg, LinearMap.neg_apply, hm, h]
    change _ = -val Ω ((chartAt B p).symm z) (_ ∘ ![b i,b j])
    congr 2
    ext k
    fin_cases k <;> rfl
  constructor
  · intro p i j y hy
    have h := (hp p).1.contDiffAt ((chartAt B p).open_target.mem_nhds hy)
    have q := (ContinuousAlternatingMap.apply ℝ B ℝ ![b i,b j]).contDiff.contDiffAt.comp y h
    exact (q.neg.of_le (by simp)).congr_of_eventuallyEq (he p y hy i j)
  · intro p y hy k
    have h := (hp p).1.contDiffAt ((chartAt B p).open_target.mem_nhds hy)
    refine Eq.trans ?_ (neg_eq_zero.mpr (hd p y hy (b k)))
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_neg]
    congr 1
    have h₁ := extDeriv_constant_triple y (h.differentiableAt (by simp)) (b i) (b j) (b k)
    have h₂ : (fun z => g.skewMatrix b p z j i) =ᶠ[𝓝 y]
        (fun z => plot Ω (chartAt B p).symm z ![b i,b j]) := by
      filter_upwards [he p y hy j i] with z hz
      exact hz.trans (by rw [swap_two, neg_neg])
    rw [(he p y hy j k).fderiv_eq, (he p y hy i k).fderiv_eq, h₂.fderiv_eq,
      fderiv_fun_neg, fderiv_fun_neg, neg_apply, neg_apply]
    linarith

variable {fr : S → Module.Basis (Fin n) ℂ B}
  (hu : ∀ s i j, g.form s (realFrame (fr s) i) (realFrame (fr s) j) =
    if i = j then 1 else 0)

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [FiniteDimensional ℝ B] [T2Space S] [CompactSpace S]

/-- The weighted inverse coefficients, their regularity and their
divergence are all determined by the Hermitian metric. -/
def balancedOfTrace (hunit : ∀ s i j, g.form s (realFrame (fr s) i) (realFrame (fr s) j) =
    if i = j then 1 else 0) (hk : g.HasZeroTrace b) : Balanced (g.atlas b n) n where
  D i := KahlerMatrix.weighted (g.skewMatrix b ((g.cover b n).index i)) n.factorial
  v i s r := forward (B := B) ((g.cover b n).index i) s (fr s r)
  w i s r := forward (B := B) ((g.cover b n).index i) s (Complex.I • fr s r)
  smooth i j l y hy := KahlerMatrix.smooth_weighted
    (A := g.skewMatrix b ((g.cover b n).index i)) (fun a c => hk.smooth _ a c y hy)
    (invertible g b hunit _ y hy) _ _ _
  closed i l y hy := by
    let p := (g.cover b n).index i
    have hy' : y ∈ (chartAt B p).target := hy
    apply KahlerMatrix.divergence_of_trace (A := g.skewMatrix b p)
      (fun a c => hk.smooth p a c y hy') (invertible g b hunit p y hy') b _ _ (hk.trace p y hy')
    have h := inverse_skew g b hunit p _ ((chartAt B p).map_target hy')
    rwa [(chartAt B p).right_inv hy'] at h
  inverse i s hs M :=
    (weighted_inverse g b (n := n) ((g.cover b n).index i) s hs M).trans
      (contraction_bivector g b hunit _ s hs M)

/-- Starting with a semi-Kähler metric and a pointwise unitary basis, the
constructed balanced atlas realizes that frame in the sense of §4. -/
theorem frameChartsOfTrace [IsManifold 𝓘(ℂ, B) 1 S] [FiniteDimensional ℂ B]
    (hk : g.HasZeroTrace b) :
    Graphs.Hamiltonian.FrameCharts (g.balancedOfTrace b hu hk) fr := by
  have hf (p s : S) (hs : s ∈ (chartAt B p).source) (v : B) :
      D B B (chartAt B p).symm (chartAt B p s) (forward (B := B) p s v) = v := by
    change (D B B (chartAt B p).symm (chartAt B p s)).toLinearMap _ = v
    rw [← back_eq p s hs]
    exact (trivializationAt B (TangentSpace E) p).symmL_continuousLinearMapAt
      (R := ℝ) hs v
  constructor
  · intro i
    exact contMDiffOn_chart_symm
  · intro i s hs
    let p := (g.cover b n).index i
    have h : s ∈ (chartAt B p).source := hs
    apply ((g.inverseDensity b n p).regular s h).congr
    intro y hy
    exact indicator_of_mem hy _
    exact indicator_of_mem h _
  · intro i s hs r
    exact hf ((g.cover b n).index i) s hs _
  · intro i s hs r
    exact hf ((g.cover b n).index i) s hs _

end MetricTensor


section Semi

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S] (Ω : Subfibrations.TwoForm B S)
    (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

local instance semiRealBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance semiRealDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

/-- The semi-Kähler condition in the form ΛΩ(dΩ) = 0. -/
def SemiKahler : Prop :=
  (baseMetric Ω hΩ).PrimitiveDifferential (Module.finBasis ℝ B) Ω

theorem semiKahler_of_closed (hd : Subfibrations.ClosedTwo Ω) : SemiKahler Ω hΩ :=
  (baseMetric Ω hΩ).primitive_of_closed (Module.finBasis ℝ B) Ω hΩ.1 hd

theorem semiKahler_trace (hd : SemiKahler Ω hΩ) :
    (baseMetric Ω hΩ).HasZeroTrace (Module.finBasis ℝ B) :=
  MetricTensor.HasZeroTrace.of_form _ _ Ω hΩ.1 hd (baseMetric_form Ω hΩ)

end Semi

section Applications

open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Definition216
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Vanishing

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z} {n : ℕ}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  (g : FiberwiseKahlerMetric P)
  (H : RealConnection B V P.f)
  (ωX : Subfibrations.TwoForm (B × V) X)
  (fr : S → Module.Basis (Fin n) ℂ B)
  [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace S] [BorelSpace S] [CompactSpace S]
  (Ω : Subfibrations.TwoForm B S)
  (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
  (hunit : Unitary Ω fr) (hn : 0 < n)

open Graphs.Hamiltonian

local instance semiSectionRealBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance semiSectionRealDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

local notation "vol" => MetricTensor.volume (baseMetric Ω hΩ) (Module.finBasis ℝ B) n
local notation "W" => (fun x => bilinear (Global.val ωX x))

open Global
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [ConnectedSpace Y]
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {E ι : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]

include hunit hn in
/-- Corollary 4.19 for a semi-Kähler base. The volume and the balanced atlas
come from the given Hermitian form and the parallelism tests are local. -/
theorem intrinsic_balanced_section
    (hd : SemiKahler Ω hΩ)
    (c : (x : X) → Presentation g H θ θbar x F (L x) (E x) (ι x))
    (hs : SmoothConjugateField P θbar)
    (par : ∀ x, LocalParallel c x)
    (ind : Induces g H W) (hf : ∀ x, (c x).Flat) (hg : ∀ x, (c x).Higgs)
    (smooth : Subfibrations.SmoothTwo ωX) (closed : Subfibrations.ClosedTwo ωX)
    (hm : SmoothAlong (V := V) P.f (realPotential c))
    (ham : CurvatureHamiltonian H ωX (realPotential c))
    (A : AlmostConnection P) (D : QuotientDbar P)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D) :
    ∃! η : Subfibrations.TwoForm B S, Subfibrations.SmoothTwo η ∧ Corrected c ωX η ∧
      ∀ u : SmoothSection B V P.f, IsFlat u (totalConnection P H θ θbar hs) ↔
        IsHiggsSection P u D θ ∧ degree vol fr
          (sectionForm u W - (fun s a b => Global.val η s ![a,b])) = 0 := by
  have hk := semiKahler_trace Ω hΩ hd
  have fc := (baseMetric Ω hΩ).frameChartsOfTrace (Module.finBasis ℝ B) (fr := fr) hunit hk
  exact intrinsic_bundle_hodge c hs fc (fun _ => contMDiffOn_chart) par ωX ind hf hg
    smooth closed hm ham A D hA hD hn

end Applications

end NonlinearBKNMorphism.Bochner
