import NonlinearBKNMorphism.Examples.Projective538
import NonlinearBKNMorphism.Examples.Projective537Gram
import NonlinearBKNMorphism.Analysis.Bochner.MetricCharts
import NonlinearBKNMorphism.Analysis.Bochner.UnitaryVolume
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# The projective fiber measure in affine coordinates

The determinant over the reals is the squared norm of the complex
Gram determinant. On each full affine chart, the Riemannian density
therefore agrees with the Fubini–Study density obtained from curvature.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subbundles.Projective537.Affine

open MeasureTheory Set TopologicalSpace Bochner Bochner.DensityChart Bochner.MetricTensor Coupling.Global
open scoped Manifold ContDiff LinearAlgebra.Projectivization InnerProductSpace

variable {k : ℕ}

def metricOperator (z : Model k) : Model k →ₗ[ℂ] Model k :=
  ((Real.pi : ℂ) * scale z)⁻¹ •
    (LinearMap.id - ((scale z : ℂ)⁻¹ • (innerSL ℂ z).toLinearMap.smulRight z))

theorem metricOperator_apply (z u v : Model k) :
    ⟪u, metricOperator z v⟫_ℂ = metric z u v := by
  simp only [metricOperator, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
    inner_smul_right, inner_sub_right, metric, tangent_inner, div_eq_mul_inv]
  ring

theorem metricOperator_det (z : Model k) : (metricOperator z).det = (gram z).det := by
  let b := EuclideanSpace.basisFun (Fin k) ℂ
  have he : LinearMap.toMatrix b.toBasis b.toBasis (metricOperator z) = gram z := by
    ext i j
    rw [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply]
    exact metricOperator_apply z _ _
  rw [← he,LinearMap.det_toMatrix]

theorem real_gram_det (z : Model k)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ (Model k))) ℝ (Model k))
    (g : LinearMap.BilinForm ℝ (Model k)) (hg : ∀ u v, g u v = (metric z u v).re) :
    k.factorial * Real.sqrt |(LinearMap.BilinForm.toMatrix b.toBasis g).det| = density z := by
  have he : LinearMap.BilinForm.toMatrix b.toBasis g =
      LinearMap.toMatrix b.toBasis b.toBasis ((metricOperator z).restrictScalars ℝ) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply,LinearMap.toMatrix_apply,b.coe_toBasis,
      b.coe_toBasis_repr_apply,b.repr_apply_apply,hg,← metricOperator_apply]
    rw [PiLp.inner_apply,PiLp.inner_apply,Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ => rfl
  rw [he,LinearMap.det_toMatrix,LinearMap.det_restrictScalars,Algebra.norm_complex_apply,
    Complex.normSq_eq_norm_sq,abs_of_nonneg (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),
    metricOperator_det]
  have h := congrArg norm (density_gram z)
  rw [Complex.norm_real,Real.norm_of_nonneg (density_pos z).le,norm_mul,Complex.norm_natCast] at h
  exact h.symm

variable {U E B : Type*} [TopologicalSpace U] [ChartedSpace (Model k) U]
    [IsManifold 𝓘(ℂ,Model k) 1 U] [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace (ℙ ℂ E)] [BorelSpace (ℙ ℂ E)]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {Ω : Subfibrations.TwoForm (Model k) U}
    (hΩ : Subfibrations.Hermitian (baseComplex (Model k) U) Ω)
    (q : U ≃ᵐ ℙ ℂ E) (A : Gauge B E) {x : B}
    (h : DifferentiableAt ℝ A x)

local instance affineReal : IsManifold 𝓘(ℝ,Model k) ∞ U := Graphs.realBaseSmooth _ _

/-- In homogeneous coordinates the vertical metric is the real part
of the dual Chern form applied to the chosen projective representatives. -/
def Charts : Prop :=
  ∀ y : U, ∃ (c : OpenPartialHomeomorph U (Model k)) (e : Ambient k ≃ₗᵢ[ℂ] E),
    y ∈ c.source ∧ c.target = univ ∧
    ContMDiffOn 𝓘(ℝ,Model k) 𝓘(ℝ,Model k) ∞ c c.source ∧
    ContMDiffOn 𝓘(ℝ,Model k) 𝓘(ℝ,Model k) ∞ c.symm c.target ∧
    (∀ z, q (c.symm z) = point e z) ∧
    ∀ z u v, val Ω (c.symm z)
      ![D (Model k) (Model k) c.symm z u,Complex.I • D (Model k) (Model k) c.symm z v] =
        chernForm ((-1 : ℝ) • coefficient A) (x,e (representative z))
          (0,e (tangent z u)) (0,Complex.I • e (tangent z v))

open private restrict_volume_chart localJac from
  NonlinearBKNMorphism.Analysis.Bochner.MetricCharts

include h in
theorem chart_volume (charts : Charts (Ω := Ω) (x := x) q A) (e : Ambient k ≃ₗᵢ[ℂ] E) :
    (wedgeVolume Ω hΩ).map q = curvatureVolume e A x := by
  choose c d hm ht hf hi hp he using charts
  let g := baseMetric Ω hΩ
  let b := stdOrthonormalBasis ℝ (Model k)
  let ν := (fsVolume e).map q.symm
  have eq (y : U) : (wedgeVolume Ω hΩ).restrict (c y).source = ν := by
    have hden (z : Model k) : g.chartDensity b.toBasis k (c y) ((c y).symm z) = density z := by
      apply real_gram_det
      intro u v
      rw [metric_re (d y) A h,← he]
      have ht' : z ∈ (c y).target := ht y ▸ mem_univ _
      unfold chartGram chartInverse
      rw [(c y).right_inv ht']
      rfl
    have hw : Gluing.weight (fun _ : Unit => c y) (localJac g b.toBasis k (c y)) () =
        fun z => ENNReal.ofReal (density z) := by
      funext z
      rw [Gluing.weight,localJac,inv_inv,hden]
    rw [wedgeVolume_eq_metric,show Module.finrank ℂ (Model k) = k by simp [Model],
      g.volume_basis _ _ b.toBasis,
      restrict_volume_chart g b.toBasis k (c y) (hf y) (hi y),
      Gluing.patch,hw,ht,Measure.restrict_univ,b.addHaar_eq_volume]
    unfold ν
    rw [fsVolume_independent e (d y),fsVolume,Measure.map_map q.symm.measurable
      (continuous_point (d y)).measurable]
    exact congrArg (fun f => (affineVolume k).map f)
      (funext fun z => by rw [Function.comp_apply,← hp,q.symm_apply_apply])
  have hcov : ⋃ y, (c y).source = univ :=
    eq_univ_of_forall fun y => mem_iUnion.mpr ⟨y,hm y⟩
  obtain ⟨J,hJ,hc⟩ := isOpen_iUnion_countable (fun y : U => (c y).source)
    (fun y => (c y).open_source)
  rw [hcov] at hc
  have hv : wedgeVolume Ω hΩ = ν := by
    apply Measure.ext_of_biUnion_eq_univ hJ hc
    intro y _
    rw [← eq y,Measure.restrict_restrict_of_subset (Set.Subset.refl _)]
  rw [hv,curvatureVolume_eq e A h]
  unfold ν
  rw [Measure.map_map q.measurable q.symm.measurable,MeasurableEquiv.self_comp_symm,
    Measure.map_id]

end NonlinearBKNMorphism.Subbundles.Projective537.Affine

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner Subbundles.Projective537

universe v w z d t

variable {B V : Type} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {k : ℕ}
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × (Affine.Model k)) T] [IsManifold 𝓘(ℂ,B × (Affine.Model k)) 1 T]

namespace ImmersedFamily.Projective
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

open Coupling.Global MeasureTheory MetricTensor

local instance affineDegreeSource : IsManifold 𝓘(ℝ,B × (Affine.Model k)) ∞ T := Graphs.realBaseSmooth (B × (Affine.Model k)) T
local instance affineDegreeBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance affineDegreeBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

open GeometricData

variable {g : FiberwiseKahlerMetric P} {R : RealConnection B V P.f}
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {m : FiberComoment B V P.f}
    (hs : SmoothConjugateField P θbar)
    (ha : FiberAdapted θ θbar m)
    (law : RelativeLaw g m)
    {Ω : Subfibrations.TwoForm (B × V) X}
    (ind : Induces g R (fun x => bilinear (val Ω x)))
    (hΩ : SmoothTwo Ω)

local notation "I₀" => inducedJ P R
local notation "θ₀" => realHiggs P θ
local notation "A₀" => shiftedHorizontal P R θ θbar hs

variable {η : Subfibrations.TwoForm B S}
    {F : ImmersedFamily (inducedJ P R) (B × (Affine.Model k)) T} (H : F.PureLift) {l : ℝ}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)

variable [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace T] [BorelSpace T] [T2Space T] [CompactSpace T] [SecondCountableTopology T]
    [MeasurableSpace S] [BorelSpace S]
    {U : S → Type d} [∀ s, TopologicalSpace (U s)] [∀ s, ChartedSpace (Affine.Model k) (U s)]
    [∀ s, IsManifold 𝓘(ℂ,(Affine.Model k)) 1 (U s)] [∀ s, CompactSpace (U s)]
    [∀ s, SecondCountableTopology (U s)]
    [∀ s, MeasurableSpace (U s)] [∀ s, BorelSpace (U s)]
    (Z : ∀ s, FiberSlice (Affine.Model k) (U s) (P.f ∘ F.u) s (pullTwo (B × (Affine.Model k)) F.u Ω))
    (hol : ∀ s y v, D (Affine.Model k) (B × (Affine.Model k)) (Z s).incl y (Complex.I • v) =
      Complex.I • D (Affine.Model k) (B × (Affine.Model k)) (Z s).incl y v)

local instance affineDegreeFibers (s : S) : IsManifold 𝓘(ℝ,(Affine.Model k)) ∞ (U s) := Graphs.realBaseSmooth (Affine.Model k) (U s)

local notation "n₀" => Module.finrank ℂ B
local notation "k₀" => Module.finrank ℂ (Affine.Model k)

open Subbundles Subbundles.Projective537
open scoped LinearAlgebra.Projectivization InnerProductSpace

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] [MeasurableSpace (ℙ ℂ G)] [BorelSpace (ℙ ℂ G)]
    {K : S → Gauge B E} {j : S → G →ₗᵢ[ℂ] E}
    {point : ∀ s, U s ≃ᵐ ℙ ℂ G}

include hη hΩ ind H hol ha law in
/-- Corollary 5.38 using local projective coordinates and the Chern
coefficients of the vertical metric. All fiber measure comparisons
follow from the given affine charts. -/
theorem split_adiabatic_of_charts (C : Coordinates Z K j point)
    (dim : Module.finrank ℂ G = k + 1)
    (charts : ∀ s, Affine.Charts (Ω := (Z s).omega) (x := 0)
      (point s) (induced (K s) (j s))) (hn : 0 < n₀) (hl : 0 < l) :
    F.exteriorDegree (θ₀) (A₀) (verticalModel g) Ω 0 (H.splitForm Ω η l)
        (H.hermitian_of_induces ind hΩ hη hl) =
      -(l ^ (n₀-1)) / ((k : ℝ) + 1) * ((n₀+k-1).choose k : ℝ) *
        Bochner.degree (wedgeVolume η hη) (unitaryFrame η hη)
          (fun s => firstChern (induced (K s) (j s)) 0) := by
  have hk : k₀ = k := by simp [Affine.Model]
  let e := Affine.frame (k := k₀) (E := G) (by rw [hk,dim])
  have hv (s : S) (d : ℕ) (hd : d = k) (a : Affine.Ambient d ≃ₗᵢ[ℂ] G) :
      (Z s).measure.map (point s) = Affine.curvatureVolume a (induced (K s) (j s)) 0 := by
    subst d
    exact Affine.chart_volume (Z s).positive (point s) (induced (K s) (j s))
      (induced_differentiable (K s) (j s) (C.diff s)) (charts s) a
  have he := split_adiabatic_exact hs ha law ind hΩ H hη hol C (fun _ => e)
    (fun s => hv s _ hk e) hn hl
  rwa [hk] at he

end ImmersedFamily.Projective
end NonlinearBKNMorphism.Subfibrations
