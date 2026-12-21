import NonlinearBKNMorphism.Geometry.Correspondence.FiberWeight
import NonlinearBKNMorphism.Geometry.Correspondence.MomentAxis
import NonlinearBKNMorphism.Geometry.ComplexBundles.SmoothColumns

/-!
# The one-form obtained by integrating μ(K) on the immersed fibers

Properness provides the finite charts for smoothness near every
base point. Its derivative is an integral of derivatives of the
Hamiltonians along the orthogonal lifts of base directions.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × W) T] [IsManifold 𝓘(ℂ,B × W) 1 T]

namespace ImmersedFamily
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

open Coupling.Global MeasureTheory MetricTensor

local instance levelBetaSource : IsManifold 𝓘(ℝ,B × W) ∞ T := Graphs.realBaseSmooth (B × W) T
local instance levelBetaBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance levelBetaBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance levelBetaFiberRank : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W

open GeometricData

variable {g : FiberwiseKahlerMetric P} {R : RealConnection B V P.f}
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {m : FiberComoment B V P.f}
    (hs : SmoothConjugateField P θbar)
    (hm : FiberDomain θ θbar m) (he : Equivariant g m)
    (law : RelativeLaw g m)
    {Ω : Subfibrations.TwoForm (B × V) X}
    (ind : Induces g R (fun x => bilinear (val Ω x)))
    (hΩ : SmoothTwo Ω)

local notation "I₀" => inducedJ P R
local notation "θ₀" => realHiggs P θ
local notation "A₀" => shiftedHorizontal P R θ θbar hs

variable {η ζ : Subfibrations.TwoForm B S}
    {F : ImmersedFamily (inducedJ P R) (B × W) T} (H : F.PureLift) {l : ℝ}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)
    (hζ : SmoothTwo ζ)

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace T] [BorelSpace T] [T2Space T] [SecondCountableTopology T]
    [MeasurableSpace S] [BorelSpace S]

local instance levelBetaV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance levelBetaMV : MeasurableSpace V := borel V
local instance levelBetaMY : MeasurableSpace Y := borel Y
local instance levelBetaBV : BorelSpace V := ⟨rfl⟩
local instance levelBetaBY : BorelSpace Y := ⟨rfl⟩

variable (F) (hw : PreservesFiberForm g R) (hp : IsProperMap (P.f ∘ F.u))

local notation "Z₀" => F.slice_of_induces ind hΩ
local notation "b₀" => unitaryFrame η hη
local notation "n₀" => Module.finrank ℂ B
local notation "k₀" => Module.finrank ℂ W
local notation "J₀" => F.jet (θ₀) (A₀) (verticalModel g)

set_option maxHeartbeats 900000



open Set Filter
open scoped Topology

local notation "K₀" => canonicalLift ind hΩ F hη
local notation "φ₀" => fun s b => m.value (kAxis θ θbar s b) ∘ F.u

section
omit [MeasurableSpace S] [BorelSpace S]

omit [MeasurableSpace B] [BorelSpace B] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace T] [BorelSpace T] [T2Space T] [SecondCountableTopology T]
    [FiniteDimensional ℂ W] [IsManifold 𝓘(ℂ,B × W) 1 T] in
include law hm hs in
theorem kaxis_weight_smooth (s : S) (b : B) (y : T)
    (hy : P.f (F.u y) ∈ (chartAt B s).source) :
    ContMDiffAt 𝓘(ℝ,B × W) 𝓘(ℝ,ℝ) ∞ ((φ₀) s b) y :=
  (law s _ (hm.kAxis_admissible R hs _ _) _ hy).1.comp y (F.smooth y)

omit [MeasurableSpace B] [BorelSpace B] [T2Space T] in
theorem level_kaxis (s t : S) (b : B) :
    levelAverage ind hΩ F ((φ₀) s b) t =
      ∫ y, m.value (kField θ θbar (baseAxis s b t)) (F.u (F.fiberInclusion t y))
        ∂((Z₀) t).measure := by
  apply integral_congr_ae
  filter_upwards with y
  have he : P.f (F.u (F.fiberInclusion t y)) = t := ((Z₀) t).projects y
  simp only [Function.comp_apply,along_kAxis,he]

include hs hm law hw hp hη in
theorem level_k_integrable (s : S) (b : B) :
    Integrable (fun y => m.value (kField θ θbar b) (F.u (F.fiberInclusion s y)))
      ((Z₀) s).measure := by
  have h := (level_weight ind hΩ F hη hw hp ((φ₀) s b) s
    (kaxis_weight_smooth hs hm law F s b)).1
  refine h.congr ?_
  filter_upwards with y
  have he : P.f (F.u (F.fiberInclusion s y)) = s := ((Z₀) s).projects y
  simp only [Function.comp_apply,along_kAxis,he,baseAxis,GeneratorAction.chart_inverse_id]

def levelBeta (hs : SmoothConjugateField P θbar) (hm : FiberDomain θ θbar m)
    (law : RelativeLaw g m)
    (ind : Induces g R (fun x => bilinear (val Ω x))) (hΩ : SmoothTwo Ω)
    (F : ImmersedFamily (inducedJ P R) (B × W) T)
    (hη : Subfibrations.Hermitian (baseComplex B S) η) (hw : PreservesFiberForm g R)
    (hp : IsProperMap (P.f ∘ F.u)) (s : S) : B →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun b => ∫ y, kMoment hm (F.u (F.fiberInclusion s y)) b
      ∂(F.slice_of_induces ind hΩ s).measure
    map_add' := by
      intro a b
      simp_rw [map_add]
      exact integral_add (level_k_integrable hs hm law ind hΩ F hη hw hp s a)
        (level_k_integrable hs hm law ind hΩ F hη hw hp s b)
    map_smul' := by
      intro a b
      simp_rw [map_smul,RingHom.id_apply]
      exact integral_smul _ _ }

local notation "β" => levelBeta hs hm law ind hΩ F hη hw hp

theorem levelBeta_apply (s : S) (b : B) :
    (β) s b = ∫ y, m.value (kField θ θbar b) (F.u (F.fiberInclusion s y))
      ∂((Z₀) s).measure := rfl

theorem levelBeta_plot (s : S) (b : B) :
    (fun z => plotOne β (chartAt B s).symm z b) =ᶠ[𝓝 (chartAt B s s)]
      levelAverage ind hΩ F ((φ₀) s b) ∘ (chartAt B s).symm := by
  let c := chartAt B s
  filter_upwards [c.open_target.mem_nhds (c.map_source (mem_chart_source B s))] with z hz
  change (β) (c.symm z) (D B B c.symm z b) = levelAverage ind hΩ F ((φ₀) s b) (c.symm z)
  rw [level_kaxis,baseAxis,show (chartAt B s) (c.symm z) = z from c.right_inv hz]
  rfl

theorem levelBeta_smooth (s : S) :
    ContDiffAt ℝ ∞ (plotOne β (chartAt B s).symm) (chartAt B s s) := by
  apply NonlinearHodge.PaperGeometry.MultiComplexRegularity.contDiffAt_clm_of_apply
  intro b
  let c := chartAt B s
  have h := (level_weight ind hΩ F hη hw hp ((φ₀) s b) s
    (kaxis_weight_smooth hs hm law F s b)).2.1
  have hc : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c.symm (c s) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source (mem_chart_source _ _)))
  exact (h.comp_of_eq hc (c.left_inv (mem_chart_source B s))).contDiffAt.congr_of_eventuallyEq
    (levelBeta_plot hs hm law ind hΩ F hη hw hp s b)

theorem levelBeta_primitive : PrimitiveOf β (derivativeOne β) :=
  primitiveOf_center _ (levelBeta_smooth hs hm law ind hΩ F hη hw hp)

theorem levelBeta_derivative (s : S) (a b : B) :
    Integrable (fun y => D (B × W) ℝ ((φ₀) s b) (F.fiberInclusion s y)
      ((K₀).lift (F.fiberInclusion s y) a)) ((Z₀) s).measure ∧
    fderiv ℝ (plotOne β (chartAt B s).symm) (chartAt B s s) a b =
      ∫ y, D (B × W) ℝ ((φ₀) s b) (F.fiberInclusion s y)
        ((K₀).lift (F.fiberInclusion s y) a) ∂((Z₀) s).measure := by
  let c := chartAt B s
  have h := (level_weight ind hΩ F hη hw hp ((φ₀) s b) s
    (kaxis_weight_smooth hs hm law F s b)).2
  refine ⟨(h.2 a).1,Eq.trans ?_ (h.2 a).2⟩
  have hd := (levelBeta_smooth hs hm law ind hΩ F hη hw hp s).differentiableAt (by simp)
  have he := (levelBeta_plot hs hm law ind hΩ F hη hw hp s b).fderiv_eq (𝕜 := ℝ)
  rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const b _)).fderiv] at he
  have h₀ := DFunLike.congr_fun he a
  simp only [add_apply,zero_apply,map_zero,zero_add,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply] at h₀
  refine h₀.trans ?_
  have hc : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c.symm (c s) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source (mem_chart_source _ _)))
  have h' : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ (levelAverage ind hΩ F ((φ₀) s b)) (c.symm (c s)) := by
    rw [c.left_inv (mem_chart_source B s)]
    exact h.1
  have hd' := mfderiv_comp (c s) (h'.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd'
  refine (DFunLike.congr_fun hd' a).trans ?_
  change D B ℝ _ (c.symm (c s)) (D B B c.symm (c s) a) = _
  rw [c.left_inv (mem_chart_source B s),GeneratorAction.chart_inverse_id]

end
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
