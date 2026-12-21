import NonlinearBKNMorphism.Geometry.Correspondence.WeightedPush
import NonlinearBKNMorphism.Geometry.Correspondence.TotalExterior

/-!
# Differentiation of integrals over proper level sets

The weight need only be smooth over the base chart centered at the
point of differentiation. Orthogonality and preservation of the
vertical form eliminate the derivative of the volume factor.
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

local instance weightLevelSource : IsManifold 𝓘(ℝ,B × W) ∞ T := Graphs.realBaseSmooth (B × W) T
local instance weightLevelBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance weightLevelBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance weightLevelFiberRank : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W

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

local instance weightLevelV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance weightLevelMV : MeasurableSpace V := borel V
local instance weightLevelMY : MeasurableSpace Y := borel Y
local instance weightLevelBV : BorelSpace V := ⟨rfl⟩
local instance weightLevelBY : BorelSpace Y := ⟨rfl⟩

variable (corr : BaseCorrection (P := P) R m Ω ζ)

local notation "Z₀" => F.slice_of_induces ind hΩ
local notation "b₀" => unitaryFrame η hη
local notation "n₀" => Module.finrank ℂ B
local notation "k₀" => Module.finrank ℂ W
local notation "J₀" => F.jet (θ₀) (A₀) (verticalModel g)

set_option maxHeartbeats 900000



open Set Filter SubmersionAtlas
open scoped Topology

variable (F) (hw : PreservesFiberForm g R) (hp : IsProperMap (P.f ∘ F.u))

omit [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace W] [BorelSpace W] [MeasurableSpace T] [BorelSpace T]
  [T2Space T] [SecondCountableTopology T]
  [FiniteDimensional ℂ W] [IsManifold 𝓘(ℂ,B × W) 1 T] in
include hw ind hΩ in
theorem mixed_pull :
    MixedClosed (B × W) B (P.f ∘ F.u) (pullTwo (B × W) F.u Ω) := by
  intro p U hU hs t ht u v w hv hw'
  have he : plot (pullTwo (B × W) F.u Ω) p =ᶠ[𝓝 t] plot Ω (F.u ∘ p) := by
    filter_upwards [hU.mem_nhds ht] with y hy
    unfold plot D
    rw [mfderiv_comp y (F.smooth.mdifferentiable (by decide) _)
      ((hs.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))]
    rfl
  rw [he.extDeriv_eq]
  exact hw.mixed_closed ind hΩ (F.u ∘ p) U hU (F.smooth.comp_contMDiffOn hs)
    t ht u v w hv hw'

def levelAverage (r : T → ℝ) (s : S) :=
  ∫ y, r (F.fiberInclusion s y) ∂((Z₀) s).measure

local notation "K₀" => canonicalLift ind hΩ F hη

omit [MeasurableSpace S] [BorelSpace S] in
include hp hw in
theorem level_weight (r : T → ℝ) (s : S)
    (hr : ∀ y, P.f (F.u y) ∈ (chartAt B s).source →
      ContMDiffAt 𝓘(ℝ,B × W) 𝓘(ℝ,ℝ) ∞ r y) :
    Integrable (r ∘ F.fiberInclusion s) ((Z₀) s).measure ∧
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ (levelAverage ind hΩ F r) s ∧
    ∀ b, Integrable (fun y => D (B × W) ℝ r (F.fiberInclusion s y)
      ((K₀).lift (F.fiberInclusion s y) b)) ((Z₀) s).measure ∧
    D B ℝ (levelAverage ind hΩ F r) s b =
      ∫ y, D (B × W) ℝ r (F.fiberInclusion s y)
        ((K₀).lift (F.fiberInclusion s y) b) ∂((Z₀) s).measure := by
  let : ∀ s, CompactSpace (F.Fiber s) := F.compactFiber hp
  let Z := (Z₀)
  let K := (K₀)
  let O := pullTwo (B × W) F.u Ω
  obtain ⟨J⟩ := F.pureLift_nonempty
  let G := baseMetric _ (J.hermitian_of_induces ind hΩ hη (one_pos : (0 : ℝ) < 1))
  let e := realReference W
  obtain ⟨q,hs,hfwd,hrev,hq,hqi,A,maps⟩ :=
    SubmersionAtlas.of_fiber G (Module.finBasis ℝ B) e hp s (F.fiberCoordinates s)
  have hf := P.smooth.comp F.smooth
  have ho : A.Orients e O := by
    apply A.orients_of_vertical e hf (hΩ.pull F.smooth) ?_ hrev
    intro x L hl hv
    exact FiberAtlas.vertical_power_ne hf F.projection_surjective Z x _
      (e.linearIndependent.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr hl)) (fun _ => hv _)
  have hr' : A.RegularWeight r := fun i x hx => hr x (maps i x hx)
  let φ := A.chartPush (l := 0) e O (weightForm O r)
  let ev := ContinuousAlternatingMap.apply ℝ B ℝ (fun i : Fin 0 => i.elim0)
  have hφ : ContDiffAt ℝ ∞ φ (q s) :=
    (ho.chartPush_smooth (regular_weightForm ho hr')).contDiffAt
      (q.open_target.mem_nhds (q.map_source hs))
  have hsm := ev.contDiff.contDiffAt.comp (q s) hφ
  have he : levelAverage ind hΩ F r =ᶠ[𝓝 s] (ev ∘ φ) ∘ q := by
    filter_upwards [q.open_source.mem_nhds hs] with t ht
    exact (weight_integral (Z t) hf ht ho hr').2.symm
  have hq' := hfwd.contMDiffAt (q.open_source.mem_nhds hs)
  refine ⟨(weight_integral (Z s) hf hs ho hr').1,
    (hsm.contMDiffAt.comp s hq').congr_of_eventuallyEq he,?_⟩
  intro b
  have hd := weight_derivative (Z s) hf hrev hs ho hr' hfwd (mixed_pull ind hΩ F hw)
    (fun y => K.lift ((Z s).incl y) b) b
    (fun _ v hv => K.orth _ b v ((F.projection _ _).trans hv))
    (fun y => by
      rw [hqi,hq,GeneratorAction.chart_inverse_id]
      exact (F.projection _ _).symm.trans (K.right _ _))
  refine ⟨hd.1,Eq.trans ?_ hd.2⟩
  have hqs : D B B q s b = b := by
    rw [hq]
    exact DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓘(ℝ,B)) (x := s)) b
  have h₁ : D B ℝ (levelAverage ind hΩ F r) s b = fderiv ℝ (ev ∘ φ) (q s) b := by
    unfold D
    rw [he.mfderiv_eq,mfderiv_comp s (hsm.contMDiffAt.mdifferentiableAt (by simp))
      (hq'.mdifferentiableAt (by simp))]
    change D B ℝ (ev ∘ φ) (q s) (D B B q s b) = _
    rw [hqs,D,mfderiv_eq_fderiv]
    rfl
  rw [h₁]
  change fderiv ℝ (ev ∘ φ) (q s) b = extDeriv φ (q s) ![b]
  rw [extDeriv_apply (hφ.differentiableAt (by simp)),Fin.sum_univ_one]
  simp only [Fin.val_zero,pow_zero,one_smul,Matrix.cons_val_zero]
  rw [show Fin.removeNth 0 ![b] = fun i : Fin 0 => i.elim0 from Subsingleton.elim _ _]
  rfl

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
