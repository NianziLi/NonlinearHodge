import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedVolume
import NonlinearBKNMorphism.Geometry.Correspondence.FiberAction
import NonlinearBKNMorphism.Analysis.Bochner.SubordinateAtlas

/-!
# A parallel comoment on the ambient bundle of an immersed family

The primitive for the horizontal Stokes formula is obtained by
evaluating the original comoment on the base coordinates of the
adapted charts. Parallelism is used only on the ambient bundle.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.ImmersedFamily
open MeasureTheory Graphs Graphs.Hamiltonian Bochner

open Coupling Sections
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z d t


variable {B V R : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedSpace ℂ R]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}

variable {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {E ι : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    (c : (x : X) → Presentation g H θ θbar x R (L x) (E x) (ι x))
    (hs : SmoothConjugateField P θbar)

    [FiniteDimensional ℝ B]

open SmoothMorphism Transgression Coupling.Global

variable {D : Type d} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] {T : Type t} [TopologicalSpace T] [ChartedSpace D T]
    [FiniteDimensional ℝ D] [FiniteDimensional ℂ D]
    [MeasurableSpace T] [MeasurableSpace D] [MeasurableSpace B] [MeasurableSpace S]
    {μ : Measure T} {ν : Measure D} {A : VolumeAtlas μ ν}
    {σ : Measure S} {τ : Measure B} {A₀ : VolumeAtlas σ τ}
    {a k : ℕ} {g₀ : Balanced A₀ a} (b : S → Module.Basis (Fin a) ℂ B)
    (hA : A₀.Regular)
    {Ω : Subfibrations.TwoForm (B × V) X}
    {ζ : Subfibrations.TwoForm B S} (corr : Corrected c Ω ζ)
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (hf : ∀ x, (c x).Flat) (hg : ∀ x, (c x).Higgs)
    (e : (x : X) → Graphs.Hermitian.Model (fiberHermitian P g x) (firstDim P x))
    (F : ImmersedFamily (inducedJ P H) D T)
    (C : GraphVolume.Adapted A g₀ (P.f ∘ F.u) k
      (fun i => plot (pullTwo D F.u Ω) (A.patch i).chart.symm)
      (fun s => b s) (fun s j => Complex.I • b s j))
    (ho : SmoothTwo Ω) (hc : ClosedTwo Ω)

local notation "d₀" => factors c hs Ω ζ corr e ind hf hg
local notation "B₀" => (fun x => b (P.f (F.u x)))
local notation "I₀" => inducedJ P H
local notation "θ₀" => realHiggs P θ
local notation "H₀" => shiftedHorizontal P H θ θbar hs

omit [IsScalarTower ℝ ℂ D] [FiniteDimensional ℝ D] [FiniteDimensional ℂ D] in
include hA in
theorem ambient_regular (p : ∀ y, LocalParallel c y)
    (i : Fin A.count) (y : D) (hy : y ∈ (A.patch i).chart.target) :
    ContDiffAt ℝ 1 (inChart c (A₀.patch (C.idx i)).chart ∘ F.u ∘ (A.patch i).chart.symm) y := by
  have hm : Set.MapsTo (F.u ∘ (A.patch i).chart.symm) (A.patch i).chart.target
      (P.f ⁻¹' (A₀.patch (C.idx i)).chart.source) :=
    fun _ ht => C.maps i _ ((A.patch i).chart.map_target ht)
  have h := (inChart_regular (hA.forward _) (hA.inverse _) p).comp
    ((F.smooth.comp_contMDiffOn (C.smooth i)).of_le (by simp)) hm
  exact (contMDiffOn_iff_contDiffOn.mp h).contDiffAt
    ((A.patch i).chart.open_target.mem_nhds hy)

/-- All ambient tests now follow from local parallelism. -/
def parallelPotentials (p : ∀ y, LocalParallel c y) :
    F.Potentials d₀ B₀ (F.balance b d₀ C ho hc) where
  h i := inChart c (A₀.patch (C.idx i)).chart
  smooth := ambient_regular c b hA F C p
  tests i x hx j := by
    let z := F.u x
    let r := b (P.f z) j
    let l := C.idx i
    have h := C.maps i x hx
    apply (p z).tests h (hA.forward l) (hA.inverse l) hs (e z) r
    · change Global.D B B (A₀.patch l).chart.symm ((A₀.patch l).chart (P.f z))
        (g₀.v (C.idx i) ((P.f ∘ F.u) x) j) = _
      rw [← C.first i x hx j]
      exact GraphVolume.reverse_chart A₀ l (P.f z) h r
    · change Global.D B B (A₀.patch l).chart.symm ((A₀.patch l).chart (P.f z))
        (g₀.w (C.idx i) ((P.f ∘ F.u) x) j) = _
      rw [← C.second i x hx j]
      exact GraphVolume.reverse_chart A₀ l (P.f z) h (Complex.I • r)

variable [OpensMeasurableSpace T] [BorelSpace D] [Measure.IsAddHaarMeasure ν]

include hA corr ind hf hg e C ho hc in
theorem flat_to_higgs_of_action
    {m : FiberComoment B V P.f} (ρ : FiberAction c m)
    (law : m.HamiltonianLaw Ω) (par : m.Parallel H)
    (flat : F.IsFlat H₀) : F.IsHiggs θ₀ :=
  (parallelPotentials c hs b hA corr ind hf hg e F C ho hc
    (ρ.localParallel hs law par ind)).flat_to_higgs flat

end NonlinearBKNMorphism.Subfibrations.ImmersedFamily
