import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedContinuity
import NonlinearBKNMorphism.Geometry.Correspondence.BundleContinuity
import NonlinearBKNMorphism.Analysis.Bochner.ExteriorPowerPlots
import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedAction
import NonlinearBKNMorphism.Geometry.Correspondence.RefineBalance
import NonlinearBKNMorphism.Geometry.Correspondence.AuxiliaryFactors
import NonlinearBKNMorphism.Analysis.Integration.ProjectedBalance

/-!
# The ambient comoment and the anomaly integral

Pull the covector through the differential of the projection. On the
overlap of a source chart and a base chart, both derivative tests follow
from the same horizontal bracket on the ambient bundle. Refinement of
the source atlas leaves the degree measure unchanged.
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
    [IsManifold 𝓘(ℝ,D) ∞ T]
    {n : ℕ} (f : T → Module.Basis (Fin n) ℂ D)
    (a : Balanced A n) (fc : FrameCharts a f)
    (hA : A₀.Regular)
    (hf : ∀ x, (c x).Flat) (hg : ∀ x, (c x).Higgs)
    (e : (x : X) → Graphs.Hermitian.Model (fiberHermitian P g x) (firstDim P x))
    (F : ImmersedFamily (inducedJ P H) D T)

local notation "d₀" => auxiliaryFactors c hs e hf hg
local notation "θ₀" => realHiggs P θ
local notation "H₀" => shiftedHorizontal P H θ θbar hs
local notation "J₀" => F.jet θ₀ H₀ e
local notation "C₀" => Frame.sampled (fun x => RelativeJet.op ((J₀) x)) f
local notation "F₀" => (fun x => RelativeJet.tangent ((J₀) x))

def parallelSource (p : ∀ y, LocalParallel c y)
    (idx : Fin A.count → Fin A₀.count)
    (maps : ∀ i x, x ∈ (A.patch i).chart.source →
      P.f (F.u x) ∈ (A₀.patch (idx i)).chart.source) :
    F.SourcePotentials (fields d₀) f a := by
  let _ := realBaseSmooth B S
  have sm := P.smooth.comp F.smooth
  have one (i : Fin A.count) (x : T) (hx : x ∈ (A.patch i).chart.source) (j : Fin n) :
      a.v i x j = Global.D D D (A.patch i).chart x (f x j) :=
    ((GraphVolume.forward_chart A i x hx _).symm.trans
      (congrArg (Global.D D D (A.patch i).chart x) (fc.first i x hx j)))
  have two (i : Fin A.count) (x : T) (hx : x ∈ (A.patch i).chart.source) (j : Fin n) :
      a.w i x j = Global.D D D (A.patch i).chart x (Complex.I • f x j) :=
    ((GraphVolume.forward_chart A i x hx _).symm.trans
      (congrArg (Global.D D D (A.patch i).chart x) (fc.second i x hx j)))
  refine {
    first := one
    second := two
    c := fun i => (A₀.patch (idx i)).chart
    h := fun i => inChart c (A₀.patch (idx i)).chart
    projection := Balanced.projection_smooth A₀ idx (P.f ∘ F.u) sm maps fc.smooth hA.forward
    smooth := ?_
    tests := ?_ }
  · intro i y hy
    have hm : Set.MapsTo (F.u ∘ (A.patch i).chart.symm) (A.patch i).chart.target
        (P.f ⁻¹' (A₀.patch (idx i)).chart.source) :=
      fun _ ht => maps i _ ((A.patch i).chart.map_target ht)
    have h := (inChart_regular (hA.forward _) (hA.inverse _) p).comp
      ((F.smooth.comp_contMDiffOn (fc.smooth i)).of_le (by simp)) hm
    exact (contMDiffOn_iff_contDiffOn.mp h).contDiffAt
      ((A.patch i).chart.open_target.mem_nhds hy)
  · intro i x hx j
    let z := F.u x
    let l := idx i
    let φ := (A₀.patch l).chart
    have read (u : D) :
        Global.D B B φ.symm (φ (P.f z))
          (fderiv ℝ (F.localMap (A := A) i φ) ((A.patch i).chart x)
            (Global.D D D (A.patch i).chart x u)) = F.π x u := by
      have eq := Balanced.projection_derivative A₀ idx (P.f ∘ F.u) sm maps fc.smooth
        hA.forward i x hx u
      refine (congrArg (Global.D B B φ.symm (φ (P.f z))) eq).trans ?_
      exact (GraphVolume.reverse_chart A₀ l (P.f z) (maps i x hx) _).trans
        (F.projection x u).symm
    apply (p z).tests (maps i x hx) (hA.forward l) (hA.inverse l) hs (e z) (F.π x (f x j))
    · rw [one i x hx j]
      exact read (f x j)
    · rw [two i x hx j]
      exact (read (Complex.I • f x j)).trans (map_smul (F.π x) _ _)


variable [T2Space T] [CompactSpace T] [SecondCountableTopology T]
    [IsManifold 𝓘(ℂ,D) 1 T] [BorelSpace T] [BorelSpace D] [BorelSpace B] [BorelSpace S]
    {Ω : Subfibrations.TwoForm (B × V) X}
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (Ωₜ : Subfibrations.TwoForm D T) (hΩₜ : Subfibrations.Hermitian (baseComplex D T) Ωₜ)
    (hn : 0 < Module.finrank ℂ D)
    (closed : ClosedPowerOn Ωₜ (Module.finrank ℂ D - 1))

local notation "basis₀" => unitaryFrame Ωₜ hΩₜ
local notation "CΩₜ" => Frame.sampled (fun x => RelativeJet.op ((J₀) x)) basis₀

include hf hg hn closed ind in
/-- The integrated criterion of Theorem 5.34. The degree volume is the top
exterior power of the given source metric. Both sets of integration
charts and all local Hamiltonian tests are constructed in the proof. -/
theorem anomaly_of_power
    {m : FiberComoment B V P.f} (ρ : FiberAction c m)
    (law : m.HamiltonianLaw Ω) (par : m.Parallel H)
    (smooth : SmoothTwo Ω)
    (flat : F.IsFlat H₀) :
    F.IsHiggs θ₀ ↔ (∫ x, Frame.anomaly (CΩₜ) (F₀) x ∂wedgeVolume Ωₜ hΩₜ) = 0 := by
  let _ := realBaseSmooth B S
  have sm := P.smooth.comp F.smooth
  let _ : CompactSpace S := isCompact_univ_iff.mp
    ((Set.range_eq_univ.mpr F.surj) ▸ isCompact_range sm.continuous)
  obtain ⟨σ,_,_,L,hL,_⟩ := VolumeAtlas.exists_subordinate (X := S) (Module.finBasis ℝ B)
    (fun _ => True) (fun _ _ _ h => h) (fun x => ⟨Set.univ,isOpen_univ,Set.mem_univ x,trivial⟩)
  let U := fun j : Fin L.count => (P.f ∘ F.u) ⁻¹' (L.patch j).chart.source
  have ho := fun j => (L.patch j).chart.open_source.preimage sm.continuous
  let b := realReference D
  have hu := unitaryFrame_spec Ωₜ hΩₜ
  have hd := closedPower_of_plots hΩₜ hu b hn closed
  have hr := powerFrameCharts hΩₜ hu b hn hd
  have hR : ((baseMetric Ωₜ hΩₜ).atlas b (Module.finrank ℂ D)).Regular :=
    ⟨fun _ => contMDiffOn_chart,hr.smooth,hr.density⟩
  obtain ⟨A',a',idx,hA',fc',maps⟩ :=
    refine_balance hR hr U ho (fun x => L.covers (P.f (F.u x)))
  let p := parallelSource c hs basis₀ a' fc' hL hf hg e F
    (ρ.localParallel hs law par ind) idx (fun i _ hx => maps i hx)
  let _ := (baseMetric Ωₜ hΩₜ).locallyFinite b (Module.finrank ℂ D)
  rw [wedgeVolume_eq_metric hΩₜ, MetricTensor.volume_basis (baseMetric Ωₜ hΩₜ)
    (Module.finBasis ℝ D) _ b]
  have r := bundle_continuousData P H θ θbar hs (continuousForm_of_smooth smooth)
  have hc := F.continuous_conjugate_of_res (e := e)
    (fun x v w => (ind.restricts x v w).trans (fiberHermitian_im P g x v w).symm)
    basis₀ r (baseMetric Ωₜ hΩₜ) hu
  exact p.criterion (fields_harmonic d₀) hc flat

end NonlinearBKNMorphism.Subfibrations.ImmersedFamily
