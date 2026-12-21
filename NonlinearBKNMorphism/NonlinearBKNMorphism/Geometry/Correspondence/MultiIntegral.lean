import NonlinearBKNMorphism.Geometry.Correspondence.MultiAnomaly
import NonlinearBKNMorphism.Geometry.Correspondence.MultiContinuity
import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedIntegral
import NonlinearBKNMorphism.Geometry.Correspondence.PlotPowerAction

/-!
# Stokes and the two criteria for a multisection

A source chart is refined inside the inverse image of a base chart.
The differential used for the local comoment has arbitrary rank.
Only the balanced power on the source is used, and the base itself
need not be compact.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.HolomorphicLift
open MeasureTheory Graphs Graphs.Hamiltonian Bochner

open Coupling Sections
open scoped Manifold ContDiff Topology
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

open ImmersedFamily SmoothMorphism Transgression Coupling.Global

variable {D : Type d} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] {T : Type t} [TopologicalSpace T] [ChartedSpace D T]
    [FiniteDimensional ℝ D] [FiniteDimensional ℂ D]
    [MeasurableSpace T] [MeasurableSpace D]
    {μ : Measure T} {ν : Measure D} {A : VolumeAtlas μ ν}
    [IsManifold 𝓘(ℝ,D) ∞ T]
    {n : ℕ} (f : T → Module.Basis (Fin n) ℂ D)
    (a : Balanced A n) (fc : FrameCharts a f)
    (hf : ∀ x, (c x).Flat) (hg : ∀ x, (c x).Higgs)
    (e : (x : X) → Graphs.Hermitian.Model (fiberHermitian P g x) (firstDim P x))
    (F : HolomorphicLift (inducedJ P H) D T)

local notation "d₀" => auxiliaryFactors c hs e hf hg
local notation "θ₀" => realHiggs P θ
local notation "H₀" => shiftedHorizontal P H θ θbar hs
local notation "J₀" => F.jet θ₀ H₀ e
local notation "C₀" => Frame.sampled (fun x => RelativeJet.op ((J₀) x)) f
local notation "F₀" => (fun x => RelativeJet.tangent ((J₀) x))


/-- The real chart expression of the projection on the refined cover. -/
def parallelSource (p : ∀ y, LocalParallel c y)
    (idx : Fin A.count → S)
    (maps : ∀ i x, x ∈ (A.patch i).chart.source →
      P.f (F.u x) ∈ (chartAt B (idx i)).source) :
    F.SourcePotentials (fields d₀) f a := by
  let _ := realBaseSmooth B S
  have sm := P.smooth.comp F.smooth
  let φ := fun i => chartAt B (idx i)
  have forward (i) : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (φ i) (φ i).source :=
    contMDiffOn_chart
  have inverse (i) : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (φ i).symm (φ i).target :=
    contMDiffOn_chart_symm
  have regular (i) (y) (hy : y ∈ (A.patch i).chart.target) :
      ContDiffAt ℝ 2 (F.localMap (A := A) i (φ i)) y := by
    have h := (forward i).comp (sm.comp_contMDiffOn (fc.smooth i))
      (fun z hz => maps i _ ((A.patch i).chart.map_target hz))
    exact ((contMDiffOn_iff_contDiffOn.mp h).contDiffAt
      ((A.patch i).chart.open_target.mem_nhds hy)).of_le (by simp)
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
    c := fun i => φ i
    h := fun i => inChart c (φ i)
    projection := regular
    smooth := ?_
    tests := ?_ }
  · intro i y hy
    have hm : Set.MapsTo (F.u ∘ (A.patch i).chart.symm) (A.patch i).chart.target
        (P.f ⁻¹' (φ i).source) :=
      fun _ ht => maps i _ ((A.patch i).chart.map_target ht)
    have h := (inChart_regular (forward i) (inverse i) p).comp
      ((F.smooth.comp_contMDiffOn (fc.smooth i)).of_le (by simp)) hm
    exact (contMDiffOn_iff_contDiffOn.mp h).contDiffAt
      ((A.patch i).chart.open_target.mem_nhds hy)
  · intro i x hx j
    let z := F.u x

    let χ := (A.patch i).chart
    have hz := maps i x hx
    have df := ((forward i).contMDiffAt ((φ i).open_source.mem_nhds hz)).mdifferentiableAt
      (by simp)
    have di := ((inverse i).contMDiffAt ((φ i).open_target.mem_nhds
      ((φ i).map_source hz))).mdifferentiableAt (by simp)
    have read (v : D) :
        Global.D B B (φ i).symm (φ i (P.f z))
          (fderiv ℝ (F.localMap (A := A) i (φ i)) (χ x) (Global.D D D χ x v)) = F.π x v := by
      have hl : (φ i).symm ∘ (φ i) =ᶠ[𝓝 (P.f z)] id :=
        ((φ i).open_source.eventually_mem hz).mono fun _ ht => (φ i).left_inv ht
      have hi := hl.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B))
      rw [mfderiv_comp _ di df, mfderiv_id] at hi
      have he : F.localMap (A := A) i (φ i) ∘ χ =ᶠ[𝓝 x] (φ i) ∘ (P.f ∘ F.u) := by
        filter_upwards [χ.open_source.mem_nhds hx] with y hy
        simp only [localMap, Function.comp_apply, show (A.patch i).chart.symm (χ y) = y from
          χ.left_inv hy]
      have h := he.mfderiv_eq (I := 𝓘(ℝ,D)) (I' := 𝓘(ℝ,B))
      have dr := (regular i _ (χ.map_source hx)).differentiableAt (by decide)
      rw [mfderiv_comp x (mdifferentiableAt_iff_differentiableAt.mpr dr) (A.chart_diff i x hx),
        mfderiv_eq_fderiv, mfderiv_comp x df (sm.mdifferentiable (by decide) x)] at h
      have h₀ : fderiv ℝ (F.localMap (A := A) i (φ i)) (χ x) (Global.D D D χ x v) =
          Global.D B B (φ i) (P.f z) (F.π x v) := by
        rw [F.projection]
        exact DFunLike.congr_fun h v
      rw [h₀]
      exact DFunLike.congr_fun hi (F.π x v)
    apply (p z).tests hz (forward i) (inverse i) hs (e z) (F.π x (f x j))
    · rw [one i x hx j]
      exact read (f x j)
    · rw [two i x hx j]
      exact (read (Complex.I • f x j)).trans (map_smul (F.π x) _ _)

variable [T2Space T] [CompactSpace T] [SecondCountableTopology T]
    [IsManifold 𝓘(ℂ,D) 1 T] [BorelSpace T] [BorelSpace D]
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

  let U := fun j : S => (P.f ∘ F.u) ⁻¹' (chartAt B j).source
  have ho := fun j => (chartAt B j).open_source.preimage sm.continuous
  let b := realReference D
  have hu := unitaryFrame_spec Ωₜ hΩₜ
  have hd := closedPower_of_plots hΩₜ hu b hn closed
  have hr := powerFrameCharts hΩₜ hu b hn hd
  have hR : ((baseMetric Ωₜ hΩₜ).atlas b (Module.finrank ℂ D)).Regular :=
    ⟨fun _ => contMDiffOn_chart,hr.smooth,hr.density⟩
  obtain ⟨A',a',idx,hA',fc',maps⟩ :=
    refine_balance hR hr U ho (fun x => ⟨P.f (F.u x),mem_chart_source B _⟩)
  let p := parallelSource c hs basis₀ a' fc' hf hg e F
    (ρ.localParallel hs law par ind) idx (fun i _ hx => maps i hx)
  let _ := (baseMetric Ωₜ hΩₜ).locallyFinite b (Module.finrank ℂ D)
  rw [wedgeVolume_eq_metric hΩₜ, MetricTensor.volume_basis (baseMetric Ωₜ hΩₜ)
    (Module.finBasis ℝ D) _ b]
  have r := bundle_continuousData P H θ θbar hs (continuousForm_of_smooth smooth)
  have hc := F.continuous_conjugate_of_res (e := e)
    (fun x v w => (ind.restricts x v w).trans (fiberHermitian_im P g x v w).symm)
    basis₀ r (baseMetric Ωₜ hΩₜ) hu

  refine iff_of_true (p.flat_to_higgs (fields_harmonic d₀) hc flat) ?_
  rw [F.anomaly_zero (θ := θ₀) (H := H₀) (e := e) basis₀]
  simp

end NonlinearBKNMorphism.Subfibrations.HolomorphicLift
