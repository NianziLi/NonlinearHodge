import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedExterior
import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedContinuity
import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedAction
import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedMeasure
import NonlinearBKNMorphism.Geometry.Correspondence.PlotPowerAction

/-!
# A single closed correction for immersed submersions

The correction is obtained on the ambient bundle before any immersed
family is chosen. Its pullback enters the degree, whereas the Stokes
argument uses the volume constructed from the base and immersed fibers.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.ImmersedFamily
open MeasureTheory Graphs Graphs.Hamiltonian Bochner
open Coupling Sections SmoothMorphism Transgression Coupling.Global
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z t

variable {B V R : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedSpace ℂ R]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {E ι : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]

local instance realBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance realDimension : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

variable (c : (x : X) → Presentation g H θ θbar x R (L x) (E x) (ι x))
    (hs : SmoothConjugateField P θbar)
    {Ω : Subfibrations.TwoForm (B × V) X}
    {ζ : Subfibrations.TwoForm B S} (corr : Corrected c Ω ζ)
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (hf : ∀ x, (c x).Flat) (hg : ∀ x, (c x).Higgs)
    (ho : SmoothTwo Ω) (hc : ClosedTwo Ω)
    {m : FiberComoment B V P.f} (ρ : CurvatureAction c m)
    (law : m.HamiltonianLaw Ω) (par : m.Parallel H)

local notation "θ₀" => realHiggs P θ
local notation "H₀" => shiftedHorizontal P H θ θbar hs
local notation "d₀" => factors c hs Ω ζ corr (verticalModel g) ind hf hg

section Family

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × W) T]
    [IsManifold 𝓘(ℝ,B × W) ∞ T] [T2Space T] [CompactSpace T]
    (F : ImmersedFamily (inducedJ P H) (B × W) T)

include corr ind hf hg ho hc ρ law par in
/-- Here the atlas and the comoment tests are required only on the
base and ambient bundle, respectively. -/
theorem flat_to_higgs_of_balance [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S]
    {σ : Measure S} {τ : Measure B} [τ.IsAddHaarMeasure] {A : VolumeAtlas σ τ}
    {a : ℕ} {G : Balanced A a} {b : S → Module.Basis (Fin a) ℂ B}
    (fc : FrameCharts G b)
    (reg : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (A.patch i).chart (A.patch i).chart.source)
    (flat : F.IsFlat H₀) : F.IsHiggs θ₀ := by
  let _ := (Module.Finite.trans (R := ℝ) ℂ W : FiniteDimensional ℝ W)
  let _ := borel T
  let _ : BorelSpace T := ⟨rfl⟩
  let _ := borel (B × W)
  let _ : BorelSpace (B × W) := ⟨rfl⟩
  have hA : A.Regular := ⟨reg, fc.smooth, fc.density⟩
  obtain ⟨μ,U,k,⟨C⟩⟩ := F.adapted_of_induces b ho hc fc reg
    (Module.finBasis ℝ (B × W)).addHaar ind
  exact flat_to_higgs_of_action c hs b hA corr ind hf hg (verticalModel g) F C ho hc
    ρ.toFiberAction law par flat

include corr ind hf hg ho hc ρ law par in
/-- The base volume and all horizontal Stokes data are obtained from
the original Hermitian form with closed penultimate power. -/
theorem flat_to_higgs_of_power [CompactSpace S] (ωS : Subfibrations.TwoForm B S)
    (hS : Subfibrations.Hermitian (baseComplex B S) ωS)
    (hn : 0 < Module.finrank ℂ B)
    (hd : ClosedPowerOn ωS (Module.finrank ℂ B - 1))
    (flat : F.IsFlat H₀) : F.IsHiggs θ₀ := by
  let _ := borel S
  let _ : BorelSpace S := ⟨rfl⟩
  let _ := borel B
  let _ : BorelSpace B := ⟨rfl⟩
  have hu := unitaryFrame_spec ωS hS
  have h := closedPower_of_plots hS hu (realReference B) hn hd
  have fc := powerFrameCharts hS hu (realReference B) hn h
  exact flat_to_higgs_of_balance c hs corr ind hf hg ho hc ρ law par F fc
    (fun _ => contMDiffOn_chart) flat

local notation "J₀" => F.jet θ₀ H₀ (verticalModel g)
local notation "N₀" => fun (n : ℕ) (f : T → Module.Basis (Fin n) ℂ (B × W)) =>
  Frame.normal (Frame.sampled (fun x => RelativeJet.op ((J₀) x)) f)
    (fun x => RelativeJet.tangent ((J₀) x))

include corr ind hf hg ho hc ρ law par in
/-- The volume used in the combined degree is independent of the
volume used for horizontal integration by parts. -/
theorem correspondence_of_power [CompactSpace S] (ωS : Subfibrations.TwoForm B S)
    (hS : Subfibrations.Hermitian (baseComplex B S) ωS)
    (hn : 0 < Module.finrank ℂ B)
    (hd : ClosedPowerOn ωS (Module.finrank ℂ B - 1))
    [MeasurableSpace T] [OpensMeasurableSpace T]
    (μ : Measure T) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {n : ℕ} (f : T → Module.Basis (Fin n) ℂ (B × W)) (hdim : 0 < n)
    (hp : Continuous (Frame.prime ((N₀) n f)))
    (hq : Continuous (Frame.doublePrime ((N₀) n f))) :
    let δ := F.degree f μ θ₀ H₀ (verticalModel g)
      (fun y => bilinear (Global.val Ω y)) (fun s => bilinear (Global.val ζ s))
    (F.IsFlat H₀ → δ = 0 ∧ F.IsHiggs θ₀) ∧
    (F.IsHiggs θ₀ → 0 ≤ δ ∧ (F.IsFlat H₀ ↔ δ = 0)) := by
  have h := F.degree_criterion d₀ f μ hdim hp hq
  exact ⟨fun flat => ⟨h.2.1 flat,
    flat_to_higgs_of_power c hs corr ind hf hg ho hc ρ law par F ωS hS hn hd flat⟩, h.2.2⟩

section HermitianSource

variable [SecondCountableTopology T] [IsManifold 𝓘(ℂ,B × W) 1 T]
    [MeasurableSpace (B × W)] [BorelSpace (B × W)] [MeasurableSpace T] [BorelSpace T]
    (ωT : Subfibrations.TwoForm (B × W) T)
    (hT : Subfibrations.Hermitian (baseComplex (B × W) T) ωT)

include corr ind hf hg ho hc ρ law par in
/-- No continuity, unitary frame or volume is chosen as extra data. -/
theorem exterior_correspondence [CompactSpace S] (ωS : Subfibrations.TwoForm B S)
    (hS : Subfibrations.Hermitian (baseComplex B S) ωS)
    (hn : 0 < Module.finrank ℂ B)
    (hd : ClosedPowerOn ωS (Module.finrank ℂ B - 1)) :
    let δ := F.exteriorDegree θ₀ H₀ (verticalModel g) Ω ζ ωT hT
    (F.IsFlat H₀ → δ = 0 ∧ F.IsHiggs θ₀) ∧
    (F.IsHiggs θ₀ → 0 ≤ δ ∧ (F.IsFlat H₀ ↔ δ = 0)) := by
  let _ := (Module.Finite.trans (R := ℝ) ℂ W : FiniteDimensional ℝ W)
  let n := Module.finrank ℂ (B × W)
  have hdT : 0 < n := by
    unfold n
    rw [Module.finrank_prod]
    exact Nat.add_pos_left hn _
  let f := unitaryFrame ωT hT
  have hu := unitaryFrame_spec ωT hT
  let G := baseMetric ωT hT
  let r := bundle_continuousData P H θ θbar hs (continuousForm_of_smooth ho)
  have h := F.continuous_energies d₀ f r G hu
  let b := Module.finBasis ℝ (B × W)
  let _ := G.locallyFinite b n
  let _ := G.openPos b n
  dsimp only
  rw [F.exteriorDegree_eq θ₀ H₀ (verticalModel g) Ω ζ ωT hT hdT f hu, wedgeVolume_eq_metric hT]
  exact correspondence_of_power c hs corr ind hf hg ho hc ρ law par F ωS hS hn hd
    (G.volume b n) f hdT h.1 h.2

end HermitianSource

end Family

/-- Both conclusions of Theorem 1.11, simultaneously for all compact
immersed submersions and every Hermitian form on their sources. The
same correction on the base is used for all relative dimensions. -/
def AllImmersed (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
    (θ : AlmostHiggsField P) (hs : SmoothConjugateField P θbar)
    (Ω : Subfibrations.TwoForm (B × V) X) (ζ : Subfibrations.TwoForm B S) : Prop :=
  ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × W) T] [IsManifold 𝓘(ℂ,B × W) 1 T]
    [T2Space T] [SecondCountableTopology T] [CompactSpace T]
    [MeasurableSpace (B × W)] [BorelSpace (B × W)] [MeasurableSpace T] [BorelSpace T]
    (F : ImmersedFamily (inducedJ P H) (B × W) T)
    (ωT : Subfibrations.TwoForm (B × W) T)
    (hT : Subfibrations.Hermitian (baseComplex (B × W) T) ωT),
    let δ := F.exteriorDegree (realHiggs P θ) (shiftedHorizontal P H θ θbar hs)
      (verticalModel g) Ω ζ ωT hT
    let K := shiftedHorizontal P H θ θbar hs
    (F.IsFlat K → δ = 0 ∧ F.IsHiggs (realHiggs P θ)) ∧
    (F.IsHiggs (realHiggs P θ) → 0 ≤ δ ∧ (F.IsFlat K ↔ δ = 0))

variable [CompactSpace S] [ConnectedSpace Y]
    (ωS : Subfibrations.TwoForm B S) (hS : Subfibrations.Hermitian (baseComplex B S) ωS)
    (hn : 0 < Module.finrank ℂ B) (hd : ClosedPowerOn ωS (Module.finrank ℂ B - 1))

include ind hf hg ho hc ρ law par hS hn hd in
/-- The unique correction of Corollary 4.6 works for every immersed
family in the submersion case of Theorem 1.11. -/
theorem immersed_of_action :
    ∃! η : Subfibrations.TwoForm B S, SmoothTwo η ∧ ClosedTwo η ∧ Corrected c Ω η ∧
      AllImmersed g H θ hs Ω η := by
  have orth : ∀ x a v, Global.D (B × V) B P.f x v = 0 →
      Global.val Ω x ![H.lift x a,v] = 0 := fun x a v hv => ind.orthogonal x a ⟨v,hv⟩
  obtain ⟨η,⟨hη,cl,corrected⟩,uniq⟩ :=
    bundle_minimal_closed ρ.represents law par ho hc orth
  refine ⟨η,⟨hη,cl,corrected,?_⟩,fun ξ hξ => uniq ξ ⟨hξ.1,hξ.2.1,hξ.2.2.1⟩⟩
  intro W _ _ _ _ _ T _ _ _ _ _ _ _ _ _ _ F ωT hT
  let _ := Graphs.realBaseSmooth (B × W) T
  exact exterior_correspondence c hs corrected ind hf hg ho hc ρ law par F ωT hT ωS hS hn hd


include ind hf hg ho hc ρ law par hS hn hd in
/-- Corollary 4.19 and the immersed submersion criterion have exactly
the same closed base correction. -/
theorem sections_and_immersed_of_action
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    (A : AlmostConnection P) (D : QuotientDbar P)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D) :
    ∃! η : Subfibrations.TwoForm B S, SmoothTwo η ∧ ClosedTwo η ∧ Corrected c Ω η ∧
      AllImmersed g H θ hs Ω η ∧
      ∀ u : SmoothSection B V P.f, Sections.IsFlat u (totalConnection P H θ θbar hs) ↔
        IsHiggsSection P u D θ ∧ Bochner.wedgeDegree ωS hS
          (sectionForm u (fun x => bilinear (Global.val Ω x)) -
            (fun s a b => Global.val η s ![a,b])) = 0 := by
  obtain ⟨η,⟨hη,cl,corrected,himm⟩,uniq⟩ :=
    immersed_of_action c hs ind hf hg ho hc ρ law par ωS hS hn hd
  refine ⟨η,⟨hη,cl,corrected,himm,?_⟩,
    fun ξ hξ => uniq ξ ⟨hξ.1,hξ.2.1,hξ.2.2.1,hξ.2.2.2.1⟩⟩
  obtain ⟨ζ,⟨hζ,clζ,cζ,hsec⟩,_⟩ := plot_power_section_of_action g H Ω ωS hS hn hd
    c hs ρ law par ind hf hg ho hc A D hA hD
  have orth : ∀ x a v, Global.D (B × V) B P.f x v = 0 →
      Global.val Ω x ![H.lift x a,v] = 0 := fun x a v hv => ind.orthogonal x a ⟨v,hv⟩
  have eq : η = ζ := (bundle_minimal_closed ρ.represents law par ho hc orth).unique
    ⟨hη,cl,corrected⟩ ⟨hζ,clζ,cζ⟩
  rw [eq]
  exact hsec

end NonlinearBKNMorphism.Subfibrations.ImmersedFamily
