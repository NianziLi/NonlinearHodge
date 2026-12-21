import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedCriterion
import NonlinearBKNMorphism.Geometry.Correspondence.VerticalHamiltonian
import NonlinearBKNMorphism.Geometry.Correspondence.AuxiliaryFactors

/-!
# Horizontal balance for immersions with a symplectic connection

The vertical projection supplies the relative volume. The auxiliary
curvature potential enters the pointwise Lie algebra calculation and
drops out on pairs with a vertical argument. For the exterior derivative
two vertical arguments suffice. This separates horizontal integration by
parts from the additional assumptions used to define corrected degrees.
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
    (hf : ∀ x, (c x).Flat) (hg : ∀ x, (c x).Higgs)
    (e : (x : X) → Graphs.Hermitian.Model (fiberHermitian P g x) (firstDim P x))
    (F : ImmersedFamily (inducedJ P H) D T)
    (C : GraphVolume.Adapted A g₀ (P.f ∘ F.u) k
      (fun i => plot (pullTwo D F.u (connectionTwo g H)) (A.patch i).chart.symm)
      (fun s => b s) (fun s j => Complex.I • b s j))
    (pres : PreservesFiberForm g H)

local notation "d₀" => auxiliaryFactors c hs e hf hg
local notation "B₀" => (fun x => b (P.f (F.u x)))
local notation "θ₀" => realHiggs P θ
local notation "H₀" => shiftedHorizontal P H θ θbar hs
local notation "J" => F.jet θ₀ H₀ e
local notation "N" => (fun x => RelativeJet.horizontal ((J) x))
local notation "ω" => connectionTwo g H
open scoped Topology

omit [IsScalarTower ℝ ℂ D] [FiniteDimensional ℝ D] [FiniteDimensional ℂ D] in
include pres in
theorem mixed_plot (i : Fin A.count) (y : D) (hy : y ∈ (A.patch i).chart.target)
    (u : D) (j l : Fin k) :
    extDeriv (plot (pullTwo D F.u ω) (A.patch i).chart.symm) y
      ![u,(C.e i j).val,(C.e i l).val] = 0 := by
  let _ := realBaseSmooth B S
  let p := (A.patch i).chart
  have hv (r : Fin k) : Global.D D B ((P.f ∘ F.u) ∘ p.symm) y (C.e i r).val = 0 := by
    have h := C.vertical F.projection_diff i (p.symm y) (p.map_target hy) r
    change Global.D D B (P.f ∘ F.u) (p.symm y)
      (Global.D D D p.symm (p (p.symm y)) (C.e i r).val) = 0 at h
    rw [p.right_inv hy] at h
    unfold Global.D
    rw [mfderiv_comp y (F.projection_diff _) (A.inverse_diff i y hy)]
    exact h
  have he : plot (pullTwo D F.u ω) p.symm =ᶠ[𝓝 y] plot ω (F.u ∘ p.symm) := by
    filter_upwards [p.open_target.mem_nhds hy] with t ht
    unfold plot Global.D
    rw [mfderiv_comp t (F.smooth.mdifferentiable (by decide) _) (A.inverse_diff i t ht)]
    rfl
  rw [he.extDeriv_eq]
  exact pres.mixed_closed (connectionTwo_induces g H) (connectionTwo_smooth g H)
    (F.u ∘ p.symm) p.target p.open_target (F.smooth.comp_contMDiffOn (C.smooth i))
    y hy u _ _ (hv j) (hv l)

omit [FiniteDimensional ℝ D] in
include c hf hg in
theorem mixed_orthogonal (i : Fin A.count) (x : T) (hx : x ∈ (A.patch i).chart.source)
    (r : B) (j : Fin k) :
    plot (pullTwo D F.u ω) (A.patch i).chart.symm ((A.patch i).chart x)
      ![Global.D D D (A.patch i).chart x ((N) x r), (C.e i j).val] = 0 := by
  let v := Global.D D D (A.patch i).chart.symm ((A.patch i).chart x) (C.e i j).val
  have hv : F.π x v = 0 := (F.projection x v).trans (C.vertical F.projection_diff i x hx j)
  rw [plot_eval, (A.patch i).chart.left_inv hx]
  refine (congrArg (fun u => Global.val (pullTwo D F.u ω) x ![u,v])
    (GraphVolume.reverse_chart A i x hx ((N) x r))).trans ?_
  have hz := F.orthogonal (Ω := auxiliaryTwo c) d₀ x r v hv
  rw [val_pull] at hz ⊢
  let w : verticalSpace B V P.f (F.u x) := ⟨F.du x v,(F.project x v).trans hv⟩
  exact (auxiliary_vertical c (F.u x) (F.du x ((N) x r)) w).symm.trans hz

def relativeBalance (c : (x : X) → Presentation g H θ θbar x R (L x) (E x) (ι x))
    (pres : PreservesFiberForm g H)
    (hf : ∀ x, (c x).Flat) (hg : ∀ x, (c x).Higgs) :
    HorizontalBalance (n := a) A B A₀.dim
      (fun x j => (N) x (b (P.f (F.u x)) j))
      (fun x j => (N) x (Complex.I • b (P.f (F.u x)) j)) := by
  have reg (i : Fin A.count) := regularity_plot
    (SmoothTwo.pull F.smooth (connectionTwo_smooth g H))
    (A.patch i).chart.open_target (C.smooth i)
  exact (C.ofMixed (N)
    (fun i y hy => ((reg i).1.contDiffAt ((A.patch i).chart.open_target.mem_nhds hy)).of_le
      (by simp)) (mixed_plot b F C pres) F.projection_diff
    (fun x r => (F.projection x _).symm.trans (((J) x).horizontal_proj r))
    (mixed_orthogonal c hs b hf hg e F C)).toBalance

def relativePotentials (p : ∀ y, LocalParallel c y) :
    F.Potentials d₀ B₀ (relativeBalance hs b e F C c pres hf hg) where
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

include hA hf hg e C pres in
theorem relative_flat_of_charts
    {m : FiberComoment B V P.f} (ρ : FiberAction c m)
    (law : RelativeLaw g m) (par : m.Parallel H)
    (flat : F.IsFlat H₀) : F.IsHiggs θ₀ :=
  (relativePotentials c hs b hA hf hg e F C pres
    (ρ.localParallel hs (law.canonical H) par (connectionTwo_induces g H))).flat_to_higgs flat

end NonlinearBKNMorphism.Subfibrations.ImmersedFamily
