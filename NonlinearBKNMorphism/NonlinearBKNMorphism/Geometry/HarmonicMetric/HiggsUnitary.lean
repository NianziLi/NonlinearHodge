import NonlinearBKNMorphism.Geometry.HarmonicMetric.GaugeHiggs
import NonlinearBKNMorphism.Geometry.HarmonicMetric.MovingCoefficients

/-!
# A unitary atlas carrying the nonlinear Higgs equations

Start with a complex atlas for the original Dolbeault splitting and its
integrable Higgs tensor. The adapted chart, the translation by the
section and the orthonormal frame are all constructed. The resulting
coordinates satisfy the three local equations required for harmonic
linearization, even though the centered total coordinates need not be
holomorphic in the base parameter.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

universe u v w z r
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z} {ι : Type r}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {u : SmoothSection B E P.f}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)



open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates

namespace MovingChart

variable (O : Centered.Operators P) (C : BaseCover (dolbeaultJ P O.D))
    (hC : C.toCover.Smooth) (i : X) (u : SmoothSection B E P.f)
    (hθ : (realHiggs P O.θ).Integrable C.toCover)

local notation "A" => C.adapted hC i
local notation "W" => (fun v p => C.higgsCoeff hC i O.θ p v)

include hθ in
theorem holomorphic {p : B × E} (hp : p ∈ (A).total.target) (v : B) :
    DifferentiableAt ℂ (W v) p :=
  ((C.holomorphic hC i hθ hp).clm_apply (contDiffAt_const (c := v))).differentiableAt two_ne_zero

include hθ in
theorem commute {p : B × E} (hp : p ∈ (A).total.target) (v w : B) :
    fderiv ℂ (W w) p (0,W v p) - fderiv ℂ (W v) p (0,W w p) = 0 := by
  have h (b : B) (a : E) : fderiv ℂ (fun z => W b (p.1,z)) p.2 a =
      fderiv ℂ (W b) p (0,a) := by
    have d := (hasFDerivAt_const (𝕜 := ℂ) p.1 p.2).prodMk (hasFDerivAt_id p.2)
    exact DFunLike.congr_fun (((holomorphic O C hC i hθ hp b).hasFDerivAt.comp p.2 d).fderiv) a
  rw [← h,← h]
  exact C.commute hC i hθ hp v w

include hθ in
/-- The three pseudocurvature components vanish on actual fiber
neighborhoods after any smooth change of complex frame. -/
theorem higgsAt (F : Gauge (base A u).target E)
    (s : S) (hs : s ∈ (base A u).source) :
    let M := centered A u F
    HiggsAt (M.horizontal O false) (M.data O).T (M.base s) := by
  let M := centered A u F
  let σ := (product A).localGraph u
  have h := M.target hs
  exact F.higgsAt σ (base A u).open_target (graph_smooth A u) (T := W) (A).total.open_target
    (fun _ hp => holomorphic O C hC i hθ hp) (fun _ hp => commute O C hC i hθ hp)
    (fun _ hp ht => horizontal_eq O C hC i u F hp ht)
    (fun _ hp ht => higgs_eq O C hC i u F hp ht)
    ((base A u).map_source hs) h.2

end MovingChart

/-- Unitarity and all the local Higgs identities hold on the same cover.
No section equation is used in the choice of coordinates. -/
theorem unitary_higgs (O : Centered.Operators P) (g : FiberwiseKahlerMetric P)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G] [FiniteDimensional ℂ G]
    (T : Cover (dolbeaultJ P O.D).endomorphism G) (hT : T.Smooth)
    (hθ : (realHiggs P O.θ).Integrable T) (u : SmoothSection B E P.f) :
    ∃ F : CenteredCover P u X, (∀ i, (F.chart i).Unitary g) ∧
      ∀ i s, s ∈ (F.chart i).base.source →
        HiggsAt ((F.chart i).horizontal O false) ((F.chart i).data O).T ((F.chart i).base s) := by
  let _ : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
  obtain ⟨C,hC⟩ := baseCover_exists T
  let a := C.adapted (hC hT)
  choose H hH using fun i => MovingChart.exists_unitary (a i) u g
  let F : CenteredCover P u X :=
    { chart := fun i => MovingChart.centered (a i) u (H i)
      cover := fun s => ⟨u.map s,MovingChart.base_mem (a _) u (C.mem _)⟩ }
  exact ⟨F,hH,fun i => MovingChart.higgsAt O C (hC hT) i u
    (hθ.changeCover C.toCover) (H i)⟩

end NonlinearBKNMorphism.HarmonicMetric
