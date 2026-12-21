import NonlinearBKNMorphism.Analysis.Vanishing.VectorGraphEnergy
import NonlinearBKNMorphism.Analysis.Vanishing.VectorMetricAtlas

/-!
# The nonlinear identity on a holomorphic Hermitian vector bundle

The squared lengths are evaluated on the vertical differentials of
the actual graph. The potential term is evaluated on horizontal lifts.
These give the nonlinear integral identity and its specialization with
the original fiber metric, including the empty sums in dimension zero.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector.MetricFrame

open Filter Topology Complex Bochner Coupling.Global MeasureTheory
open scoped ContDiff Manifold

variable {E W S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [TopologicalSpace S]
    {V : S → Type*} [∀ s, NormedAddCommGroup (V s)] [∀ s, InnerProductSpace ℂ (V s)]
    [ChartedSpace E S] [FiniteDimensional ℂ W] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) 1 S]
    (F : ∀ p : S, MetricFrame W V (chartAt E p)) (u : ∀ s, V s)
    (Ω : Subfibrations.TwoForm E S) (hΩ : Subfibrations.Hermitian (baseComplex E S) Ω)

local instance specialSmooth : IsManifold 𝓘(ℝ,E) ∞ S := Graphs.realBaseSmooth E S

local notation "R" => canonical F
local notation "ctr" => (fun p : S => chartAt E p p)
local notation "fr" => unitaryFrame Ω hΩ
local notation "pt" => (fun p : S => (ctr p,coeff (F p) u (ctr p)))
local notation "N" => Module.finrank ℂ E

def graphPrimeSq (p : S) : ℝ :=
  ∑ j, (F p).lengthSq (pt p) ((F p).graphPrime ((F p).coeff u) (ctr p) (fr p j))

def graphBarSq (p : S) : ℝ :=
  ∑ j, (F p).lengthSq (pt p) ((F p).graphBar ((F p).coeff u) (ctr p) (fr p j))

def horizontalTrace (p : S) : ℝ :=
  ∑ j, (F p).omega (pt p) ![(F p).lift (pt p) (fr p j),(F p).lift (pt p) (I • fr p j)]

theorem horizontal_eq (p : S) :
    horizontalTrace F u Ω hΩ p = curvaturePair R u Ω hΩ p :=
  (F p).horizontal_trace (p := pt p) ((chartAt E p).map_source (mem_chart_source E p)) (fr p)

variable (hu : Regular F u)

include hu in
theorem graph_pair (p : S) :
    graphPrimeSq F u Ω hΩ p = 2 * primeSq R u Ω hΩ p ∧
    graphBarSq F u Ω hΩ p = 2 * barSq R u Ω hΩ p := by
  have hp := (chartAt E p).map_source (mem_chart_source E p)
  have hd := (hu p _ hp).differentiableAt (by simp)
  simp only [graphPrimeSq,graphBarSq,primeSq,barSq,Finset.mul_sum]
  exact ⟨Finset.sum_congr rfl (fun j _ => ((F p).graph_energies hp hd (fr p j)).1),
    Finset.sum_congr rfl (fun j _ => ((F p).graph_energies hp hd (fr p j)).2)⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [CompactSpace S] [T2Space S]
    (h : Compatible F)

local notation "vol" => wedgeVolume Ω hΩ

include hu h in
theorem specialization :
    (∫ p, graphPrimeSq F u Ω hΩ p ∂vol) - (∫ p, graphBarSq F u Ω hΩ p ∂vol) +
      (∫ p, horizontalTrace F u Ω hΩ p ∂vol) =
        N * twoDegree Ω hΩ (pulledPotential R u) ∧
    (∫ p, primeSq R u Ω hΩ p ∂vol) - (∫ p, barSq R u Ω hΩ p ∂vol) =
      ((N : ℝ)/2) * twoDegree Ω hΩ (pulledPotential R u) -
        (1/2 : ℝ) * (∫ p, curvaturePair R u Ω hΩ p ∂vol) := by
  obtain ⟨h₁,h₂⟩ := bkn F u Ω hΩ h hu
  rw [h₂] at h₁
  have hr := congrArg Complex.re h₁
  simp at hr
  simp_rw [fun p => (graph_pair F u Ω hΩ hu p).1,
    fun p => (graph_pair F u Ω hΩ hu p).2,horizontal_eq,integral_const_mul]
  constructor <;> linarith

end NonlinearBKNMorphism.Vanishing.Vector.MetricFrame
