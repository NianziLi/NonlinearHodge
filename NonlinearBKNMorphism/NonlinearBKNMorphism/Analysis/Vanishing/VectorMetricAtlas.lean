import NonlinearBKNMorphism.Analysis.Vanishing.VectorGram
import NonlinearBKNMorphism.Analysis.Vanishing.VectorBKN

/-!
# Linear BKN in the original local trivializations

The input consists of local frames, smooth inner products on their
constant columns, and complex differentiability of their actual changes
of coordinates. The unitary gauges and the Chern forms are constructed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector

open Filter Topology Complex Bochner Coupling.Global MeasureTheory
open scoped ContDiff Manifold

variable {E W S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [TopologicalSpace S]
    {V : S → Type*} [∀ s, NormedAddCommGroup (V s)] [∀ s, InnerProductSpace ℂ (V s)]
    [ChartedSpace E S] [FiniteDimensional ℂ W] [FiniteDimensional ℂ E]

namespace MetricFrame

local notation "c" => chartAt E
local notation "N" => Module.finrank ℂ E
local notation "ctr" => (fun p : S => chartAt E p p)

variable (F : ∀ p : S, MetricFrame W V (chartAt E p)) (u : ∀ s, V s)

private def identify {s t : S} (h : s = t) : V s ≃ₗ[ℂ] V t :=
  h ▸ LinearEquiv.refl ℂ (V s)

omit [TopologicalSpace S] in
private theorem identify_apply {s t : S} (h : s = t) :
    identify (V := V) h (u s) = u t := by
  subst t
  rfl

open scoped Classical in
/-- Change of fiber coordinates from chart p to chart q. -/
def transition (p q : S) (x : E) : W ≃L[ℂ] W :=
  if h : (c p).symm x ∈ (c q).source then
    (((F p).frame x).trans ((identify ((c q).left_inv h).symm).trans
      ((F q).frame (transfer E p q x)).symm)).toContinuousLinearEquiv
  else ContinuousLinearEquiv.refl ℂ W

omit [FiniteDimensional ℂ E] in
theorem transition_apply {p q : S} {x : E} (h : (c p).symm x ∈ (c q).source) :
    (F q).coeff u (transfer E p q x) = transition F p q x ((F p).coeff u x) := by
  rw [transition,dite_eq_left h]
  change (F q).coeff u _ = ((F q).frame (transfer E p q x)).symm
    (identify (V := V) ((c q).left_inv h).symm ((F p).frame x ((F p).coeff u x)))
  rw [coeff,coeff,LinearEquiv.apply_symm_apply,identify_apply]
  rfl

/-- Ordinary holomorphic transition condition in local coordinates. -/
def Compatible : Prop :=
  ∀ p q : S, DifferentiableOn ℂ (Metric.matrix (transition F p q))
    ((c p).target ∩ (c p).symm ⁻¹' (c q).source)

def Regular : Prop := ∀ p y, y ∈ (c p).target → ContDiffAt ℝ ∞ ((F p).coeff u) y

def Holomorphic : Prop := ∀ p : S, DifferentiableOn ℂ ((F p).coeff u) (c p).target

local instance atlasComplete : CompleteSpace W := FiniteDimensional.completeSpace ℂ W

theorem Holomorphic.regular (h : Holomorphic F u) : Regular F u := by
  intro p y hy
  exact ((NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_contDiffOn_complex
    (c p).open_target (h p)).contDiffAt ((c p).open_target.mem_nhds hy)).restrict_scalars ℝ

/-- The trace in the integral identities uses the Hermitian form Ω.
The spare basis in the Chern frame may thus be fixed once and for all. -/
def canonical (p : S) : ChernFrame W V (N) (chartAt E p) :=
  (F p).toChern (fun _ => Module.finBasis ℂ E) (fun _ _ _ => continuousAt_const)

theorem Compatible.chern (h : Compatible F) : HolomorphicFrames (canonical F) := by
  refine ⟨fun p y hy => Metric.real_smooth _ ((F p).matrix_regular y hy),
    fun p y hy => Metric.smooth _ ((F p).matrix_regular y hy), ?_⟩
  intro p q hp
  refine ⟨transition F p q, ?_⟩
  have ho := (c p).isOpen_inter_preimage_symm (c q).open_source
  have hx : ctr p ∈ (c p).target ∩ (c p).symm ⁻¹' (c q).source := by
    refine ⟨(c p).map_source (mem_chart_source E p), ?_⟩
    simpa only [Set.mem_preimage,(c p).left_inv (mem_chart_source E p)] using hp
  filter_upwards [ho.mem_nhds hx] with y hy using
    ⟨(h p q).differentiableAt (ho.mem_nhds hy), fun a => transition_apply F a hy.2⟩

variable [IsManifold 𝓘(ℂ,E) 1 S]
    (Ω : Subfibrations.TwoForm E S) (hΩ : Subfibrations.Hermitian (baseComplex E S) Ω)
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [CompactSpace S] [T2Space S]

local instance atlasSmooth : IsManifold 𝓘(ℝ,E) ∞ S := Graphs.realBaseSmooth E S

local notation "R" => canonical F
local notation "vol" => wedgeVolume Ω hΩ

/-- Linear BKN and the torsion integral from smooth metric coefficients
and the holomorphic transitions of the original bundle. -/
theorem bkn (h : Compatible F) (hu : Regular F u) :
    ((∫ p, barSq R u Ω hΩ p ∂vol : ℝ) : ℂ) =
      ((∫ p, primeSq R u Ω hΩ p ∂vol : ℝ) : ℂ) +
      (1/2 : ℂ) * ((∫ p, curvaturePair R u Ω hΩ p ∂vol : ℝ) : ℂ) +
      (∫ p, inner ℂ (gradedTorsion R u Ω hΩ p) ((R p).unitary u (ctr p)) ∂vol) ∧
    (∫ p, inner ℂ (gradedTorsion R u Ω hΩ p) ((R p).unitary u (ctr p)) ∂vol) =
      -((N : ℂ)/2) * (twoDegree Ω hΩ (pulledPotential R u) : ℂ) :=
  section_bkn R u Ω hΩ (Compatible.chern F h) hu

end MetricFrame

end NonlinearBKNMorphism.Vanishing.Vector
