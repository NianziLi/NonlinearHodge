import NonlinearBKNMorphism.Analysis.ChernLu.CotangentAction

/-!
# Relative Chern–Lu identities from a Hermitian metric and a splitting

The initial data in these results are holomorphic product charts with
their ordinary coordinate compatibility. The vertical metric is allowed
to vary in all directions of the total space. Both Chern forms, the Hom
connection and the tensor overlap laws are derived from these data.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.HomChart.Graph

open Complex Filter Bochner MeasureTheory _root_.NonlinearBKNMorphism.ChernLu.Normal
open scoped ContDiff Topology Manifold

set_option maxHeartbeats 300000

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) 1 M]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (Ω : Subfibrations.TwoForm E M) (hΩ : Subfibrations.Hermitian (baseComplex E M) Ω)
    (g : Graph E M V)

local notation "B" => unitaryFrame Ω hΩ
local notation "F" => Columns (Index E) V
local notation "center" => (fun p : M => chartAt E p p)
local notation "vol" => wedgeVolume Ω hΩ

private theorem tangent_unitary (p : M) (v w : Model E) :
    inner ℂ (tangent Ω hΩ p (center p) v) (tangent Ω hΩ p (center p) w) = inner ℂ v w := by
  have hx := (chartAt E p).map_source (mem_chart_source E p)
  rw [tangent,LocalMetric.gram _ _ _ hx]
  let A := rawMap Ω hΩ p (position Ω hΩ p p)
  change inner ℂ (A v) (A w) = _
  rw [← ContinuousLinearMap.adjoint_inner_right A]
  change inner ℂ v (rawMetric Ω hΩ p (position Ω hΩ p p) w) = _
  rw [rawMetric_center]
  rfl

def size (p : M) (a : F) : ℝ :=
  ∑ j, ((g.metric p).pair (g.u p (center p)) (a j) (a j)).re

theorem size_eq (p : M) (a : F) : g.size p a = ‖g.J Ω hΩ p (center p) a‖ ^ 2 := by
  let D := g.fiber p (g.u p (center p))
  let R := tangent Ω hΩ p (center p)
  let b : F := post D.toContinuousLinearMap a
  have he : g.J Ω hΩ p (center p) a = tensor R (.refl ℂ V) b := by
    apply ext
    intro v
    change eval (tensor R D a) v = _
    rw [eval_tensor,eval_tensor]
    exact (eval_post D.toContinuousLinearMap a (R.symm v)).symm
  rw [he, ← inner_self_eq_norm_sq (𝕜 := ℂ),
    isometry R (.refl ℂ V) (tangent_unitary Ω hΩ p) (fun _ _ => rfl),
    PiLp.inner_apply, RCLike.re_to_complex, re_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hx := (chartAt E p).map_source (mem_chart_source E p)
  unfold b
  rw [post_apply]
  exact congrArg Complex.re ((g.metric p).gram (g.opened p) _ (g.image p _ hx) (a j) (a j)).symm

def defect (p : M) : ℝ :=
  ∑ i, g.size p (pulledDefect (g.φ p) (g.Γ Ω hΩ p) (center p) (B p i))

def energy (p : M) : ℝ := g.size p (g.columns Ω hΩ p (center p))

def Horizontal (p : M) : Prop :=
  fderiv ℂ (g.φ p) (center p) = g.H p (g.u p (center p))

/-- Griffiths seminegativity, tested directly on the total-space
Chern connection of the vertical metric. -/
def Nonpositive : Prop :=
  ∀ p z, z ∈ g.domain p → ∀ r w, 0 ≤ Frame.signedPair (g.vert p) z r (I • r) w

theorem energy_eq (p : M) :
    g.energy Ω hΩ p = Schwarz.energy (g.component Ω hΩ) p := by
  rw [energy,g.size_eq Ω hΩ,PiLp.norm_sq_eq_of_L2]
  rfl

theorem horizontal (p : M) (h : ∀ j, g.component Ω hΩ p j = 0) : g.Horizontal p := by
  have he : g.columns Ω hΩ p (center p) = 0 := by
    apply (g.J Ω hΩ p (center p)).injective
    rw [map_zero]
    ext j
    exact h j
  apply ContinuousLinearMap.ext
  intro v
  apply sub_eq_zero.mp
  rw [← g.columns_apply Ω hΩ p (center p) v,he,map_zero,_root_.zero_apply]

omit [FiniteDimensional ℂ V] in
theorem extension (p : M) {x : E} (hx : x ∈ (chartAt E p).target) (v : E) :
    dbar (g.columns Ω hΩ p) x v = -pulledDefect (g.φ p) (g.Γ Ω hΩ p) x v :=
  dbar_columns ((g.hol p x hx).of_le (by simp))
    (fun j => (g.smooth_Γ Ω hΩ hx j).differentiableAt (by norm_num)) _ _

variable {g} (h : g.Compatible)

namespace Compatible

abbrev realization := g.frame Ω hΩ (h.norm Ω hΩ)

theorem defect_eq (p : M) : g.defect Ω hΩ p = (h.charts Ω hΩ).defectNorm p := by
  unfold defect
  simp_rw [g.size_eq Ω hΩ]
  rfl

/-- The pointwise identity when the pullback of the extension
representative vanishes along the graph. -/
theorem bochner (hz : ∀ p x, x ∈ (chartAt E p).target → ∀ v,
    pulledDefect (g.φ p) (g.Γ Ω hΩ p) x v = 0) (p : M) :
    Schwarz.laplacian (B) (g.energy Ω hΩ) p =
      2 * (h.realization Ω hΩ p).grad + (h.realization Ω hΩ p).base +
        (h.realization Ω hΩ p).target := by
  rw [show g.energy Ω hΩ = Schwarz.energy (g.component Ω hΩ) from
    funext (g.energy_eq Ω hΩ)]
  apply Frame.relative_bochner
  apply ((h.charts Ω hΩ).graphGauge p).gauge.holomorphic_of_zero
  intro i
  filter_upwards [in_target p] with x hx using hz p x hx _

variable [MeasurableSpace E] [BorelSpace E] [CompactSpace M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

theorem integrated :
    ((∫ p, g.defect Ω hΩ p ∂vol : ℝ) : ℂ) =
      ((∫ p, (h.realization Ω hΩ p).primeNorm ∂vol : ℝ) : ℂ) +
      (1/2 : ℂ) * ((∫ p, (h.realization Ω hΩ p).total ∂vol : ℝ) : ℂ) +
      ∫ p, inner ℂ (Frame.torsionOperator Ω hΩ (h.realization Ω hΩ) p)
        (g.alpha Ω hΩ p (center p)) ∂vol := by
  simp_rw [h.defect_eq Ω hΩ]
  exact Frame.integrated_chern Ω hΩ (h.charts Ω hΩ)

theorem gap (hd : Subfibrations.ClosedTwo Ω) {μ : ℝ} (hμ : 0 < μ)
    (hb : ∀ p, Frame.LowerBound (cotangent Ω hΩ p) μ) (hf : g.Nonpositive) :
    ((∫ p, (h.realization Ω hΩ p).primeNorm ∂vol) +
      (μ/2) * (∫ p, g.energy Ω hΩ p ∂vol) ≤ ∫ p, g.defect Ω hΩ p ∂vol) ∧
    ((∀ p z, z ∈ g.domain p → DifferentiableAt ℂ (g.H p) z) → ∀ p, g.Horizontal p) := by
  have he := Frame.gap_chern Ω hΩ (h.charts Ω hΩ) hd hμ
    (fun p => ⟨_,matrix Ω hΩ g (h.norm Ω hΩ) p,hb p⟩)
    (fun p => hf p _ (g.image p _ ((chartAt E p).map_source (mem_chart_source E p))))
  refine ⟨?_,?_⟩
  · simp_rw [h.defect_eq Ω hΩ, g.energy_eq Ω hΩ]
    exact he.1
  intro hh p
  apply g.horizontal Ω hΩ p
  apply he.2
  intro q j
  exact (hh q _ (g.image q _ ((chartAt E q).map_source (mem_chart_source E q)))).clm_apply
    (differentiableAt_const _)

end Compatible
end NonlinearBKNMorphism.ChernLu.HomChart.Graph

