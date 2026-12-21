import NonlinearBKNMorphism.Analysis.ChernLu.GraphFormula
import NonlinearBKNMorphism.Geometry.HolomorphicConnections.RelativeHolomorphicityAndCurvature

/-!
# Alternation and the (1,1) curvature

In a holomorphic product chart the canonical Dolbeault lift has zero
vertical coefficient. The (1,1) curvature is computed by the projected
bracket of Lemma 2.15. For relatively holomorphic splittings the vertical
antiholomorphic part of the graph derivative makes no contribution.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.HomChart.Graph

open Complex Filter Bochner NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections
open NzLean.ComplexGeometry.Lemma215
open _root_.NonlinearBKNMorphism.ChernLu.Normal
open scoped ContDiff Topology Manifold

set_option maxHeartbeats 400000

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (g : Graph E M V)

/-- The pure horizontal lift in the split complexification, with the
actual projection to its vertical complement. -/
def piece (p : M) : Piece (g.domain p) where
  n z := (LinearMap.id.prod (g.H p z).toLinearMap).prod 0
  d _ := canonicalDolbeault (LinearMap.fst ℂ E V)
  right _ _ _ := Prod.ext rfl (map_zero (conjMap (LinearMap.fst ℂ E V)))
  smoothN := by
    intro z hz v
    let L := (ContinuousLinearMap.apply ℂ V v).restrictScalars ℝ
    exact ⟨contDiffAt_const.prodMk (L.contDiff.contDiffAt.comp z (g.smooth p z hz)),contDiffAt_const⟩
  smoothD _ _ _ := contDiffAt_const
  form z := (ContinuousLinearMap.snd ℝ E V) -
    ((g.H p z).restrictScalars ℝ).comp (ContinuousLinearMap.fst ℝ E V)
  realForm := by
    intro z _ a
    change a.2 - g.H p z a.1 = a.2 - g.H p z a.1 - 0
    rw [sub_zero]
  smoothForm := by
    intro z hz
    have hh := (ContinuousLinearMap.restrictScalarsL ℂ E V ℝ ℝ).contDiff.contDiffAt.comp z
      (g.smooth p z hz)
    exact contDiffAt_const.sub (hh.clm_comp contDiffAt_const)

theorem mixed_chart (p : M) {z : E × V} (hz : z ∈ g.domain p) (v w : E) :
    chartForm (g.piece p) hz v (toConj w) =
      -LocalDolbeault.dbar (fun y => g.H p y v) z (w,0) := by
  rw [chart_formula,localValue]
  have he : dfun (g.piece p).d (toConj w) = fun _ => (0 : V) := rfl
  have hd : delta (g.piece p).d z (toConj w) = 0 := rfl
  rw [he,hd]
  have h0 : (0,0) = (0 : E × V) := rfl
  rw [h0,map_zero]
  have hc : fderiv ℝ (fun _ => (0 : V)) z = 0 := (hasFDerivAt_const (0 : V) z).fderiv
  simp only [dz,LocalDolbeault.dbar,LocalDolbeault.antiPart_apply,hc,
    _root_.neg_apply,neg_zero,_root_.zero_apply, smul_zero, add_zero, sub_zero, zero_sub]
  rfl

theorem mixed_pull (p : M) {z : E × V} (hz : z ∈ g.domain p)
    (h : RelativeAt (g.piece p).n z) (v w : E) (a : V) :
    chartForm (g.piece p) hz v (toConj w) = -dbar (fun y => g.H p y v) z (w,a) := by
  rw [g.mixed_chart p hz]
  have h₀ : LocalDolbeault.dbar (fun y => g.H p y v) z (0,a) = 0 := h v a
  have h₁ : (w,a) = (w,(0 : V)) + ((0 : E),a) := by simp
  have h₂ := congrArg (LocalDolbeault.dbar (fun y => g.H p y v) z) h₁
  rw [map_add,h₀,add_zero] at h₂
  rw [← h₂,LocalDolbeault.dbar,LocalDolbeault.antiPart_apply,dbar]
  rw [← Complex.coe_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 M]
    (Ω : Subfibrations.TwoForm E M) (hΩ : Subfibrations.Hermitian (baseComplex E M) Ω)

local notation "B" => unitaryFrame Ω hΩ
local notation "center" => (fun p : M => chartAt E p p)
omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 M] in
private theorem here (p : M) : center p ∈ (chartAt E p).target :=
  (chartAt E p).map_source (mem_chart_source E p)

/-- Evaluation on a (1,0) argument followed by a (0,1) argument
introduces a minus sign in the alternation of η ⊗ β to η ∧ β. -/
theorem alternation (p : M) {x : E} (hx : x ∈ (chartAt E p).target)
    (h : RelativeAt (g.piece p).n (g.u p x)) (j : Index E) (w : E) :
    chartForm (g.piece p) (g.image p x hx) (B p j) (toConj w) =
      -(pulledDefect (g.φ p) (g.Γ Ω hΩ p) x w) j :=
  g.mixed_pull p (g.image p x hx) h _ _ (fderiv ℂ (g.φ p) x w)

/-- The full (1,1) coefficient norm, with the two indices in exterior order. -/
def mixedNorm (p : M) : ℝ :=
  ∑ j, ∑ i, let a := chartForm (g.piece p) (g.image p _ (here (E := E) p)) (B p j) (toConj (B p i))
            ((g.metric p).pair (g.u p (center p)) a a).re

theorem mixedNorm_eq (p : M) (h : RelativeAt (g.piece p).n (g.u p (center p))) :
    g.mixedNorm Ω hΩ p = g.defect Ω hΩ p := by
  unfold mixedNorm defect size
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hz := g.image p _ (here (E := E) p)
  obtain ⟨G,hG⟩ := (g.metric p).positive (g.u p (center p)) hz
  dsimp only
  rw [g.alternation Ω hΩ p (here (E := E) p) h, ← hG,← hG]
  simp only [map_neg,LinearMap.neg_apply,neg_neg]

end NonlinearBKNMorphism.ChernLu.HomChart.Graph
