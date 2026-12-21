import NonlinearBKNMorphism.Analysis.ChernLu.GraphFormula
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.BarProduct

/-!
# Descent of the pulled extension representative

In the holomorphic frame the relative differential is a smooth column.
Its antiholomorphic derivative gives the extension representative with
a minus sign. Holomorphic frame changes therefore induce tensorial
coordinate changes for that representative. Commuting two antiholomorphic
derivatives gives closedness.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.HomChart.Graph

open Complex Filter Bochner Dolbeault
open _root_.NonlinearBKNMorphism.ChernLu.Normal
open scoped ContDiff Topology Manifold

set_option maxHeartbeats 400000

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) 1 M]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (Ω : Subfibrations.TwoForm E M) (hΩ : Subfibrations.Hermitian (baseComplex E M) Ω)
    (g : Graph E M V)

local notation "c" => chartAt E
local notation "F" => Columns (Index E) V
local notation "B" => unitaryFrame Ω hΩ

theorem smooth_columns (p : M) {x : E} (hx : x ∈ (c p).target) :
    ContDiffAt ℝ ∞ (g.columns Ω hΩ p) x := by
  rw [contDiffAt_piLp]
  intro j
  have h := ((g.hol p x hx).fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const («c» := B p j))
  let L := (ContinuousLinearMap.apply ℂ V (B p j)).restrictScalars ℝ
  have hh : ContDiffAt ℝ ∞ (g.Γ Ω hΩ p j) (g.u p x) := L.contDiff.contDiffAt.comp _ (g.smooth p _ (g.image p x hx))
  exact (h.restrict_scalars ℝ).sub (hh.comp x ((g.hol_u hx).restrict_scalars ℝ))

theorem hol_columns_iff (p : M) {x : E} (hx : x ∈ (c p).target) :
    DifferentiableAt ℂ (g.columns Ω hΩ p) x ↔
      ∀ v, pulledDefect (g.φ p) (g.Γ Ω hΩ p) x v = 0 := by
  rw [differentiableAt_iff_barD_eq_zero
    ((g.smooth_columns Ω hΩ p hx).differentiableAt (by simp))]
  apply forall_congr'
  intro v
  change dbar (g.columns Ω hΩ p) x v = 0 ↔ _
  rw [g.extension Ω hΩ p hx,neg_eq_zero]

theorem defect_closed (p : M) {x : E} (hx : x ∈ (c p).target) (u v : E) :
    dbar (fun y => pulledDefect (g.φ p) (g.Γ Ω hΩ p) y v) x u =
    dbar (fun y => pulledDefect (g.φ p) (g.Γ Ω hΩ p) y u) x v := by
  let a := g.columns Ω hΩ p
  let D := pulledDefect (g.φ p) (g.Γ Ω hΩ p)
  have h (w : E) : (fun y => D y w) =ᶠ[𝓝 x] fun y => -barD a y w := by
    filter_upwards [(c p).open_target.mem_nhds hx] with y hy
    exact (neg_neg _).symm.trans (congrArg Neg.neg (g.extension Ω hΩ p hy w).symm)
  have h₀ : ContDiffAt ℝ 2 a x := (g.smooth_columns Ω hΩ p hx).of_le (by simp)
  have h₁ (w r : E) : barD (fun y => D y w) x r = -barD (fun y => barD a y w) x r := by
    rw [barD_congr (h w),barD,barD,fderiv_fun_neg]
    simp only [_root_.neg_apply,smul_neg,← neg_add]
  exact (h₁ v u).trans ((congrArg Neg.neg (barD_comm h₀ u v)).trans (h₁ u v).symm)

variable [FiniteDimensional ℂ V] {g}

/-- Holomorphic changes of the tensor frame transform the values and
the pulled extension form simultaneously, with the chart differential
in the antiholomorphic slot. -/
theorem Compatible.extension_change (h : g.Compatible) (p q : M) (hp : p ∈ (c q).source) :
    let P := Frame.transition (c q) p
    ∃ H : E → F ≃L[ℂ] F, ∀ᶠ x in 𝓝 (c p p), DifferentiableAt ℂ (op H) x ∧
      Chern.gram (g.J Ω hΩ p) x = Chern.gram (Chern.compareFrame (g.J Ω hΩ q) H P) x ∧
      g.columns Ω hΩ q (P x) = H x (g.columns Ω hΩ p x) ∧
      ∀ v, pulledDefect (g.φ q) (g.Γ Ω hΩ q) (P x) (fderiv ℂ P x v) =
        H x (pulledDefect (g.φ p) (g.Γ Ω hΩ p) x v) := by
  let P := Frame.transition (c q) p
  obtain ⟨H,hH⟩ := h.overlap Ω hΩ p q hp
  have he : g.columns Ω hΩ q ∘ P =ᶠ[𝓝 (c p p)]
      fun y => op H y (g.columns Ω hΩ p y) := hH.mono fun _ hy => hy.2.2
  refine ⟨H,?_⟩
  filter_upwards [hH,he.eventuallyEq_nhds,in_target p,
    (near_center p).eventually ((c q).open_source.mem_nhds hp)] with x hh he' hx hq
  have hy : P x ∈ (c q).target := (c q).map_source hq
  have hP : DifferentiableAt ℂ P x :=
    mdifferentiableAt_iff_differentiableAt.mp ((chart_hol q hq).comp x (symm_hol p hx))
  refine ⟨hh.1,hh.2.1,hh.2.2,?_⟩
  intro v
  have e := barD_congr he' v
  have ha := (g.smooth_columns Ω hΩ p hx).differentiableAt (by simp)
  have hb := (g.smooth_columns Ω hΩ q hy).differentiableAt (by simp)
  rw [barD_comp_holomorphic hb hP, barD_apply (hh.1.restrictScalars ℝ) ha,
    barD_eq_zero_of_differentiableAt hh.1, _root_.zero_apply, zero_add] at e
  have eqn (r : M) (z : E) (hz : z ∈ (c r).target) (w : E) :
      barD (g.columns Ω hΩ r) z w = -pulledDefect (g.φ r) (g.Γ Ω hΩ r) z w :=
    g.extension Ω hΩ r hz w
  rw [eqn q _ hy,eqn p _ hx,map_neg,neg_inj] at e
  exact e

end NonlinearBKNMorphism.ChernLu.HomChart.Graph
