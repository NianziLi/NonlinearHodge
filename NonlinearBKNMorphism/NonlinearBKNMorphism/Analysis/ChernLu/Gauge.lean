module
public import NonlinearBKNMorphism.Analysis.ChernLu.LowerBound
import all NonlinearBKNMorphism.Analysis.ChernLu.Bochner
import all NonlinearBKNMorphism.Analysis.ChernLu.Chart
import all NonlinearBKNMorphism.Analysis.ChernLu.Green
import all NonlinearBKNMorphism.Analysis.ChernLu.Relative
public import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Passing from holomorphic coordinates to unitary frames

A change of frame J identifies dbar on coefficients with the (0,1)
part of the connection precisely when the columns of J solve the
first-order equation in FrameChange. This criterion is independent of
the section to which we apply it.
-/

public noncomputable section

open Complex Filter MeasureTheory
open scoped Topology Manifold

namespace NonlinearBKNMorphism.ChernLu

variable {E V W T M ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup T] [NormedSpace ℂ T]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [Fintype ι] [TopologicalSpace M] [ChartedSpace E M]

/-- Verification on constant sections of the holomorphic frame. -/
structure FrameChange (J X Y : E → W →L[ℝ] W) (x r : E) : Prop where
  deriv : DifferentiableAt ℝ J x
  linear : ∀ b, J x (I • b) = I • J x b
  compatible : ∀ b, fderiv ℝ J x (I • r) b + Y x (J x b) =
    I • (fderiv ℝ J x r b + X x (J x b))

theorem dbar_change {J X Y : E → W →L[ℝ] W} {x r : E}
    {a g : E → W} (hJ : FrameChange J X Y x r)
    (ha : a =ᶠ[𝓝 x] fun y => J y (g y)) (hg : DifferentiableAt ℝ g x) :
    (2 : ℝ)⁻¹ • (cov X r a x + I • cov Y (I • r) a x) = J x (dbar g x r) := by
  have key := congrArg (fun w => I • w) (hJ.compatible (g x))
  simp only [smul_smul, I_mul_I, neg_one_smul, smul_add] at key
  rw [cov, cov, dbar, ha.self_of_nhds, ha.fderiv_eq, fderiv_clm_apply hJ.deriv hg,
    map_smul (J x) (2 : ℝ)⁻¹, map_add (J x), hJ.linear]
  congr 1
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, smul_add]
  linear_combination (norm := module) key

variable {B : M → Module.Basis ι ℂ E} {v : M → ι → V} {p : M}

def chartColumns (φ : E → V) (Γ : ι → E × V → V) (b : Module.Basis ι ℂ E)
    (y : E) : Columns ι V := WithLp.toLp 2 (fun j => partialSection φ (Γ j) (b j) y)

/-- Pullback of the extension representative on one antiholomorphic vector.
Each column is differentiated on the total space before pullback. -/
def pulledDefect (φ : E → V) (Γ : ι → E × V → V) (x r : E) : Columns ι V :=
  WithLp.toLp 2 (fun j => dbar (Γ j) (x, φ x) (r, fderiv ℂ φ x r))

theorem chartColumns_deriv {φ : E → V} {Γ : ι → E × V → V} {x : E}
    (hφ : ContDiffAt ℂ 2 φ x) (hΓ : ∀ j, DifferentiableAt ℝ (Γ j) (x, φ x))
    (b : Module.Basis ι ℂ E) :
    DifferentiableAt ℝ (chartColumns φ Γ b) x := by
  rw [differentiableAt_piLp]
  intro j
  have hd : DifferentiableAt ℂ (fun y => fderiv ℂ φ y (b j)) x :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const _)
  exact (hd.restrictScalars ℝ).sub ((hΓ j).comp x
    (differentiableAt_id.prodMk ((hφ.differentiableAt (by norm_num)).restrictScalars ℝ)))

theorem dbar_columns {φ : E → V} {Γ : ι → E × V → V} {x : E}
    (hφ : ContDiffAt ℂ 2 φ x) (hΓ : ∀ j, DifferentiableAt ℝ (Γ j) (x, φ x))
    (b : Module.Basis ι ℂ E) (r : E) :
    dbar (chartColumns φ Γ b) x r = -pulledDefect φ Γ x r := by
  let g := chartColumns φ Γ b
  have hd := chartColumns_deriv hφ hΓ b
  ext j
  have hj : fderiv ℝ (partialSection φ (Γ j) (b j)) x =
      (PiLp.proj 2 (fun _ : ι => V) j) ∘L fderiv ℝ g x :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => V) j).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  have h := extension_defect hφ (hΓ j) (b j) r
  rw [dbar, hj] at h
  exact h

namespace Frame

/-- The local transition is an isomorphism of coefficient spaces and
identifies the two descriptions of the same section. -/
structure Gauge (s : Frame B v p T) (φ : E → V) (Γ : ι → E × V → V) where
  J : E → Columns ι V →L[ℝ] Columns ι V
  invertible : ∀ᶠ x in 𝓝 (chartAt E p p), Function.Bijective (J x)
  hol : ContDiffAt ℂ 2 φ (chartAt E p p)
  smooth : ContDiffAt ℝ 2 s.a (chartAt E p p)
  deriv : ∀ᶠ x in 𝓝 (chartAt E p p), ∀ j, DifferentiableAt ℝ (Γ j) (x, φ x)
  identify : s.a =ᶠ[𝓝 (chartAt E p p)] fun x => J x (chartColumns φ Γ (B p) x)
  unitaryX : ∀ i, UnitaryAt (s.P i + s.C i) (chartAt E p p)
  unitaryY : ∀ i, UnitaryAt (s.Q i + s.D i) (chartAt E p p)
  change : ∀ i, ∀ᶠ x in 𝓝 (chartAt E p p), FrameChange J
    (s.P i + s.C i) (s.Q i + s.D i) x (B p i)

variable {s : Frame B v p T} {φ : E → V} {Γ : ι → E × V → V}
    (g : Gauge s φ Γ)

theorem Gauge.covariant_defect (i : ι) :
    ∀ᶠ x in 𝓝 (chartAt E p p),
      (2 : ℝ)⁻¹ • (s.dx i s.a x + I • s.dy i s.a x) =
        -(g.J x (pulledDefect φ Γ x (B p i))) := by
  filter_upwards [g.hol.eventually (by simp), g.deriv, g.change i,
    g.identify.eventuallyEq_nhds] with x hx hΓ hJ heq
  exact (dbar_change hJ heq (chartColumns_deriv hx hΓ (B p))).trans
    (by rw [dbar_columns hx hΓ, map_neg])

def Gauge.defectNorm : ℝ :=
  let x := chartAt E p p
  ∑ i, ‖g.J x (pulledDefect φ Γ x (B p i))‖ ^ 2

theorem Gauge.norm_eq : g.defectNorm = s.barNorm := by
  unfold Gauge.defectNorm barNorm
  dsimp only
  apply Finset.sum_congr rfl
  intro i _
  rw [(g.covariant_defect i).self_of_nhds, norm_neg]

include g in
theorem Gauge.holomorphic_of_zero
    (h : ∀ i, ∀ᶠ x in 𝓝 (chartAt E p p), pulledDefect φ Γ x (B p i) = 0) :
    s.Holomorphic := by
  refine ⟨g.smooth, g.unitaryX, g.unitaryY, fun i => ?_⟩
  filter_upwards [g.covariant_defect i, h i] with x hx hz
  rw [hz, map_zero, neg_zero, smul_eq_zero] at hx
  have hxy := hx.resolve_left (by norm_num)
  have h1 := congrArg (fun w => I • w) hxy
  simp only [smul_add, smul_smul, I_mul_I, neg_one_smul, smul_zero] at h1
  change s.dy i s.a x = I • s.dx i s.a x
  exact (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h1)).symm

include g in
theorem Gauge.holomorphic (hΓ : ∀ᶠ x in 𝓝 (chartAt E p p), ∀ j, DifferentiableAt ℂ (Γ j) (x, φ x)) :
    s.Holomorphic := by
  apply g.holomorphic_of_zero
  intro i
  filter_upwards [hΓ] with x hx
  ext j
  exact dbar_of_hol (hx j) _


/-- A chart where the total space is locally a product, and the section
is the graph (id,φ). -/
structure GraphGauge (s : Frame B v p (E × V)) where
  φ : E → V
  Γ : ι → E × V → V
  graph : s.u =ᶠ[𝓝 (chartAt E p p)] fun x => (x, φ x)
  gauge : Gauge s φ Γ

theorem GraphGauge.holomorphic_graph {s : Frame B v p (E × V)} (g : GraphGauge s) :
    DifferentiableAt ℂ s.u (chartAt E p p) :=
  (differentiableAt_id.prodMk (g.gauge.hol.differentiableAt (by norm_num))).congr_of_eventuallyEq
    g.graph

theorem GraphGauge.zero_defect {s : Frame B v p (E × V)} (g : GraphGauge s)
    (h : ∀ j, DifferentiableAt ℂ (g.Γ j) (chartAt E p p, g.φ (chartAt E p p))) :
    g.gauge.defectNorm = 0 := by
  have z (r : E) : pulledDefect g.φ g.Γ (chartAt E p p) r = 0 := by
    ext j
    exact dbar_of_hol (h j) _
  simp [Gauge.defectNorm, z]

variable [IsManifold 𝓘(ℝ,E) 2 M]

/-- Corollary 3.15 in adapted coordinates, now using the actual extension
representative. The remaining global analytic inputs are the Green formulas. -/
theorem gap_in_charts {κ : Type*} [Fintype κ]
    [MeasurableSpace M] [OpensMeasurableSpace M] [CompactSpace M]
    (ν : Measure M) [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]
    (t : ∀ p, Frame B v p (E × V)) (g : ∀ p, GraphGauge (t p))
    (e : OrthonormalBasis κ ℂ V) (hG : Green ν t 0 0)
    {c : ℝ} (hc : 0 < c)
    (hb : ∀ p, ∃ K, (t p).CotangentMatrix K ∧ LowerBound K c)
    (hcurv : ∀ p, (t p).GriffithsNonpositive) :
    ((∫ p, (t p).primeNorm ∂ν) + (c/2) * (∫ p, Schwarz.energy v p ∂ν) ≤
      ∫ p, (g p).gauge.defectNorm ∂ν) ∧
    ((∀ p j, DifferentiableAt ℂ ((g p).Γ j) (chartAt E p p, (g p).φ (chartAt E p p))) →
      ∀ p i, v p i = 0) := by
  have h := compact_gap ν t e hG (fun p => (g p).gauge.smooth)
    (fun p => (g p).gauge.defectNorm) (fun p => (g p).gauge.norm_eq)
    hc hb hcurv (fun p => (g p).holomorphic_graph)
  exact ⟨h.1, fun hh => h.2 fun p => (g p).zero_defect (hh p)⟩

omit [IsManifold 𝓘(ℝ,E) 2 M] in
/-- In flat product charts the horizontal coefficient is zero. -/
theorem flat_gauge_holomorphic (t : Frame B v p V)
    (g : Gauge t t.u (fun _ => 0)) : t.Holomorphic :=
  g.holomorphic (Eventually.of_forall fun _ _ => differentiableAt_const _)

/-- Theorem 3.19 using the local presentation in flat product charts.
No Chern–Lu or Cauchy–Riemann equation for α is taken as an input. -/
theorem schwarz_in_charts {κ : Type*} [Fintype κ]
    (t : ∀ p, Frame B v p V) (g : ∀ p, Gauge (t p) (t p).u (fun _ => 0))
    (e : OrthonormalBasis κ ℂ V)
    (columns : ∀ p i, fderiv ℂ (t p).u (chartAt E p p) (B p i) = v p i)
    (hM : CompactSpace M ∨ Schwarz.OmoriYau B)
    {μ k : ℝ} (hm : 0 ≤ μ)
    (hb : ∀ p, ∃ K, (t p).CotangentMatrix K ∧ LowerBound K (-μ))
    (hk : 0 < k)
    (hc : ∀ p r b, k * ‖r‖ ^ 2 * ‖b‖ ^ 2 ≤ -2 * (t p).bisectional r b) :
    Schwarz.TraceAndForm v (k⁻¹ * μ) ∧
      (μ = 0 → ∀ p, fderiv ℂ (t p).u (chartAt E p p) = 0) :=
  schwarz_of_cotangent t e (fun p => flat_gauge_holomorphic _ (g p))
    (fun p => ⟨(g p).hol.differentiableAt (by norm_num), columns p⟩) hM hm hb hk hc

end Frame
end NonlinearBKNMorphism.ChernLu
