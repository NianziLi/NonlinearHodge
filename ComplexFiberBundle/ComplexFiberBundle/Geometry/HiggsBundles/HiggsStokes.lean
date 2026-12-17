import ComplexFiberBundle.Topology.Surfaces.CompactSurfaceStokes
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-! # The Stokes term for a holomorphic Higgs field and a gauge variation -/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SurfaceStokes

local notation "ℙ" => ℝ × ℝ
local notation "e₁" => ((1,0) : ℙ)
local notation "e₂" => ((0,1) : ℙ)

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem fderiv_trace (tr : G →L[ℝ] G →L[ℝ] ℂ)
    {f g : ℙ → G} {x : ℙ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : ℙ) :
    fderiv ℝ (fun z => tr (f z) (g z)) x v =
      tr (fderiv ℝ f x v) (g x) + tr (f x) (fderiv ℝ g x v) := by
  have h₁ := tr.hasFDerivAt.comp x hf.hasFDerivAt
  have h := (h₁.clm_apply hg.hasFDerivAt).fderiv
  change fderiv ℝ (fun z => (tr ∘ f) z (g z)) x v = _
  rw [h]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, Function.comp_apply]
  exact add_comm _ _

private theorem trace_covariant (tr : G →L[ℝ] G →L[ℝ] ℂ) (D : G →L[ℝ] G)
    (invariant : ∀ f g, tr (D f) g + tr f (D g) = 0) (f g df dg : G) :
    tr df g + tr f dg = tr (df + D f) g + tr f (dg + D g) := by
  calc
    _ = tr df g + tr f dg + (tr (D f) g + tr f (D g)) := by rw [invariant, add_zero]
    _ = _ := by
      simp only [map_add, ContinuousLinearMap.add_apply]
      abel

/-- Local coefficients for the trace pairing with a covariantly closed
Higgs field. The trace of the ordered wedge Φ ∧ d_A ζ has coefficient
`wedge`. The other two coefficients belong to the one-form tr(Φ ζ). -/
structure TraceChartAt (a b : ℙ → ℂ) (wedge : ℂ) (x : ℙ) where
  trace : G →L[ℝ] G →L[ℝ] ℂ
  φ₁ : ℙ → G
  φ₂ : ℙ → G
  ζ : ℙ → G
  connection₁ : G →L[ℝ] G
  connection₂ : G →L[ℝ] G
  φ₁_diff : DifferentiableAt ℝ φ₁ x
  φ₂_diff : DifferentiableAt ℝ φ₂ x
  ζ_diff : DifferentiableAt ℝ ζ x
  invariant₁ : ∀ v w, trace (connection₁ v) w + trace v (connection₁ w) = 0
  invariant₂ : ∀ v w, trace (connection₂ v) w + trace v (connection₂ w) = 0
  closed : fderiv ℝ φ₂ x e₁ + connection₁ (φ₂ x) = fderiv ℝ φ₁ x e₂ + connection₂ (φ₁ x)
  coord₁ : a =ᶠ[𝓝 x] fun z => trace (φ₁ z) (ζ z)
  coord₂ : b =ᶠ[𝓝 x] fun z => trace (φ₂ z) (ζ z)
  wedge_eq : wedge =
    trace (φ₁ x) (fderiv ℝ ζ x e₂ + connection₂ (ζ x)) -
      trace (φ₂ x) (fderiv ℝ ζ x e₁ + connection₁ (ζ x))

/-- The covariant trace product rule on a curve. Holomorphicity gives
covariant closedness of its (1,0)-form once the (2,0) term vanishes. -/
theorem TraceChartAt.exterior_eq_neg {a b : ℙ → ℂ} {wedge : ℂ} {x : ℙ}
    (D : TraceChartAt (G := G) a b wedge x) :
    exteriorCoefficient a b x = -wedge := by
  calc
    exteriorCoefficient a b x = -(
        D.trace (D.φ₁ x) (fderiv ℝ D.ζ x e₂ + D.connection₂ (D.ζ x)) -
        D.trace (D.φ₂ x) (fderiv ℝ D.ζ x e₁ + D.connection₁ (D.ζ x))) := by
      rw [exteriorCoefficient, D.coord₁.fderiv_eq, D.coord₂.fderiv_eq,
        fderiv_trace D.trace D.φ₁_diff D.ζ_diff, fderiv_trace D.trace D.φ₂_diff D.ζ_diff,
        trace_covariant D.trace D.connection₁ D.invariant₁ (D.φ₂ x) (D.ζ x)
          (fderiv ℝ D.φ₂ x e₁) (fderiv ℝ D.ζ x e₁),
        trace_covariant D.trace D.connection₂ D.invariant₂ (D.φ₁ x) (D.ζ x)
          (fderiv ℝ D.φ₁ x e₂) (fderiv ℝ D.ζ x e₂), D.closed]
      abel
    _ = -wedge := congrArg Neg.neg D.wedge_eq.symm

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℙ X]
variable {A B H K Z : Type*}
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
  [AddCommGroup Z] [Module ℂ Z]

/-- Identify the integrated symplectic pairing with the scalar trace
forms on the oriented curve. For each gauge parameter, the chart data
identify the wedge against its (0,1) covariant derivative. -/
structure HolomorphicGaugeTrace (C : ChartIntegration (X := X) (A := A) (B := B))
    (pair : K →L[ℂ] H →L[ℂ] ℂ) (gauge : Z →ₗ[ℂ] H × K) (Φ : K) where
  primitive : Z → A
  wedge : H → B
  integrate_wedge : ∀ h, C.integrate (wedge h) = pair Φ h
  chart : ∀ ζ i x, x ∈ (chartAt ℙ i).target →
    Nonempty (TraceChartAt (G := G)
      (chartOne i (C.oneValue (primitive ζ)) e₁) (chartOne i (C.oneValue (primitive ζ)) e₂)
      (chartTwo i (C.twoValue (wedge (gauge ζ).1)) x) x)

/-- The gauge term vanishes by Stokes. This is the integration step in
CTW Lemma 5.19 used in the first variation of isomonodromic energy. -/
theorem HolomorphicGaugeTrace.gaugePairing_eq_zero
    [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℝ,ℙ) ∞ X]
    {C : ChartIntegration (X := X) (A := A) (B := B)}
    {pair : K →L[ℂ] H →L[ℂ] ℂ} {gauge : Z →ₗ[ℂ] H × K} {Φ : K}
    (D : HolomorphicGaugeTrace (G := G) C pair gauge Φ) (ζ : Z) :
    pair Φ (gauge ζ).1 = 0 := by
  have exactTrace : C.exterior (D.primitive ζ) + D.wedge (gauge ζ).1 = 0 := by
    apply C.top_ext
    intro i x hx
    obtain ⟨localData⟩ := D.chart ζ i x hx
    rw [map_add]
    change chartTwo i (C.twoValue (C.exterior (D.primitive ζ))) x +
      chartTwo i (C.twoValue (D.wedge (gauge ζ).1)) x = 0
    rw [C.chart_exterior _ _ _ hx, localData.exterior_eq_neg, neg_add_cancel]
  have h := congrArg C.integrate exactTrace
  rw [map_add, C.integral_exterior, zero_add, map_zero, D.integrate_wedge] at h
  exact h

/-- Invariance of the trace moves the two Higgs commutators to the
connection components. The covariant Leibniz rule then identifies
their difference with the gauge derivative of the bracket. -/
theorem HolomorphicGaugeTrace.gaugePairing_swap
    [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℝ,ℙ) ∞ X]
    {C : ChartIntegration (X := X) (A := A) (B := B)}
    {pair : K →L[ℂ] H →L[ℂ] ℂ} {gauge : Z →ₗ[ℂ] H × K} {Φ : K}
    (D : HolomorphicGaugeTrace (G := G) C pair gauge Φ)
    (action : Z → H → H) (bracket : Z → Z → Z)
    (invariant : ∀ ζ h, pair (gauge ζ).2 h = pair Φ (action ζ h))
    (leibniz : ∀ ζ η, (gauge (bracket ζ η)).1 =
      action ζ (gauge η).1 - action η (gauge ζ).1)
    (ζ η : Z) :
    pair (gauge ζ).2 (gauge η).1 = pair (gauge η).2 (gauge ζ).1 := by
  apply sub_eq_zero.mp
  rw [invariant ζ, invariant η, ← map_sub, ← leibniz ζ η]
  exact D.gaugePairing_eq_zero (bracket ζ η)

end NonlinearHodge.PaperGeometry.SurfaceStokes
