import NonlinearBKNMorphism.Analysis.HarmonicMaps.DeckCharts

/-!
Li–Sheng, arXiv 2602.13838v3, §5, harmonic maps to (ℋ₀,g_L²),
proof of Proposition 5.27 and the equivariant energy functional.

The two applications below use the normalized potential space of
ImmersionSecondFormNormality. For N the graph representative of a
velocity is dj applied to that velocity. The metric identity below
identifies all the induced plot pairings with the original metric on N.
Koszul's formula then gives the intrinsic lowered covariant derivative
on these tests, even when the immersion has a nonzero normal component.
For ℋ₀ the representative is the identity and the tests range over
arbitrary smooth local deformations in ℋ₀.

The energy density includes the factor 1/2. Only its derivative is
integrated. Neither compactness of S nor finiteness of total energy
occurs in the assumptions.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet

variable {m n d : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Cn m) Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [IsFiniteMeasure μ] {K : KahlerData m Y μ}
    {N : Type*} [TopologicalSpace N] [ChartedSpace (Rn n) N]

/-- Smoothness in a target chart, including continuity into its domain. -/
def SmoothNAt (n : ℕ) {N : Type*} [TopologicalSpace N] [ChartedSpace (Rn n) N]
    {r : ℕ} (q : Rn r → N) (x : Rn r) : Prop :=
  ContinuousAt q x ∧ ContDiffAt ℝ ∞ ((chartAt (Rn n) (q x)) ∘ q) x

/-- Pullback of the original Riemannian metric of N in its preferred
charts, including the mixed spatial and time components. -/
def sourcePlotMetric (g : SourceMetric n N) : PlotMetric d N :=
  fun q a b x =>
    g.flat (q x) (chartAt (Rn n) (q x) (q x))
      (fderiv ℝ ((chartAt (Rn n) (q x)) ∘ q) x a)
      (fderiv ℝ ((chartAt (Rn n) (q x)) ∘ q) x b)

/-- The isometric immersion sends smooth plots to smooth normalized
potential plots, identifies their pullback metrics and sends every
parameter velocity to its image under the differential dj. -/
lemma immersion_plot {g : SourceMetric n N} {j : N → H0 K}
    (hj : IsometricImmersion g j) {r : ℕ} (q : Rn r → N) (x : Rn r)
    (hq : SmoothNAt n q x) :
    SmoothPlotAt (j ∘ q) x ∧
    (∀ a b : Rn r, plotPair (mabuchi μ) (liftPlot (j ∘ q)) a b x =
      g.flat (q x) (chartAt (Rn n) (q x) (q x))
        (fderiv ℝ ((chartAt (Rn n) (q x)) ∘ q) x a)
        (fderiv ℝ ((chartAt (Rn n) (q x)) ∘ q) x b)) ∧
    ∀ a : Rn r, fderiv ℝ (liftPlot (j ∘ q)) x a =
      (dj hj.smooth (q x) (fderiv ℝ ((chartAt (Rn n) (q x)) ∘ q) x a)).val := by
  let e := chartAt (Rn n) (q x)
  let u := e ∘ q
  let f := localMap n j (q x)
  have hx : q x ∈ e.source := mem_chart_source _ _
  have hu : ContDiffAt ℝ ∞ u x := hq.2
  have ht : u x ∈ e.target := e.map_source hx
  have hf : SmoothPlotAt f (u x) := hj.smooth (q x) (u x) ht
  have he : j ∘ q =ᶠ[𝓝 x] f ∘ u := by
    filter_upwards [hq.1.tendsto.eventually (e.open_source.mem_nhds hx)] with y hy
    exact congrArg j (e.left_inv hy).symm
  have hl : liftPlot (j ∘ q) =ᶠ[𝓝 x] (liftPlot f) ∘ u :=
    he.mono fun _ h => congrArg H0.coord h
  constructor
  · constructor
    · exact germSmooth (hf.1.comp x hu) hl
    · intro p
      let c := chartAt (Cn m) p
      let w := (x,c p)
      let T := fun t : Rn r × Cn m => (u t.1,t.2)
      have hT : ContDiffAt ℝ ∞ T w :=
        (hu.comp w contDiffAt_fst).prodMk contDiffAt_snd
      have ha := (hf.2 p).comp w hT
      apply germSmooth ha
      have hp : ContinuousAt (fun t : Rn r × Cn m => t.1) w := continuous_fst.continuousAt
      filter_upwards [hp.tendsto.eventually he] with t h
      change j (q t.1) = f (u t.1) at h
      change (((j (q t.1)).coord.1 (c.symm t.2)),
        ((j (q t.1)).coord.2 (c.symm t.2))) =
        (((f (u t.1)).coord.1 (c.symm t.2)),
        ((f (u t.1)).coord.2 (c.symm t.2)))
      rw [h]
  · have hd := (hf.1.differentiableAt (by simp)).hasFDerivAt.comp x
      (hu.differentiableAt (by simp)).hasFDerivAt
    constructor
    · intro a b
      unfold plotPair
      rw [hl.eq_of_nhds,hl.fderiv_eq,hd.fderiv]
      exact hj.metric (q x) (u x) ht (fderiv ℝ u x a) (fderiv ℝ u x b)
    · intro a
      rw [hl.fderiv_eq,hd.fderiv] <;> rfl

variable {S : Type*} [TopologicalSpace S] [T2Space S] [MeasurableSpace S]
    [BorelSpace S] {σ : Measure S} [IsFiniteMeasureOnCompacts σ] [σ.IsOpenPosMeasure]
    {Γ : Type*} [Group Γ] {U : Type*} [TopologicalSpace U]
    [MulAction Γ U] [MulAction Γ N] [MulAction Γ (H0 K)]
    [T2Space N] [IsManifold 𝓘(ℝ, Rn n) ∞ N]
    [T2Space Y] [ConnectedSpace Y] [IsManifold 𝓘(ℂ, Cn m) ∞ Y]

/-- Integrated first variation for both targets. VariationLaw includes
metric-lowered tension equivariance, the velocity derivative, the two
compactly supported descended functions and their integral identity. -/
theorem equivariantDensityVariation (A : MetricAtlas d σ) (C : SheetCover A Γ U)
    (g : SourceMetric n N) (j : N → H0 K) (h : U → N)
    (_source : SourceIsometries Γ g) (target : TargetIsometries Γ K)
    (hj : IsometricImmersion g j)
    (ej : ∀ γ : Γ, ∀ y, j (γ • y) = γ • j y)
    (_smooth : ∀ i (a : Γ) z, z ∈ (A.c i).target →
      SmoothNAt n (fun y => h (a • C.lift i y)) z)
    (eh : ∀ γ : Γ, ∀ x, h (γ • x) = γ • h x) :
    C.VariationLaw j h (fun q p => SmoothNAt n q p) (sourcePlotMetric g) ∧
    C.VariationLaw (id : H0 K → H0 K) (j ∘ h) (fun q p => SmoothPlotAt q p)
      (fun q => gram q) := by
  constructor
  · exact C.variationLaw target j h (fun q p => SmoothNAt n q p) ej eh
      (fun q p hp => (immersion_plot hj q p hp).1) (sourcePlotMetric g)
      (fun q p hp => (immersion_plot hj q p hp).2.1)
  · have e : ∀ γ : Γ, ∀ x, (j ∘ h) (γ • x) = γ • (j ∘ h) x := by
      intro γ x
      simp only [Function.comp_apply,eh,ej]
    exact C.variationLaw target id (j ∘ h) (fun q p => SmoothPlotAt q p)
      (fun _ _ => rfl) e (fun _ _ hp => hp)
      (fun q => gram q) (fun _ _ _ _ _ => rfl)

end ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
end