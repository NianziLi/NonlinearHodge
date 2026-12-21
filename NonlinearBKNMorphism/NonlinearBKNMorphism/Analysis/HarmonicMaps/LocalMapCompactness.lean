import NonlinearBKNMorphism.Analysis.HarmonicMaps.CompactChartSelection

/-! # Local first-derivative compactness for maps of Riemannian manifolds

Li–Sheng, G-harmonic metrics and Higgs bundles, Theorem 5.16, line 1986.
This is the compactness step for the time-zero slices in the harmonic-limit
argument. Specialize X to the universal cover with the lifted metric and M
to G/K with its symmetric-space metric. The argument works for arbitrary
finite-dimensional Riemannian source and target manifolds.

The two metric arguments are coordinate orthonormal frames for the respective
metrics. Their connections satisfy the coordinate Koszul identity. All size
bounds use the intrinsic differential and tension norms in these frames.
A direct interior elliptic estimate supplies the derivative compactness step.
The conclusion expresses C¹ regularity and local uniform convergence of both
orders in actual source and target charts. -/

noncomputable section

open Filter Set Metric TopologicalSpace ChartedSpace
open scoped Topology ContDiff

namespace ComplexFiberBundle.Analysis.HarmonicMaps

open LocalCompactness

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- On a coordinate neighborhood the limiting map is differentiable with
continuous derivative, and the maps and first derivatives converge uniformly.
Eventual target-chart inclusion is part of this assertion. -/
def C1Near (e : OpenPartialHomeomorph X E) (d : OpenPartialHomeomorph M F)
    (a : E) (w : ℕ → X → M) (v : X → M) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ball a r ⊆ e.target ∧
    (∀ z ∈ ball a r, v (e.symm z) ∈ d.source) ∧
    (∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ ball a r, w n (e.symm z) ∈ d.source) ∧
    SeqUniformOn (ball a r) (fun n => chartRep e d (w n)) (chartRep e d v) ∧
    SeqUniformOn (ball a r) (fun n => fderiv ℝ (chartRep e d (w n)))
      (fderiv ℝ (chartRep e d v)) ∧
    ∀ z ∈ ball a r, DifferentiableAt ℝ (chartRep e d v) z ∧
      ContinuousAt (fderiv ℝ (chartRep e d v)) z

private theorem patch_limit [CompleteSpace F]
    {e : OpenPartialHomeomorph X E} {d : OpenPartialHomeomorph M F}
    {V : E → ι → E} {w : ℕ → X → M} {p : X} {q : M} {r : ℝ}
    (hp : p ∈ e.source) (hq : q ∈ d.source)
    (P : Patch e d V w (e p) r) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hl : Tendsto (fun n => w (φ n) p) atTop (𝓝 q)) :
    Tendsto (fun n => w n p) atTop (𝓝 q) := by
  have ha : e p ∈ closedBall (e p) r := mem_closedBall_self P.radius.le
  obtain ⟨l, hl'⟩ := P.cauchy.limit_at ha
  have ht : Tendsto (fun n => d (w n p)) atTop (𝓝 l) := by
    simpa only [chartRep, e.left_inv hp] using hl'
  have he : l = d q := tendsto_nhds_unique (ht.comp hφ.tendsto_atTop)
    ((d.continuousAt hq).tendsto.comp hl)
  rw [he] at ht
  have hback := (d.symm.continuousAt (d.map_source hq)).tendsto.comp ht
  rw [d.left_inv hq] at hback
  obtain ⟨T, _, hT, N, hN⟩ := P.stay
  refine hback.congr' (eventually_atTop.mpr ⟨N, ?_⟩)
  intro n hn
  have hs := hT (hN n hn (e p) ha)
  rw [e.left_inv hp] at hs
  exact d.left_inv hs

private theorem patch_converges [ProperSpace E] [CompleteSpace F] [T2Space M]
    {e : OpenPartialHomeomorph X E} {d : OpenPartialHomeomorph M F}
    {V : E → ι → E} {w : ℕ → X → M} {v : X → M} {a : E} {r : ℝ}
    (P : Patch e d V w a r) (hv : ∀ p, Tendsto (fun n => w n p) atTop (𝓝 (v p))) :
    C1Near e d a w v := by
  obtain ⟨T, hc, hT, N, hN⟩ := P.stay
  have hs (z : E) (hz : z ∈ closedBall a r) : v (e.symm z) ∈ d.source := by
    apply hT
    exact hc.isClosed.mem_of_tendsto (hv (e.symm z))
      (eventually_atTop.mpr ⟨N, fun n hn => hN n hn z hz⟩)
  have hl (z : E) (hz : z ∈ closedBall a r) :
      Tendsto (fun n => chartRep e d (w n) z) atTop (𝓝 (chartRep e d v z)) :=
    (d.continuousAt (hs z hz)).tendsto.comp (hv (e.symm z))
  obtain ⟨K, H, hH, hV, hreg⟩ := P.bounds
  obtain ⟨h₁, h₂, h₃⟩ := first_derivatives_converge P.radius hH hV hreg P.cauchy hl
  have sub : ball a (r / 2) ⊆ closedBall a r :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self P.radius.le))
  exact ⟨r / 2, half_pos P.radius, sub.trans P.inside,
    fun z hz => hs z (sub hz), ⟨N, fun n hn z hz => hT (hN n hn z (sub hz))⟩,
    h₁, h₂, h₃⟩

private theorem continuous_at_of_near
    {e : OpenPartialHomeomorph X E} {d : OpenPartialHomeomorph M F}
    {w : ℕ → X → M} {v : X → M} {p : X} (hp : p ∈ e.source)
    (h : C1Near e d (e p) w v) : ContinuousAt v p := by
  obtain ⟨r, hr, _, hs, _, _, _, hd⟩ := h
  have hin : e p ∈ ball (e p) r := mem_ball_self hr
  have hc : ContinuousAt (fun x => d.symm (chartRep e d v (e x))) p :=
    (d.symm.continuousAt (d.map_source (hs _ hin))).tendsto.comp
      ((hd _ hin).1.continuousAt.tendsto.comp (e.continuousAt hp).tendsto)
  have he : (fun x => d.symm (chartRep e d v (e x))) =ᶠ[𝓝 p] v := by
    filter_upwards [e.open_source.mem_nhds hp,
      (e.continuousAt hp).preimage_mem_nhds (ball_mem_nhds _ hr)] with x hx hx'
    exact (d.left_inv (hs (e x) hx')).trans (congrArg v (e.left_inv hx))
  change Tendsto v (𝓝 p) (𝓝 (v p))
  rw [← he.self_of_nhds]
  exact hc.tendsto.congr' he

/-- Local C¹ compactness from precompact images and locally uniform bounds
on the differential and tension. The proof uses no equivariance, harmonicity,
or curvature sign, so the lifted source and symmetric target are included. -/
theorem local_first_derivative_compactness
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [SecondCountableTopology X] [FirstCountableTopology M] [T2Space M]
    [ChartedSpace E X] [ChartedSpace F M] [DecidableEq ι] [DecidableEq κ]
    (g : ∀ p : X, MovingFrame E ι (chartAt E p).target)
    (h : ∀ q : M, MovingFrame F κ (chartAt F q).target)
    (w : ℕ → X → M) (hw : ∀ n, Continuous (w n))
    (hsmooth : ∀ (n : ℕ) (p : X) (q : M) (z : E), z ∈ (chartAt E p).target →
      w n ((chartAt E p).symm z) ∈ (chartAt F q).source →
      ContDiffAt ℝ ∞ (chartRep (chartAt E p) (chartAt F q) (w n)) z)
    (hcompact : ∀ A : Set X, A.Nonempty → IsCompact A →
      IsCompact (closure (⋃ n, w n '' A)))
    (hbound : ∀ A : Set X, A.Nonempty → IsCompact A → ∃ C : ℝ,
      ∀ (n : ℕ) (p : X) (q : M) (z : E), z ∈ (chartAt E p).target →
      (chartAt E p).symm z ∈ A → w n ((chartAt E p).symm z) ∈ (chartAt F q).source →
      jetSize (g p) (h q) (chartRep (chartAt E p) (chartAt F q) (w n)) z ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ v : X → M, Continuous v ∧
      ∀ p : X, C1Near (chartAt E p) (chartAt F (v p)) (chartAt E p p)
        (fun n => w (σ n)) v := by
  classical
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  letI : ProperSpace F := FiniteDimensional.proper ℝ F
  let K (x : X) : Set M := closure (⋃ n, w n '' ({x} : Set X))
  have hk (x : X) : IsCompact (K x) :=
    hcompact {x} (singleton_nonempty x) isCompact_singleton
  have hm (n : ℕ) (x : X) : w n x ∈ K x :=
    subset_closure (mem_iUnion.mpr ⟨n, x, rfl, rfl⟩)
  obtain ⟨D, σ, hD, hσ, hlim⟩ := dense_subsequence w K hk hm
  let W (n : ℕ) := w (σ n)
  have patches (p : X) (q : M) (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (hl : Tendsto (fun n => W (φ n) p) atTop (𝓝 q)) :
      ∃ r : ℝ, Patch (chartAt E p) (chartAt F q) (g p).vec W (chartAt E p p) r := by
    refine compact_chart_patch (g p) (h q) W (mem_chart_source E p)
      (mem_chart_source F q) (fun n => hw (σ n)) ?_ ?_ hD hlim hφ hl
    · intro n z hz hwz
      exact (hsmooth (σ n) p q z hz hwz).of_le (by norm_num)
    · intro A hne hc
      obtain ⟨C, hC⟩ := hbound A hne hc
      exact ⟨C, fun n z => hC (σ n) p q z⟩
  have pointwise (p : X) : ∃ y : M, Tendsto (fun n => W n p) atTop (𝓝 y) := by
    have hmem : ∀ n, W n p ∈ K p := fun n => hm (σ n) p
    obtain ⟨q, _, φ, hφ, hl⟩ := (hk p).tendsto_subseq hmem
    obtain ⟨r, P⟩ := patches p q φ hφ hl
    exact ⟨q, patch_limit (mem_chart_source E p) (mem_chart_source F q) P hφ hl⟩
  choose v hv using pointwise
  have hc1 (p : X) : C1Near (chartAt E p) (chartAt F (v p)) (chartAt E p p) W v := by
    obtain ⟨r, P⟩ := patches p (v p) id strictMono_id (hv p)
    exact patch_converges P hv
  have hvcont : Continuous v := continuous_iff_continuousAt.mpr
    (fun p => continuous_at_of_near (mem_chart_source E p) (hc1 p))
  exact ⟨σ, hσ, v, hvcont, hc1⟩

end ComplexFiberBundle.Analysis.HarmonicMaps

end