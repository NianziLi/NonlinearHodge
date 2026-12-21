import NonlinearBKNMorphism.Cohomology.Transgression.MovingCharts
import NonlinearBKNMorphism.Cohomology.Transgression.WeightedFiber
import NonlinearBKNMorphism.Analysis.Integration.HorizontalTrace

/-!
# The transgressed comoment as an integral of covectors

A fixed local trivialization is used only for the regularity of the
one-form. To compute its exterior derivative we may change to either
of two moving parametrizations. They need not agree with one another
or with the fixed trivialization.
-/

noncomputable section
namespace NonlinearBKNMorphism.Transgression

open MeasureTheory Filter Topology Coupling Bochner
open scoped Manifold

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

section Integral

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [CompactSpace X]
    {ν : Measure X} [IsFiniteMeasureOnCompacts ν] [FiniteDimensional ℝ B]

/-- Joint continuity of the weighted potential and its base derivative
in a local trivialization implies C¹ regularity of its fiber integral. -/
theorem integral_covector_smooth {U : Set B} (ho : IsOpen U) {x : B} (hx : x ∈ U)
    {f : B → X → B →L[ℝ] ℝ}
    (hc : ContinuousOn f.uncurry (U ×ˢ Set.univ))
    (hd : ∀ a, DifferentiableOn ℝ (fun y => f y a) U)
    (hD : ContinuousOn (fun p : B × X => fderiv ℝ (fun y => f y p.2) p.1)
      (U ×ˢ Set.univ)) :
    ContDiffAt ℝ 1 (fun y => ∫ a, f y a ∂ν) x := by
  let D (y : B) (a : X) := fderiv ℝ (fun z => f z a) y
  refine contDiffAt_one_iff.mpr ⟨fun y => ∫ a, D y a ∂ν, U, ho.mem_nhds hx, ?_, ?_⟩
  · let _ := ho.locallyCompactSpace
    let G (y : U) (a : X) := D y a
    have hg : Continuous G.uncurry :=
      hD.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        (fun p => ⟨p.1.property,Set.mem_univ _⟩)
    have hi := continuous_parametric_integral_of_continuous (f := G) (μ := ν)
      hg (isCompact_univ (X := X))
    rw [Measure.restrict_univ] at hi
    exact continuousOn_iff_continuous_domRestrict.mpr hi
  · intro y hy
    have h := hasFDerivAt_integral_of_continuousOn_fderiv (μ := ν) (F := f)
      (ho.mem_nhds hy) isCompact_univ MeasurableSet.univ
      (isCompact_univ.measure_ne_top (μ := ν)) (Set.Subset.refl _) hc (fun a _ => hd a) hD
    rw [Measure.restrict_univ] at h
    exact h

end Integral

variable [MeasurableSpace B] [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace B S]
    {μ : Measure S} {da : Measure B} {n k : ℕ}
    {A : VolumeAtlas μ da} {g : Balanced A n}
    {Y : S → Type*} [∀ s, MeasurableSpace (Y s)] [∀ s, TopologicalSpace (Y s)]
    {ν : (s : S) → Measure (Y s)}

/-- A local trivialization at the point s. The continuous density is
measured against the volume on the single reference fiber. -/
structure CovectorPatch (ν : (s : S) → Measure (Y s))
    (h : (s : S) → Y s → B →L[ℝ] ℝ) (c : OpenPartialHomeomorph S B) (x : B) where
  U : Set B
  openSet : IsOpen U
  center : x ∈ U
  f : B → Y (c.symm x) → B →L[ℝ] ℝ
  identifies : ∀ y ∈ U, ∃ (e : Y (c.symm x) ≃ᵐ Y (c.symm y)) (r : Y (c.symm x) → NNReal),
    Continuous r ∧ MeasurePreserving e ((ν (c.symm x)).withDensity fun z => r z) (ν (c.symm y)) ∧
    ∀ z, f y z = r z • h (c.symm y) (e z)
  regular : ContinuousOn f.uncurry (U ×ˢ Set.univ)
  diff : ∀ a, DifferentiableOn ℝ (fun y => f y a) U
  derivative : ContinuousOn (fun p : B × Y (c.symm x) => fderiv ℝ (fun y => f y p.2) p.1)
    (U ×ˢ Set.univ)

variable [∀ s, OpensMeasurableSpace (Y s)] [∀ s, CompactSpace (Y s)]
    [∀ s, IsFiniteMeasureOnCompacts (ν s)] [FiniteDimensional ℝ B]

omit [MeasurableSpace B] [MeasurableSpace S] [ChartedSpace B S] in
theorem CovectorPatch.smooth {h : (s : S) → Y s → B →L[ℝ] ℝ}
    {c : OpenPartialHomeomorph S B} {x : B} (P : CovectorPatch ν h c x) :
    ContDiffAt ℝ 1 (fun y => ∫ z, h (c.symm y) z ∂ν (c.symm y)) x := by
  apply (integral_covector_smooth (ν := ν (c.symm x))
    P.openSet P.center P.regular P.diff P.derivative).congr_of_eventuallyEq
  filter_upwards [P.openSet.mem_nhds P.center] with y hy
  obtain ⟨e,r,hr,hp,hf⟩ := P.identifies y hy
  rw [← hp.integral_comp' (h (c.symm y)), integral_withDensity_eq_integral_smul hr.measurable]
  exact integral_congr_ae (Eventually.of_forall fun z => (hf z).symm)

/-- The pointwise integrand of the transgressed comoment. The values
on the chosen base frame agree on overlaps. The frame may vary
discontinuously since no derivative is taken of a frame vector. -/
structure FiberComoment (g : Balanced A n) (ν : (s : S) → Measure (Y s)) where
  h : Fin A.count → (s : S) → Y s → B →L[ℝ] ℝ
  continuous : ∀ i s, s ∈ (A.patch i).chart.source → Continuous (h i s)
  patch : ∀ i x, x ∈ (A.patch i).chart.target → CovectorPatch ν (h i) (A.patch i).chart x
  U : (s : S) → Fin n → TangentSpace 𝓘(ℝ,B) s
  W : (s : S) → Fin n → TangentSpace 𝓘(ℝ,B) s
  v : ∀ i s, s ∈ (A.patch i).chart.source → ∀ r,
    A.coordVector (fun t => U t r) i s = g.v i s r
  w : ∀ i s, s ∈ (A.patch i).chart.source → ∀ r,
    A.coordVector (fun t => W t r) i s = g.w i s r
  p : (s : S) → Fin n → Y s → ℝ
  q : (s : S) → Fin n → Y s → ℝ
  first : ∀ i s, s ∈ (A.patch i).chart.source → ∀ r z, h i s z (g.v i s r) = p s r z
  second : ∀ i s, s ∈ (A.patch i).chart.source → ∀ r z, h i s z (g.w i s r) = q s r z

namespace FiberComoment

variable (a : FiberComoment g ν)

def balance : HorizontalBalance A B A.dim a.U a.W where
  b := A.basis
  D := g.D
  v := g.v
  w := g.w
  smooth := g.smooth
  closed := g.closed
  inverse i s hs T := by
    simp only [a.v i s hs, a.w i s hs]
    exact g.inverse i s hs T

/-- Integrate the covectors themselves before evaluating them on either
member of the real pair of coordinate directions. -/
def form : a.balance.Form where
  α i y := ∫ z, a.h i ((A.patch i).chart.symm y) z ∂ν ((A.patch i).chart.symm y)
  smooth i y hy := (a.patch i y hy).smooth
  p s r := ∫ z, a.p s r z ∂ν s
  q s r := ∫ z, a.q s r z ∂ν s
  first i s hs r := by
    rw [(A.patch i).chart.left_inv hs, ContinuousLinearMap.integral_apply
      ((a.continuous i s hs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact integral_congr_ae (Eventually.of_forall (a.first i s hs r))
  second i s hs r := by
    rw [(A.patch i).chart.left_inv hs, ContinuousLinearMap.integral_apply
      ((a.continuous i s hs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact integral_congr_ae (Eventually.of_forall (a.second i s hs r))

def beta : Primitive g :=
  ⟨a.form.α, a.form.smooth, a.form.field, a.form.dual⟩

theorem beta_apply (i : Fin A.count) (y : B) (hy : y ∈ (A.patch i).chart.target) (w : B) :
    let s := (A.patch i).chart.symm y
    a.beta.α i y w = ∫ z, a.h i s z w ∂ν s := by
  let s := (A.patch i).chart.symm y
  exact ContinuousLinearMap.integral_apply
    ((a.continuous i s ((A.patch i).chart.map_target hy)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) w

end FiberComoment

variable {V E L : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [LieRing L] [LieAlgebra ℂ L] [Module ℝ L]
    {c : (s : S) → Fin n → Y s → Components E}

namespace FiberComoment

variable (a : FiberComoment g ν)

def linePoint (A : VolumeAtlas μ da) (i : Fin A.count) (s : S) (v : B) (t : ℝ) : S :=
  (A.patch i).chart.symm ((A.patch i).chart s + t • v)

/-- The map to the moving fiber carries the pulled-back symplectic
volume to its given measure and evaluates the transported potential.
Both tests precede fiber integration. -/
def Carries (i : Fin A.count) (s : S) (v w : B)
    {D K : Y s → E} {m : Y s → ℝ} (T : Transported V k D K m) : Prop :=
  ∀ᶠ t in 𝓝 (0 : ℝ), ∃ e : Y s ≃ᵐ Y (linePoint A i s v t),
    MeasurePreserving e ((ν s).withDensity
      fun z => ENNReal.ofReal ((T.chart z).jet.density t)) (ν (linePoint A i s v t)) ∧
    ∀ z, T.H z (t,(T.chart z).corrected (t,0)) =
      a.h i (linePoint A i s v t) (e z) w

variable {a}

theorem Carries.line {i : Fin A.count} {s : S} {v w : B}
    {D K : Y s → E} {m : Y s → ℝ} {T : Transported V k D K m} [ChartedSpace V (Y s)]
    (h : a.Carries i s v w T) (hs : s ∈ (A.patch i).chart.source) (hc : T.Coherent) :
    T.variation.beta (ν s) =ᶠ[𝓝 (0 : ℝ)] a.beta.line i s v w := by
  have hl : ∀ᶠ t in 𝓝 (0 : ℝ),
      (A.patch i).chart s + t • v ∈ (A.patch i).chart.target := by
    have ht : Tendsto (fun t : ℝ => (A.patch i).chart s + t • v) (𝓝 0)
        (𝓝 ((A.patch i).chart s)) := by
      simpa [ContinuousAt] using!
        (continuous_const.add (continuous_id.smul continuous_const) :
          Continuous (fun t : ℝ => (A.patch i).chart s + t • v)).continuousAt (x := 0)
    exact ht.eventually ((A.patch i).chart.open_target.eventually_mem ((A.patch i).chart.map_source hs))
  filter_upwards [h, hl, hc.positive, hc.regular.volume.slices] with t ht hy hpos hsmooth
  obtain ⟨e,hp,he⟩ := ht
  have hmeas : Measurable (fun z => ENNReal.ofReal ((T.chart z).jet.density t)) :=
    hsmooth.measurable.ennreal_ofReal
  rw [Primitive.line, a.beta_apply i _ hy]
  change _ = ∫ z, a.h i (linePoint A i s v t) z w ∂ν (linePoint A i s v t)
  rw [← hp.integral_comp'
    (fun y => a.h i (linePoint A i s v t) y w),
    integral_withDensity_eq_integral_toReal_smul hmeas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with z
  change T.H z (t,(T.chart z).corrected (t,0)) * (T.chart z).jet.density t = _
  rw [he, ENNReal.toReal_ofReal (hpos z).le, smul_eq_mul, mul_comm]

end FiberComoment

/-- The two transports are related to the same family of Hamiltonians
and to the same volume on every fiber. -/
structure MovingFamily (V L : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [∀ s, ChartedSpace V (Y s)] [LieRing L] [LieAlgebra ℂ L] [Module ℝ L] (k : ℕ)
    (a : FiberComoment g ν) (c : (s : S) → Fin n → Y s → Components E) where
  pair : ∀ i s, s ∈ (A.patch i).chart.source → ∀ r, MovingPair V L k (c s r)
  first : ∀ i s hs r, a.Carries i s (g.v i s r) (g.w i s r) (pair i s hs r).P
  second : ∀ i s hs r, a.Carries i s (g.w i s r) (g.v i s r) (pair i s hs r).Q
  comoment : ∀ i s hs r y, let d := (pair i s hs r).d y
    a.p s r y = d.μ d.kx ∧ a.q s r y = d.μ d.ky

namespace MovingFamily

variable [∀ s, ChartedSpace V (Y s)] {a : FiberComoment g ν}
    (T : MovingFamily V L k a c)

/-- Evaluation of the constructed one-form on a frame pair gives the
two original integrated comoments, without differentiating the frame. -/
theorem beta_on_frame (i : Fin A.count) (s : S) (hs : s ∈ (A.patch i).chart.source)
    (r : Fin n) :
    a.beta.α i ((A.patch i).chart s) (g.v i s r) =
      (∫ y, let d := (T.pair i s hs r).d y; d.μ d.kx ∂ν s) ∧
    a.beta.α i ((A.patch i).chart s) (g.w i s r) =
      (∫ y, let d := (T.pair i s hs r).d y; d.μ d.ky ∂ν s) := by
  constructor
  · exact (a.form.first i s hs r).trans (integral_congr_ae
      (Eventually.of_forall fun y => (T.comoment i s hs r y).1))
  · exact (a.form.second i s hs r).trans (integral_congr_ae
      (Eventually.of_forall fun y => (T.comoment i s hs r y).2))

def toCharts : BetaCharts V L k ν c a.beta where
  pair i s hs r := (T.pair i s hs r).toParallel
  first i s hs r := (T.first i s hs r).line hs (T.pair i s hs r).pCharts
  second i s hs r := (T.second i s hs r).line hs (T.pair i s hs r).qCharts

/-- The mixed-curvature identity with the primitive built by integration
of the given potentials. In particular it also applies to zero-dimensional
unramified fibers. -/
theorem moving_trace_curvature (i : Fin A.count) (s : S) (hs : s ∈ (A.patch i).chart.source) :
    energyDifference ν c s = -2 * a.beta.trace i s +
      2 * ∑ r, ∫ y, let d := (T.pair i s hs r).d y; d.μ (diag (d.pseudoPrime - d.pseudoDouble)) ∂ν s :=
  T.toCharts.trace_curvature i s hs

theorem moving_flat_to_higgs [OpensMeasurableSpace S] [BorelSpace B]
    [Measure.IsAddHaarMeasure da] [∀ s, (ν s).IsOpenPosMeasure]
    (h : ∀ i s hs r y, let d := (T.pair i s hs r).d y; d.Preserves ∧ d.pseudoDouble = 0)
    (hf : ∀ s r y, (c s r y).IsFlat) : ∀ s r y, (c s r y).IsHiggs :=
  T.toCharts.flat_to_higgs h hf

end MovingFamily

end NonlinearBKNMorphism.Transgression
