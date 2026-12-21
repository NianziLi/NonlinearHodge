import NonlinearBKNMorphism.Analysis.HarmonicMaps.KoszulTrace

/-!
Li–Sheng, §5. Descent of the differentiated density and of the pairing
with the tension, followed by integration on the base. All integrability
arguments concern compactly supported first variations.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet

namespace MetricAtlas
variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {σ : Measure S}
  {d : ℕ} (A : MetricAtlas d σ)
  {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Cn m) Y]
  [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [IsFiniteMeasure μ] {K : KahlerData m Y μ}

def tr (i j : S) := (A.c j) ∘ (A.c i).symm

def Matches (q : S → Joint d → H0 K) : Prop :=
  ∀ i j s, s ∈ (A.c i).source → s ∈ (A.c j).source →
    let x := A.c i s
    let y := A.c j s
    let L := fderiv ℝ (A.tr i j) x
    (∀ᶠ t in 𝓝 (0 : ℝ), ∀ a b, gram (q i) (hor a) (hor b) (point t x) =
      gram (q j) (hor (L a)) (hor (L b)) (point t y)) ∧
    ∀ b, alpha (q i) b x = alpha (q j) (L b) y

variable {q : S → Joint d → H0 K}

lemma changeAt (i j s : S) (hi : s ∈ (A.c i).source) (hj : s ∈ (A.c j).source) :
    ContDiffAt ℝ ∞ (A.tr i j) (A.c i s) := by
  apply A.change i j _ ((A.c i).map_source hi)
  rwa [(A.c i).left_inv hi]

lemma energy_agree (hm : A.Matches q) (i j s : S)
    (hi : s ∈ (A.c i).source) (hj : s ∈ (A.c j).source) :
    A.energy i (q i) (A.c i s) =ᶠ[𝓝 (0 : ℝ)] A.energy j (q j) (A.c j s) := by
  filter_upwards [(hm i j s hi hj).1] with t ht
  let p := point t (A.c j s)
  let H := mabuchi μ (liftPlot (q j) p)
  let D := (fderiv ℝ (liftPlot (q j)) p).comp hor
  let B : RealBil (Rn d) := ((H.comp D).flip.comp D).flip
  refine Eq.trans ?_ (A.traceChange i j s hi hj ((2 : ℝ)⁻¹ • B))
  unfold energy
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [ht]
  <;> rfl

lemma pull_deriv {u : S → ℝ} (hu : A.Smooth u) (i j s : S)
    (hi : s ∈ (A.c i).source) (hj : s ∈ (A.c j).source) :
    fderiv ℝ (A.pull i u) (A.c i s) =
      (fderiv ℝ (A.pull j u) (A.c j s)).comp (fderiv ℝ (A.tr i j) (A.c i s)) := by
  have he : A.pull i u =ᶠ[𝓝 (A.c i s)] (A.pull j u) ∘ A.tr i j := by
    filter_upwards [A.pullNear hi ((A.c j).open_source.mem_nhds hj)] with z hz
    exact congrArg u ((A.c j).left_inv hz).symm
  have ht : A.tr i j (A.c i s) = A.c j s := congrArg (A.c j) ((A.c i).left_inv hi)
  have hd : DifferentiableAt ℝ (A.pull j u) (A.tr i j (A.c i s)) := by
    rw [ht]
    exact (hu j _ ((A.c j).map_source hj)).differentiableAt (by simp)
  rw [he.fderiv_eq,fderiv_comp _ hd ((A.changeAt i j s hi hj).differentiableAt (by simp)),ht]

lemma act_flux (q : S → Joint d → H0 K) (i s : S) (hi : s ∈ (A.c i).source)
    (u : S → ℝ) : A.act (A.flux q) i u s =
    ∑ a, ∑ b, A.g i (A.c i s) a b *
      (fderiv ℝ (A.pull i u) (A.c i s) (axis a) * alpha (q i) (axis b) (A.c i s)) := by
  have hr := (A.rho_pos i _ ((A.c i).map_source hi)).ne'
  simp only [act,Set.indicator_of_mem hi,rawAct,flux,coefficient,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  field_simp
  <;> ring

lemma flux_compatible (hm : A.Matches q) : A.Compatible (A.flux q) := by
  intro i j s hi hj u hu
  rw [A.act_flux q i s hi u,A.act_flux q j s hj u]
  let y := A.c j s
  let H := mabuchi μ (liftPlot (q j) (hor y))
  let D := (fderiv ℝ (liftPlot (q j)) (hor y)).comp hor
  let w := vertical (q j) y
  let B : RealBil (Rn d) := (fderiv ℝ (A.pull j u) y).smulRight ((H.flip w).comp D)
  refine Eq.trans ?_ (A.traceChange i j s hi hj B)
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [A.pull_deriv hu i j s hi hj,(hm i j s hi hj).2]
  <;> rfl

variable [T2Space S] [BorelSpace S] [IsFiniteMeasureOnCompacts σ] [σ.IsOpenPosMeasure]

/-- The two descended functions are constructed from chart expressions.
The second is identified with the lowered covariant trace by traceIdentity. -/
theorem descend (q : S → Joint d → H0 K)
    (hq : ∀ i z, z ∈ (A.c i).target → SmoothPlotAt (q i) (hor z))
    (hm : A.Matches q) {B : Set S} (hB : IsCompact B)
    (ho : ∀ i z, z ∈ (A.c i).target → (A.c i).symm z ∉ B →
      A.rate i (q i) z = 0 ∧ ∀ b, alpha (q i) b z = 0) :
    ∃ u v : S → ℝ, Continuous u ∧ Continuous v ∧
      HasCompactSupport u ∧ HasCompactSupport v ∧ Integrable u σ ∧ Integrable v σ ∧
      (∀ i s, s ∈ (A.c i).source →
        HasDerivAt (A.energy i (q i) (A.c i s)) (u s) 0 ∧
          A.value i (q i) (A.c i s) = v s) ∧ (∫ s, u s ∂σ) = -(∫ s, v s ∂σ) := by
  let P := A.flux q
  have hp : A.SmoothCurrent P := A.fluxSmooth hq
  have hc : A.Compatible P := A.flux_compatible hm
  have hoff : ∀ i z, z ∈ (A.c i).target → (A.c i).symm z ∉ B → ∀ a, P i a z = 0 := by
    intro i z hz hn a
    simp only [P,flux,(ho i z hz hn).2,mul_zero,Finset.sum_const_zero]
  obtain ⟨dc,dz,di⟩ := A.integral_divergence hp hc hB hoff
  let u := fun s => A.rate s (q s) (A.c s s)
  let v := fun s => A.divergence P s - u s
  have eq (i s : S) (hs : s ∈ (A.c i).source) : u s = A.rate i (q i) (A.c i s) := by
    have h1 := A.energy_has s (hq s _ ((A.c s).map_source (A.center s)))
    have h2 := A.energy_has i (hq i _ ((A.c i).map_source hs))
    have e := A.energy_agree hm s i s (A.center s) hs
    exact h1.deriv.symm.trans (e.deriv_eq.trans h2.deriv)
  have uc : Continuous u := by
    apply continuous_iff_continuousAt.mpr
    intro s
    have hs := A.center s
    have ht := (A.c s).map_source hs
    have h := (A.rateSmooth s ht (hq s _ ht)).continuousAt.comp ((A.c s).continuousAt hs)
    apply germContinuous h
    filter_upwards [(A.c s).open_source.mem_nhds hs] with x hx
    exact (eq s x hx).symm
  have uz : Off B u := by
    intro s hs
    have h := A.center s
    have hn : (A.c s).symm (A.c s s) ∉ B := by rwa [(A.c s).left_inv h]
    exact (ho s _ ((A.c s).map_source h) hn).1
  have vc : Continuous v := dc.sub uc
  have vz : Off B v := by
    intro s hs
    simp only [v,dz s hs,uz s hs,sub_zero]
  have us := compactSupport hB uz
  have vs := compactSupport hB vz
  have ui : Integrable u σ := uc.integrable_of_hasCompactSupport us
  have vi : Integrable v σ := vc.integrable_of_hasCompactSupport vs
  have din : Integrable (A.divergence P) σ :=
    dc.integrable_of_hasCompactSupport (compactSupport hB dz)
  refine ⟨u,v,uc,vc,us,vs,ui,vi,?_,?_⟩
  · intro i s hs
    have ht := (A.c i).map_source hs
    have hh := hq i _ ht
    constructor
    · rw [eq i s hs]
      exact A.energy_has i hh
    · have hd : A.divergence P s = A.divAt P i (A.c i s) :=
        A.div_agree hp hc s i s (A.center s) hs
      dsimp [v]
      rw [hd,eq i s hs]
      change _ = A.divAt (A.flux q) i (A.c i s) - _
      rw [A.traceIdentity q i _ ht hh]
      ring
  · dsimp [v]
    rw [integral_sub din ui,di]
    ring

end MetricAtlas
end ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
end
