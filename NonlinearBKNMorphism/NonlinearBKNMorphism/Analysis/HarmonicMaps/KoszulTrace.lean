import NonlinearBKNMorphism.Analysis.HarmonicMaps.CompactDivergence

/-!
Li–Sheng, §5, harmonic maps to the Mabuchi space. We use the graph
coordinates and the first-kind covariant derivative of
ImmersionSecondFormNormality. Only its restriction to actual velocities
is used. No inverse of the degenerate ambient graph pairing is taken.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
variable {d : ℕ}

abbrev Joint (d : ℕ) := Rn (d+1)

def timeAxis (d : ℕ) : Joint d := Fin.cons (1 : ℝ) (0 : Rn d)

def hor : Rn d →L[ℝ] Joint d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => Fin.cons (0 : ℝ) z
      map_add' := by
        intro u v
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_smul' := by
        intro t u
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp }

def tm : Joint d →L[ℝ] ℝ :=
  { toFun := fun p => p 0
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := continuous_apply _ }

def spatial : Joint d →L[ℝ] Rn d :=
  { toFun := fun p i => p i.succ
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := continuous_pi fun i => continuous_apply i.succ }

@[simp] lemma tm_hor (z : Rn d) : tm (hor z) = 0 := rfl
@[simp] lemma tm_time (d : ℕ) : tm (timeAxis d) = 1 := rfl
@[simp] lemma spatial_hor (z : Rn d) : spatial (hor z) = z := by
  funext i
  change (Fin.cons (0 : ℝ) z : Joint d) i.succ = z i
  simp
@[simp] lemma spatial_time (d : ℕ) : spatial (timeAxis d) = 0 := by
  funext i
  change (Fin.cons (1 : ℝ) (0 : Rn d) : Joint d) i.succ = 0
  simp

def point (t : ℝ) (z : Rn d) : Joint d := hor z + t • timeAxis d

@[simp] lemma point_zero (z : Rn d) : point 0 z = hor z := by simp [point]
@[simp] lemma tm_point (t : ℝ) (z : Rn d) : tm (point t z) = t := by simp [point,smul_eq_mul]
@[simp] lemma spatial_point (t : ℝ) (z : Rn d) : spatial (point t z) = z := by simp [point]

lemma alongTime {z : Rn d} {P : Joint d → Prop} (h : ∀ᶠ p in 𝓝 (hor z), P p) :
    ∀ᶠ t in 𝓝 (0 : ℝ), P (point t z) := by
  have hc : Continuous (fun t : ℝ => point t z) := by dsimp [point]; fun_prop
  have ht := hc.continuousAt (x := (0 : ℝ)) |>.tendsto
  rw [point_zero] at ht
  exact ht.eventually h

lemma restrictCov {E D B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (T : B →L[ℝ] RealBil B) (F : D → B) (L : E →L[ℝ] D) (x : E)
    (hf : ∀ᶠ y in 𝓝 (L x), ContDiffAt ℝ ∞ F y) (a b : E) :
    covariantFlat T (F ∘ L) x a b = covariantFlat T F (L x) (L a) (L b) := by
  let R : (D →L[ℝ] B) →L[ℝ] E →L[ℝ] B := (ContinuousLinearMap.compL ℝ E D B).flip L
  have he : fderiv ℝ (F ∘ L) =ᶠ[𝓝 x] R ∘ (fderiv ℝ F) ∘ L := by
    filter_upwards [L.continuous.continuousAt.tendsto.eventually hf] with y hy
    exact (((hy.differentiableAt (by simp)).hasFDerivAt).comp y L.hasFDerivAt).fderiv
  have hd : DifferentiableAt ℝ (fderiv ℝ F) (L x) :=
    (hf.self_of_nhds.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h2 : fderiv ℝ (fderiv ℝ (F ∘ L)) x =
      R.comp ((fderiv ℝ (fderiv ℝ F) (L x)).comp L) := by
    rw [he.fderiv_eq]
    exact (R.hasFDerivAt.comp x (hd.hasFDerivAt.comp x L.hasFDerivAt)).fderiv
  unfold covariantFlat
  rw [he.eq_of_nhds,h2] <;> rfl

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Cn m) Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [IsFiniteMeasure μ] {K : KahlerData m Y μ}

/-- Pullback of the normalized Mabuchi metric to the space-time plot. -/
def gram (q : Joint d → H0 K) (a b : Joint d) :=
  plotPair (mabuchi μ) (liftPlot q) a b

def vertical (q : Joint d → H0 K) (z : Rn d) : GraphCoord Y :=
  fderiv ℝ (liftPlot q) (hor z) (timeAxis d)

def alpha (q : Joint d → H0 K) (b z : Rn d) : ℝ :=
  gram q (hor b) (timeAxis d) (hor z)

def timeChange (q : Joint d → H0 K) (z a b : Rn d) : ℝ :=
  fderiv ℝ (gram q (hor a) (hor b)) (hor z) (timeAxis d)

def koszul (q : Joint d → H0 K) (z a b : Rn d) : ℝ :=
  (2 : ℝ)⁻¹ * (fderiv ℝ (alpha q b) z a + fderiv ℝ (alpha q a) z b - timeChange q z a b)

private lemma smoothLinearComp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {u : Joint d → E} {p : Joint d}
    (hu : ContDiffAt ℝ ∞ u p) :
    ContDiffAt ℝ ∞ (fun y => L (u y)) p := by
  have hL : ContDiffAt ℝ ∞ L (u p) := L.contDiff.contDiffAt
  exact hL.comp p hu

lemma gramSmooth {q : Joint d → H0 K} {p : Joint d} (hq : SmoothPlotAt q p)
    (a b : Joint d) : ContDiffAt ℝ ∞ (gram q a b) p := by
  have h : ContDiffAt ℝ ∞ (fun y => mabuchi μ (liftPlot q y)) p :=
    smoothLinearComp (E := GraphCoord Y) (F := RealBil (GraphCoord Y))
      (mabuchi μ) hq.1
  exact (h.clm_apply (dirSmooth hq.1 a)).clm_apply (dirSmooth hq.1 b)

lemma alphaSmooth {q : Joint d → H0 K} {z : Rn d} (hq : SmoothPlotAt q (hor z))
    (b : Rn d) : ContDiffAt ℝ ∞ (alpha q b) z :=
  (gramSmooth hq (hor b) (timeAxis d)).comp z hor.contDiff.contDiffAt

lemma alphaDeriv {q : Joint d → H0 K} {z : Rn d} (hq : SmoothPlotAt q (hor z))
    (a b : Rn d) : fderiv ℝ (alpha q b) z a =
      fderiv ℝ (gram q (hor b) (timeAxis d)) (hor z) (hor a) := by
  have h := ((gramSmooth hq (hor b) (timeAxis d)).differentiableAt (by simp)).hasFDerivAt
  exact congrArg (fun L : Rn d →L[ℝ] ℝ => L a) (h.comp z hor.hasFDerivAt).fderiv

lemma koszul_eq {q : Joint d → H0 K} {z : Rn d}
    (hq : ∀ᶠ p in 𝓝 (hor z), SmoothPlotAt q p) (a b : Rn d) :
    covariantFlat (mabuchi μ) (liftPlot (q ∘ hor)) z a b (vertical q z) =
      koszul q z a b := by
  have he := restrictCov (mabuchi μ) (liftPlot q) hor z (hq.mono fun _ h => h.1) a b
  change covariantFlat (mabuchi μ) ((liftPlot q) ∘ hor) z a b (vertical q z) = _
  rw [he]
  have h : 2 * covariantFlat (mabuchi μ) (liftPlot q) (hor z) (hor a) (hor b)
      (vertical q z) = fderiv ℝ (alpha q b) z a + fderiv ℝ (alpha q a) z b -
        timeChange q z a b := by
    rw [alphaDeriv hq.self_of_nhds,alphaDeriv hq.self_of_nhds]
    exact mabuchiKoszul hq.self_of_nhds (hor a) (hor b) (timeAxis d)
  unfold koszul
  rw [← h]
  ring

lemma spatialPair {q : Joint d → H0 K} {z : Rn d} (hq : SmoothPlotAt q (hor z))
    (b : Rn d) : mabuchi μ (liftPlot (q ∘ hor) z)
      (fderiv ℝ (liftPlot (q ∘ hor)) z b) (vertical q z) = alpha q b z := by
  have h := ((hq.1.differentiableAt (by simp)).hasFDerivAt.comp z hor.hasFDerivAt).fderiv
  change mabuchi μ (liftPlot q (hor z)) (fderiv ℝ ((liftPlot q) ∘ hor) z b) _ = _
  rw [h] <;> rfl

private lemma traceAlgebra {ι : Type*} [Fintype ι]
    (r : ℝ) (hr : r ≠ 0) (g h B D : ι → ι → ℝ) (u : ι → ℝ)
    (hs : ∀ a b, g a b = g b a) :
    r⁻¹ * (∑ a, ∑ b, (h a b * u b + r * g a b * B a b)) =
      (∑ a, ∑ b, g a b * ((2 : ℝ)⁻¹ * D a b)) +
      ∑ a, ∑ b, (g a b * ((2 : ℝ)⁻¹ * (B a b + B b a - D a b)) +
        (r⁻¹ * h a b) * u b) := by
  let W := fun a b => g a b * (B a b - B b a) / 2
  have hw : (∑ a, ∑ b, W a b) = 0 := by
    have he : (∑ a, ∑ b, W a b) = -(∑ a, ∑ b, W a b) := by
      calc
        _ = ∑ b, ∑ a, W a b := Finset.sum_comm
        _ = _ := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro b _
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro a _
          dsimp [W]
          rw [hs a b]
          ring
    linarith
  calc
    _ = ∑ a, ∑ b, (g a b * ((2 : ℝ)⁻¹ * D a b) +
        (g a b * ((2 : ℝ)⁻¹ * (B a b + B b a - D a b)) +
          (r⁻¹ * h a b) * u b) + W a b) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      dsimp [W]
      field_simp
      <;> ring
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [hw,add_zero]

namespace MetricAtlas
variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {σ : Measure S} (A : MetricAtlas d σ)

def coefficient (i : S) (a b : Fin d) (z : Rn d) := A.rho i z * A.g i z a b

def energy (i : S) (q : Joint d → H0 K) (z : Rn d) (t : ℝ) : ℝ :=
  ∑ a, ∑ b, A.g i z a b * ((2 : ℝ)⁻¹ * gram q (hor (axis a)) (hor (axis b)) (point t z))

def rate (i : S) (q : Joint d → H0 K) (z : Rn d) : ℝ :=
  ∑ a, ∑ b, A.g i z a b * ((2 : ℝ)⁻¹ * timeChange q z (axis a) (axis b))

/-- The trace of the lowered covariant Hessian. In the divergence-form
Laplace–Beltrami convention the first-order source correction is
ρ⁻¹ ∂ₐ(ρ gᵃᵇ) df(∂ᵦ). This formula also defines the weak Riemannian
cotangent on the normalized space of potentials. -/
def chartTension (i : S) (f : Rn d → H0 K) (z : Rn d) : GraphCoord Y →L[ℝ] ℝ :=
  ∑ a, ∑ b, (A.g i z a b •
    covariantFlat (mabuchi μ) (liftPlot f) z (axis a) (axis b) +
    ((A.rho i z)⁻¹ * fderiv ℝ (A.coefficient i a b) z (axis a)) •
      mabuchi μ (liftPlot f z) (fderiv ℝ (liftPlot f) z (axis b)))

def value (i : S) (q : Joint d → H0 K) (z : Rn d) : ℝ :=
  ∑ a, ∑ b, (A.g i z a b * koszul q z (axis a) (axis b) +
    ((A.rho i z)⁻¹ * fderiv ℝ (A.coefficient i a b) z (axis a)) * alpha q (axis b) z)

def flux (q : S → Joint d → H0 K) : Current S d :=
  fun i a z => ∑ b, A.coefficient i a b z * alpha (q i) (axis b) z

lemma chartTension_congr (i : S) {f g : Rn d → H0 K} {z : Rn d}
    (he : f =ᶠ[𝓝 z] g) : A.chartTension i f z = A.chartTension i g z := by
  have h : liftPlot f =ᶠ[𝓝 z] liftPlot g := he.mono fun _ h => congrArg H0.coord h
  simp only [chartTension,covariantFlat,h.eq_of_nhds,h.fderiv_eq,h.fderiv.fderiv_eq]

lemma value_eq (i : S) {q : Joint d → H0 K} {z : Rn d}
    (hq : ∀ᶠ p in 𝓝 (hor z), SmoothPlotAt q p) :
    A.value i q z = A.chartTension i (q ∘ hor) z (vertical q z) := by
  simp only [value,chartTension,ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,koszul_eq hq,spatialPair hq.self_of_nhds]

lemma value_congr (i : S) {p q : Joint d → H0 K} {z : Rn d}
    (h : ∀ᶠ y in 𝓝 (hor z), ∀ a b, gram p a b y = gram q a b y) :
    A.value i p z = A.value i q z := by
  have e (a b : Joint d) : gram p a b =ᶠ[𝓝 (hor z)] gram q a b :=
    h.mono fun _ hy => hy a b
  have ea (b : Rn d) : alpha p b =ᶠ[𝓝 z] alpha q b :=
    hor.continuous.continuousAt.tendsto.eventually (e (hor b) (timeAxis d))
  unfold value
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  unfold koszul timeChange
  rw [(ea (axis b)).fderiv_eq, (ea (axis a)).fderiv_eq,
    (e (hor (axis a)) (hor (axis b))).fderiv_eq,
    (ea (axis b)).eq_of_nhds]

lemma energy_has (i : S) {q : Joint d → H0 K} {z : Rn d}
    (hq : SmoothPlotAt q (hor z)) : HasDerivAt (A.energy i q z) (A.rate i q z) 0 := by
  unfold energy rate
  apply dSum
  intro a
  apply dSum
  intro b
  have h := dirHas ((gramSmooth hq (hor (axis a)) (hor (axis b))).differentiableAt
    (by simp)) (timeAxis d)
  exact (h.const_mul ((2 : ℝ)⁻¹)).const_mul (A.g i z a b)

lemma rateSmooth (i : S) {q : Joint d → H0 K} {z : Rn d}
    (hz : z ∈ (A.c i).target) (hq : SmoothPlotAt q (hor z)) :
    ContDiffAt ℝ ∞ (A.rate i q) z := by
  unfold rate
  apply cdSum
  intro a
  apply cdSum
  intro b
  have h := dirSmooth (gramSmooth hq (hor (axis a)) (hor (axis b))) (timeAxis d)
  exact (A.smooth i z hz a b).mul
    ((contDiffAt_const (c := (2 : ℝ)⁻¹)).mul (h.comp z hor.contDiff.contDiffAt))

lemma fluxSmooth {q : S → Joint d → H0 K}
    (hq : ∀ i z, z ∈ (A.c i).target → SmoothPlotAt (q i) (hor z)) :
    A.SmoothCurrent (A.flux q) := by
  intro i a z hz
  unfold flux
  apply cdSum
  intro b
  exact ((A.rho_smooth i z hz).mul (A.smooth i z hz a b)).mul
    (alphaSmooth (hq i z hz) (axis b))

/-- The covariant product rule, after tracing in the source coordinates. -/
theorem traceIdentity (q : S → Joint d → H0 K) (i : S) (z : Rn d)
    (hz : z ∈ (A.c i).target) (hq : SmoothPlotAt (q i) (hor z)) :
    A.divAt (A.flux q) i z = A.rate i (q i) z + A.value i (q i) z := by
  let h := fun a b => fderiv ℝ (A.coefficient i a b) z (axis a)
  let B := fun a b => fderiv ℝ (alpha (q i) (axis b)) z (axis a)
  let D := fun a b => timeChange (q i) z (axis a) (axis b)
  let u := fun b => alpha (q i) (axis b) z
  have dc (a b : Fin d) : ContDiffAt ℝ ∞ (A.coefficient i a b) z :=
    (A.rho_smooth i z hz).mul (A.smooth i z hz a b)
  have df (a : Fin d) : fderiv ℝ (A.flux q i a) z (axis a) =
      ∑ b, (h a b * u b + A.rho i z * A.g i z a b * B a b) := by
    unfold flux
    rw [dirSum (f := fun b y => A.coefficient i a b y * alpha (q i) (axis b) y)
      (fun b => (dc a b).mul (alphaSmooth hq (axis b)))]
    apply Finset.sum_congr rfl
    intro b _
    exact dirMul ((dc a b).differentiableAt (by simp))
      ((alphaSmooth hq (axis b)).differentiableAt (by simp)) _
  unfold divAt
  simp only [df]
  exact traceAlgebra (A.rho i z) (A.rho_pos i z hz).ne' (A.g i z) h B D u (A.symm i z hz)

end MetricAtlas
end ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
end
