import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Finset.Powerset
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import NonlinearBKNMorphism.Geometry.KahlerFibrations.KahlerMetricLeviCivita

/-!
Li–Sheng, arXiv:2602.13838v3, §5, the Mabuchi metric and the normality
step in the harmonic-map argument for Proposition 5.27 near line 2212.

The requested contraction is computed with the target index lowered.
The first-kind Koszul formula determines this pairing on commuting
coordinate fields. The lemma `mabuchiLeviCivitaPairing_iff` verifies its
characterization by torsion-freeness and metric compatibility on every
smooth plot. The comparison `secondFlat_of_covariantDerivative` also
identifies it with the pairing of the vector-valued covariant derivative
minus the intrinsic correction. This avoids inverting the weak Mabuchi
metric on its entire continuous dual.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality

abbrev Rn (n : ℕ) := Fin n → ℝ
abbrev Cn (m : ℕ) := Fin m → ℂ
abbrev RealBil (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  X →L[ℝ] X →L[ℝ] ℝ
abbrev Musical (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  X ≃L[ℝ] (X →L[ℝ] ℝ)

section Calculation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Christoffel coefficients of the first kind for a metric differential. -/
def firstKind (T : X →L[ℝ] RealBil X) (a b : X) : X →L[ℝ] ℝ :=
  (2 : ℝ)⁻¹ • (T a b + T b a - (T.flip a).flip b)

lemma firstKind_apply (T : X →L[ℝ] RealBil X) (a b c : X) :
    firstKind T a b c = (2 : ℝ)⁻¹ * (T a b c + T b a c - T c a b) := rfl

private lemma firstKind_symm (T : X →L[ℝ] RealBil X)
    (hs : ∀ a b c : X, T a b c = T a c b) (a b : X) :
    firstKind T a b = firstKind T b a := by
  apply ContinuousLinearMap.ext
  intro c
  rw [firstKind_apply, firstKind_apply, hs c a b,
    add_comm (T a b c) (T b a c)]

private lemma firstKind_metric (T : X →L[ℝ] RealBil X)
    (hs : ∀ a b c : X, T a b c = T a c b) (a b c : X) :
    firstKind T a b c + firstKind T a c b = T a b c := by
  rw [firstKind_apply, firstKind_apply, hs a c b]
  ring

/-- Pullback metric on fixed coordinate vector fields. -/
def plotPair (T : X →L[ℝ] RealBil X) (F : E → X) (b c z : E) : ℝ :=
  T (F z) (fderiv ℝ F z b) (fderiv ℝ F z c)

/-- The lowered derivative D_a(dF b). The ambient metric extension
in the linear coordinates is the continuous linear map T. -/
def covariantFlat (T : X →L[ℝ] RealBil X) (F : E → X) (x a b : E) :
    X →L[ℝ] ℝ :=
  T (F x) (fderiv ℝ (fderiv ℝ F) x a b) +
    firstKind T (fderiv ℝ F x a) (fderiv ℝ F x b)

private lemma covariantFlat_apply (T : X →L[ℝ] RealBil X) (F : E → X)
    (x a b : E) (c : X) :
    covariantFlat T F x a b c =
      T (F x) (fderiv ℝ (fderiv ℝ F) x a b) c +
        firstKind T (fderiv ℝ F x a) (fderiv ℝ F x b) c := rfl

private lemma differentiate_plotPair (T : X →L[ℝ] RealBil X)
    (F : E → X) (x : E) (hf : ContDiffAt ℝ ∞ F x) (a b c : E) :
    fderiv ℝ (plotPair T F b c) x a =
      T (fderiv ℝ F x a) (fderiv ℝ F x b) (fderiv ℝ F x c) +
      T (F x) (fderiv ℝ (fderiv ℝ F) x a b) (fderiv ℝ F x c) +
      T (F x) (fderiv ℝ F x b) (fderiv ℝ (fderiv ℝ F) x a c) := by
  have h₀ : DifferentiableAt ℝ F x := hf.differentiableAt (by simp)
  have h₁ : ContDiffAt ℝ 1 (fderiv ℝ F) x := hf.fderiv_right (by simp)
  have h₂ : DifferentiableAt ℝ (fderiv ℝ F) x := h₁.differentiableAt (by simp)
  have ht : HasFDerivAt (fun z => T (F z)) (T.comp (fderiv ℝ F x)) x :=
    T.hasFDerivAt.comp (𝕜 := ℝ) (f := F) x h₀.hasFDerivAt
  have hd (v : E) : HasFDerivAt (fun z => fderiv ℝ F z v)
      ((ContinuousLinearMap.apply ℝ X v).comp (fderiv ℝ (fderiv ℝ F) x)) x :=
    (ContinuousLinearMap.apply ℝ X v).hasFDerivAt.comp
      (𝕜 := ℝ) (f := fderiv ℝ F) x h₂.hasFDerivAt
  have h := (ht.clm_apply (hd b)).clm_apply (hd c)
  change fderiv ℝ (fun z : E => T (F z) (fderiv ℝ F z b)
    (fderiv ℝ F z c)) x a = _
  simpa [add_assoc, add_comm, add_left_comm] using
    congrArg (fun L : E →L[ℝ] ℝ => L a) h.fderiv

/-- Metric compatibility along the plot, proved by the product rule. -/
private lemma covariant_metric (T : X →L[ℝ] RealBil X)
    (hs : ∀ a b c : X, T a b c = T a c b)
    (F : E → X) (x : E) (hf : ContDiffAt ℝ ∞ F x) (a b c : E) :
    fderiv ℝ (plotPair T F b c) x a =
      covariantFlat T F x a b (fderiv ℝ F x c) +
      covariantFlat T F x a c (fderiv ℝ F x b) := by
  rw [differentiate_plotPair T F x hf a b c]
  simp only [covariantFlat_apply]
  rw [hs (F x) (fderiv ℝ F x b) (fderiv ℝ (fderiv ℝ F) x a c)]
  rw [← firstKind_metric T hs (fderiv ℝ F x a) (fderiv ℝ F x b)
    (fderiv ℝ F x c)]
  ring

/-- Torsion-freeness along a plot uses symmetry of its second derivative. -/
private lemma covariant_symm (T : X →L[ℝ] RealBil X)
    (hs : ∀ a b c : X, T a b c = T a c b)
    (F : E → X) (x : E) (hf : ContDiffAt ℝ ∞ F x) (a b : E) :
    covariantFlat T F x a b = covariantFlat T F x b a := by
  have h : fderiv ℝ (fderiv ℝ F) x a b = fderiv ℝ (fderiv ℝ F) x b a :=
    hf.isSymmSndFDerivAt (by simp) a b
  unfold covariantFlat
  rw [h, firstKind_symm T hs (fderiv ℝ F x a) (fderiv ℝ F x b)]

/-- The finite-dimensional metric is recorded by its musical isomorphism. -/
def metricField (G : E → Musical E) (x : E) : RealBil E :=
  (G x).toContinuousLinearMap

/-- Raising the intrinsic Koszul coefficients gives the Levi-Civita
connection on fixed coordinate vector fields. -/
def intrinsic (G : E → Musical E) (x a b : E) : E :=
  (G x).symm (firstKind (fderiv ℝ (metricField G) x) a b)

private lemma intrinsic_pair (G : E → Musical E) (x a b c : E) :
    G x (intrinsic G x a b) c = firstKind (fderiv ℝ (metricField G) x) a b c :=
  congrArg (fun l : E →L[ℝ] ℝ => l c)
    ((G x).apply_symm_apply (firstKind (fderiv ℝ (metricField G) x) a b))

/-- Lower the target index of ∇dF, subtracting the intrinsic connection. -/
def coordinateSecondFlat (T : X →L[ℝ] RealBil X) (F : E → X)
    (G : E → Musical E) (x a b : E) : X →L[ℝ] ℝ :=
  covariantFlat T F x a b - T (F x) (fderiv ℝ F x (intrinsic G x a b))

open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.KahlerParallel

private lemma normalInCoordinates (T : X →L[ℝ] RealBil X)
    (hs : ∀ a b c : X, T a b c = T a c b)
    (F : E → X) (G : E → Musical E) (x : E)
    (hf : ContDiffAt ℝ ∞ F x) (hg : DifferentiableAt ℝ (metricField G) x)
    (hi : ∀ᶠ z in 𝓝 x, ∀ b c : E, plotPair T F b c z = G z b c)
    (u v w : E) :
    coordinateSecondFlat T F G x u v (fderiv ℝ F x w) = 0 := by
  let R := fderiv ℝ (metricField G) x
  let L := fderiv ℝ F x
  let A := covariantFlat T F x
  -- Differentiate the isometry identity on a neighborhood of x.
  have dm (a b c : E) : R a b c = A a b (L c) + A a c (L b) := by
    have e : (fun z => metricField G z b c) =ᶠ[𝓝 x] plotPair T F b c :=
      hi.mono fun z hz => (hz b c).symm
    calc
      R a b c = fderiv ℝ (fun z => metricField G z b c) x a :=
        (fderiv_metric_eval hg a b c).symm
      _ = fderiv ℝ (plotPair T F b c) x a :=
        congrArg (fun D : E →L[ℝ] ℝ => D a) e.fderiv_eq
      _ = _ := covariant_metric T hs F x hf a b c
  have rs (a b c : E) : R a b c = R a c b := by
    rw [dm a b c, dm a c b, add_comm]
  let C (a b c : E) := coordinateSecondFlat T F G x a b (L c)
  have value (a b c : E) : C a b c = A a b (L c) - firstKind R a b c := by
    have eq : T (F x) (L (intrinsic G x a b)) (L c) = firstKind R a b c :=
      (hi.self_of_nhds (intrinsic G x a b) c).trans (intrinsic_pair G x a b c)
    exact congrArg (fun r : ℝ => A a b (L c) - r) eq
  -- The intrinsic connection terms cancel by metric compatibility.
  have skew (a b c : E) : C a b c = -C a c b := by
    rw [value a b c, value a c b]
    have h := firstKind_metric R rs a b c
    rw [dm a b c] at h
    linarith only [h]
  have torsion (a b : E) : intrinsic G x a b = intrinsic G x b a :=
    congrArg (fun k : E →L[ℝ] ℝ => (G x).symm k) (firstKind_symm R rs a b)
  have symB (a b : E) :
      coordinateSecondFlat T F G x a b = coordinateSecondFlat T F G x b a := by
    unfold coordinateSecondFlat
    rw [covariant_symm T hs F x hf a b, torsion a b]
  have sym (a b c : E) : C a b c = C b a c :=
    congrArg (fun k : X →L[ℝ] ℝ => k (L c)) (symB a b)
  -- Cycle through the two symmetries of the contracted tensor.
  have h : C u v w = -C u v w := by
    calc
      C u v w = C v u w := sym u v w
      _ = -C v w u := skew v u w
      _ = -C w v u := congrArg (fun r : ℝ => -r) (sym v w u)
      _ = C w u v := by rw [skew w v u, neg_neg]
      _ = C u w v := sym w u v
      _ = -C u v w := skew u w v
  change C u v w = 0
  linarith only [h]

end Calculation

/-- A Riemannian metric in the real coordinate atlas of N. The musical
isomorphisms express nondegeneracy. The overlap law is the tensor law. -/
structure SourceMetric (n : ℕ) (N : Type*) [TopologicalSpace N]
    [ChartedSpace (Rn n) N] where
  flat : N → Rn n → Musical (Rn n)
  smooth : ∀ (p : N) (x : Rn n), x ∈ (chartAt (Rn n) p).target →
    ContDiffAt ℝ ∞ (metricField (flat p)) x
  symmetric : ∀ (p : N) (x : Rn n), x ∈ (chartAt (Rn n) p).target →
    ∀ a b : Rn n, flat p x a b = flat p x b a
  positive : ∀ (p : N) (x : Rn n), x ∈ (chartAt (Rn n) p).target →
    ∀ a : Rn n, a ≠ 0 → 0 < flat p x a a
  transition : ∀ (p q : N) (x : Rn n), x ∈ (chartAt (Rn n) p).target →
    (chartAt (Rn n) p).symm x ∈ (chartAt (Rn n) q).source →
    let t : Rn n → Rn n := fun z => chartAt (Rn n) q ((chartAt (Rn n) p).symm z)
    ∀ a b : Rn n, flat q (t x) (fderiv ℝ t x a) (fderiv ℝ t x b) = flat p x a b

def SourceIsometries (Γ : Type*) [Group Γ] {n : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (Rn n) N] [MulAction Γ N]
    (g : SourceMetric n N) : Prop :=
  ∀ γ : Γ, ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn n) ∞ (fun p : N => γ • p) ∧
    ∀ (p : N) (u v : Rn n),
      let D : Rn n →L[ℝ] Rn n :=
        mfderiv 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn n) (fun q : N => γ • q) p
      g.flat (γ • p) (chartAt (Rn n) (γ • p) (γ • p)) (D u) (D v) =
        g.flat p (chartAt (Rn n) p p) u v

section KahlerCoordinates

abbrev HermMatrix (m : ℕ) := Matrix (Fin m) (Fin m) ℂ

/-- Matrix of ∂∂bar f in complex coordinates, obtained from the real Hessian. -/
def complexHessian {m : ℕ} (f : Cn m → ℝ) (z : Cn m) : HermMatrix m :=
  let H := fderiv ℝ (fderiv ℝ f) z
  let e : Fin m → Cn m := fun i => Pi.single i (1 : ℂ)
  Matrix.of fun i j =>
    (⟨(H (e i) (e j) + H (Complex.I • e i) (Complex.I • e j)) / 4,
      (H (e i) (Complex.I • e j) - H (Complex.I • e i) (e j)) / 4⟩ : ℂ)

def strictlyPositive {m : ℕ} (A : HermMatrix m) : Prop :=
  ∀ v : Cn m, v ≠ 0 →
    0 < (∑ i : Fin m, ∑ j : Fin m, A i j * v i * star (v j)).re

def complexCoordinates {m : ℕ} (t : Fin m → ℝ × ℝ) : Cn m :=
  fun i => ⟨(t i).1, (t i).2⟩

def chartLebesgue (m : ℕ) : Measure (Fin m → ℝ × ℝ) :=
  Measure.pi fun _ : Fin m => (volume : Measure ℝ).prod (volume : Measure ℝ)

/-- Local potentials for the reference Kähler form and its volume measure μ.
The overlap condition says that the potentials differ by pluriharmonic
functions. The volume convention is ω_Y^m, including the factorial. -/
structure KahlerData (m : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (Cn m) Y] [MeasurableSpace Y] (μ : Measure Y) where
  patch : Y → Set (Cn m)
  open_patch : ∀ p : Y, IsOpen (patch p)
  center : ∀ p : Y, chartAt (Cn m) p p ∈ patch p
  inside : ∀ p : Y, patch p ⊆ (chartAt (Cn m) p).target
  potential : Y → Cn m → ℝ
  smooth : ∀ (p : Y) (z : Cn m), z ∈ patch p → ContDiffAt ℝ ∞ (potential p) z
  positive : ∀ (p : Y) (z : Cn m), z ∈ patch p →
    strictlyPositive (complexHessian (potential p) z)
  overlap : ∀ (p q : Y) (z : Cn m), z ∈ patch p →
    (chartAt (Cn m) p).symm z ∈ (chartAt (Cn m) q).source →
    chartAt (Cn m) q ((chartAt (Cn m) p).symm z) ∈ patch q →
    complexHessian (fun t => potential p t -
      potential q (chartAt (Cn m) q ((chartAt (Cn m) p).symm t))) z = 0
  volume_chart : ∀ (p : Y) (U : Set (Cn m)), IsOpen U → U ⊆ patch p →
    μ.real ((chartAt (Cn m) p).symm '' U) =
      ∫ t in (complexCoordinates (m := m)) ⁻¹' U,
        (2 : ℝ) ^ m * (Nat.factorial m : ℝ) *
          (Matrix.det (complexHessian (potential p) (complexCoordinates t))).re
          ∂(chartLebesgue m)

/-- The ratio of ω_Y^k ∧ ω_φ^(m-k) to ω_Y^m. Multilinearity of the
determinant gives the average over the k columns taken from the base. -/
def mixedRatio {m : ℕ} (A B : HermMatrix m) (k : ℕ) : ℝ :=
  (∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
    (Matrix.det (Matrix.of fun i j : Fin m => if j ∈ s then A i j else B i j)).re) /
    ((Nat.choose m k : ℝ) * (Matrix.det A).re)

abbrev GraphCoord (Y : Type*) [TopologicalSpace Y] := C(Y, ℝ) × C(Y, ℝ)

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Cn m) Y]
    [MeasurableSpace Y] {μ : Measure Y}

def localPotential (K : KahlerData m Y μ) (φ : C(Y, ℝ)) (p : Y) (z : Cn m) : ℝ :=
  K.potential p z + φ ((chartAt (Cn m) p).symm z)

def referenceMatrix (K : KahlerData m Y μ) (p : Y) : HermMatrix m :=
  complexHessian (K.potential p) (chartAt (Cn m) p p)

def potentialMatrix (K : KahlerData m Y μ) (φ : C(Y, ℝ)) (p : Y) : HermMatrix m :=
  complexHessian (localPotential K φ p) (chartAt (Cn m) p p)

/-- The Monge–Ampère energy I used to choose the normalized representative. -/
def mongeAmpereEnergy (K : KahlerData m Y μ) (φ : C(Y, ℝ)) : ℝ :=
  (∑ k ∈ Finset.range (m + 1),
    ∫ p, φ p * mixedRatio (referenceMatrix K p) (potentialMatrix K φ p) k ∂μ) /
    (((m : ℝ) + 1) * μ.real univ)

/-- Graph coordinates for the normalized Kähler potentials. The second
coordinate is fixed by the first and records ω_φ^m / ω_Y^m. -/
structure H0 (K : KahlerData m Y μ) where
  coord : GraphCoord Y
  smooth : ∀ (p : Y) (z : Cn m), z ∈ K.patch p →
    ContDiffAt ℝ ∞ (fun t => coord.1 ((chartAt (Cn m) p).symm t)) z
  positive : ∀ (p : Y) (z : Cn m), z ∈ K.patch p →
    strictlyPositive (complexHessian (localPotential K coord.1 p) z)
  density : ∀ p : Y, coord.2 p =
    (Matrix.det (potentialMatrix K coord.1 p)).re / (Matrix.det (referenceMatrix K p)).re
  normalized : mongeAmpereEnergy K coord.1 = 0

end KahlerCoordinates

section Integration

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]

private lemma integrableFunction (f : C(Y, ℝ)) : Integrable (fun y => f y) μ := by
  refine (integrable_const (μ := μ) ‖f‖).mono' f.continuous.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun y => f.norm_coe_le_norm y

private def integralLinear : C(Y, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ y, f y ∂μ
  map_add' f g := integral_add (integrableFunction μ f) (integrableFunction μ g)
  map_smul' r f := by
    change (∫ y, r * f y ∂μ) = r * (∫ y, f y ∂μ)
    exact integral_const_mul r (fun y => f y)

private def average : C(Y, ℝ) →L[ℝ] ℝ :=
  (μ.real univ)⁻¹ • (integralLinear μ).mkContinuous (μ.real univ) (by
    intro f
    change ‖∫ y, f y ∂μ‖ ≤ μ.real univ * ‖f‖
    calc
      ‖∫ y, f y ∂μ‖ ≤ ∫ y, ‖f y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Y, ‖f‖ ∂μ :=
        integral_mono (integrableFunction μ f).norm (integrable_const _)
          (fun y => f.norm_coe_le_norm y)
      _ = μ.real univ * ‖f‖ := by rw [integral_const, smul_eq_mul])

/-- Continuous trilinear extension of the Mabuchi pairing in graph
coordinates. Its first slot supplies the density, and the other two
slots supply the potential velocities. -/
def mabuchi : GraphCoord Y →L[ℝ] RealBil (GraphCoord Y) :=
  let P : C(Y, ℝ) →L[ℝ] GraphCoord Y →L[ℝ] C(Y, ℝ) :=
    ((ContinuousLinearMap.compL ℝ (GraphCoord Y) (C(Y, ℝ)) (C(Y, ℝ))).flip
      (ContinuousLinearMap.fst ℝ (C(Y, ℝ)) (C(Y, ℝ)))).comp
        (ContinuousLinearMap.mul ℝ (C(Y, ℝ)))
  let Q : C(Y, ℝ) →L[ℝ] GraphCoord Y →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ (GraphCoord Y) (C(Y, ℝ)) ℝ (average μ)).comp P
  ((ContinuousLinearMap.compL ℝ (GraphCoord Y) (C(Y, ℝ))
    (GraphCoord Y →L[ℝ] ℝ) Q).comp P).comp
      (ContinuousLinearMap.snd ℝ (C(Y, ℝ)) (C(Y, ℝ)))

lemma mabuchi_symm (z a b : GraphCoord Y) :
    mabuchi μ z a b = mabuchi μ z b a := by
  change average μ (z.2 * a.1 * b.1) = average μ (z.2 * b.1 * a.1)
  exact congrArg (average μ) (mul_right_comm z.2 a.1 b.1)

end Integration

section Plots

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Cn m) Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [IsFiniteMeasure μ] {K : KahlerData m Y μ}

def liftPlot {A : Type*} (f : A → H0 K) (x : A) : GraphCoord Y := (f x).coord

/-- Smooth finite-dimensional families of normalized potentials, using
the uniform norm of their graph coordinates and joint smooth evaluation
in the holomorphic charts of the compact fiber. -/
def SmoothPlotAt {n : ℕ} (f : Rn n → H0 K) (x : Rn n) : Prop :=
  ContDiffAt ℝ ∞ (liftPlot f) x ∧
    ∀ p : Y, ContDiffAt ℝ ∞
      (fun t : Rn n × Cn m =>
        let y := (chartAt (Cn m) p).symm t.2
        ((f t.1).coord.1 y, (f t.1).coord.2 y))
      (x, chartAt (Cn m) p p)

/-- Tangent vectors are velocities of smooth plots through q in the
graph coordinates. Equality of velocities is equality of derivatives. -/
abbrev Velocity (q : H0 K) :=
  {v : GraphCoord Y // ∃ (n : ℕ) (f : Rn n → H0 K) (x a : Rn n),
    f x = q ∧ SmoothPlotAt f x ∧ fderiv ℝ (liftPlot f) x a = v}

def velocity {n : ℕ} {f : Rn n → H0 K} {x : Rn n}
    (hf : SmoothPlotAt f x) (a : Rn n) : Velocity (f x) :=
  ⟨fderiv ℝ (liftPlot f) x a, ⟨n, f, x, a, rfl, hf, rfl⟩⟩

def mabuchiMetric (q : H0 K) (a b : Velocity q) : ℝ :=
  mabuchi μ q.coord a.val b.val

/-- The paper's normalized integral, with V equal to the volume of the
reference Kähler form. -/
lemma mabuchiMetric_integral (q : H0 K) (a b : Velocity q) :
    mabuchiMetric q a b = (μ.real univ)⁻¹ *
      (∫ y, q.coord.2 y * a.val.1 y * b.val.1 y ∂μ) := rfl

lemma metric_on_plot {n : ℕ} {f : Rn n → H0 K} {x : Rn n}
    (hf : SmoothPlotAt f x) (a b : Rn n) :
    mabuchiMetric (f x) (velocity hf a) (velocity hf b) =
      plotPair (mabuchi μ) (liftPlot f) a b x := rfl

/-- Koszul's identity for the lowered covariant derivative on every
smooth plot, including the variation of the Monge–Ampère density. -/
lemma mabuchiKoszul {n : ℕ} {f : Rn n → H0 K} {x : Rn n}
    (hf : SmoothPlotAt f x) (a b c : Rn n) :
    2 * covariantFlat (mabuchi μ) (liftPlot f) x a b (velocity hf c).val =
      fderiv ℝ (plotPair (mabuchi μ) (liftPlot f) b c) x a +
      fderiv ℝ (plotPair (mabuchi μ) (liftPlot f) a c) x b -
      fderiv ℝ (plotPair (mabuchi μ) (liftPlot f) a b) x c := by
  have compat := covariant_metric (mabuchi μ) (mabuchi_symm μ) (liftPlot f) x hf.1
  have sym := covariant_symm (mabuchi μ) (mabuchi_symm μ) (liftPlot f) x hf.1
  rw [show (velocity hf c).val = fderiv ℝ (liftPlot f) x c from rfl,
    compat a b c, compat b a c, compat c a b, sym b a, sym c a, sym c b]
  ring

/-- On commuting coordinate fields, metric compatibility and vanishing
torsion characterize the scalar pairing g_L²(D_a(df b),df c) uniquely.
Both directions hold before imposing any isometry condition on f. -/
lemma mabuchiLeviCivitaPairing_iff {n : ℕ} {f : Rn n → H0 K} {x : Rn n}
    (hf : SmoothPlotAt f x) (A : Rn n → Rn n → Rn n → ℝ) :
    ((∀ a b c, A a b c = A b a c) ∧
      (∀ a b c, fderiv ℝ (plotPair (mabuchi μ) (liftPlot f) b c) x a =
        A a b c + A a c b)) ↔
    ∀ a b c, A a b c =
      covariantFlat (mabuchi μ) (liftPlot f) x a b (velocity hf c).val := by
  constructor
  · intro h a b c
    have hk := mabuchiKoszul hf a b c
    rw [h.2 a b c, h.2 b a c, h.2 c a b,
      h.1 b a c, h.1 c a b, h.1 c b a] at hk
    linarith only [hk]
  · intro h
    constructor
    · intro a b c
      rw [h a b c, h b a c,
        covariant_symm (mabuchi μ) (mabuchi_symm μ) (liftPlot f) x hf.1 a b]
    · intro a b c
      rw [h a b c, h a c b]
      exact covariant_metric (mabuchi μ) (mabuchi_symm μ) (liftPlot f) x hf.1 a b c

/-- Comparison with a vector-valued Levi-Civita derivative along the
plot. Subtracting df of the intrinsic Christoffel coefficient and then
pairing gives precisely the lowered second fundamental form. -/
lemma secondFlat_of_covariantDerivative {n : ℕ} {f : Rn n → H0 K} {x : Rn n}
    (hf : SmoothPlotAt f x) (G : Rn n → Musical (Rn n))
    (D : Rn n → Rn n → Velocity (f x))
    (ht : ∀ a b, D a b = D b a)
    (hm : ∀ a b c, fderiv ℝ (plotPair (mabuchi μ) (liftPlot f) b c) x a =
      mabuchiMetric (f x) (D a b) (velocity hf c) +
      mabuchiMetric (f x) (D a c) (velocity hf b))
    (a b c : Rn n) :
    coordinateSecondFlat (mabuchi μ) (liftPlot f) G x a b (velocity hf c).val =
      mabuchi μ (f x).coord
        ((D a b).val - (velocity hf (intrinsic G x a b)).val)
        (velocity hf c).val := by
  let A (i j k : Rn n) := mabuchiMetric (f x) (D i j) (velocity hf k)
  have hs (i j k : Rn n) : A i j k = A j i k :=
    congrArg (fun V : Velocity (f x) => mabuchiMetric (f x) V (velocity hf k))
      (ht i j)
  have he := (mabuchiLeviCivitaPairing_iff hf A).mp ⟨hs, hm⟩ a b c
  rw [map_sub (mabuchi μ (f x).coord), ContinuousLinearMap.sub_apply]
  exact congrArg (fun r : ℝ =>
    r - mabuchiMetric (f x) (velocity hf (intrinsic G x a b)) (velocity hf c)) he.symm

/-- An isometric action on potentials preserves the metric on the
velocities of every smooth plot. -/
def TargetIsometries (Γ : Type*) [Group Γ] (B : KahlerData m Y μ)
    [MulAction Γ (H0 B)] : Prop :=
  ∀ (γ : Γ) (n : ℕ) (f : Rn n → H0 B) (x : Rn n) (hf : SmoothPlotAt f x),
    ∃ hg : SmoothPlotAt (fun z => γ • f z) x, ∀ a b : Rn n,
      mabuchiMetric (γ • f x) (velocity hg a) (velocity hg b) =
        mabuchiMetric (f x) (velocity hf a) (velocity hf b)

/-- Expression of j in a source chart. -/
def localMap (n : ℕ) {N : Type*} [TopologicalSpace N] [ChartedSpace (Rn n) N]
    (j : N → H0 K) (p : N) (z : Rn n) : H0 K :=
  j ((chartAt (Rn n) p).symm z)

def SmoothIntoH (n : ℕ) {N : Type*} [TopologicalSpace N] [ChartedSpace (Rn n) N]
    (j : N → H0 K) : Prop :=
  ∀ (p : N) (x : Rn n), x ∈ (chartAt (Rn n) p).target →
    SmoothPlotAt (localMap n j p) x

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (Rn n) N]

structure IsometricImmersion (g : SourceMetric n N) (j : N → H0 K) : Prop where
  smooth : SmoothIntoH n j
  injective : ∀ (p : N) (x : Rn n), x ∈ (chartAt (Rn n) p).target →
    Function.Injective (fderiv ℝ (liftPlot (localMap n j p)) x)
  metric : ∀ (p : N) (x : Rn n) (hx : x ∈ (chartAt (Rn n) p).target) (a b : Rn n),
    mabuchiMetric (localMap n j p x) (velocity (smooth p x hx) a)
      (velocity (smooth p x hx) b) = g.flat p x a b

/-- The differential in the preferred source chart, with the proof that
its value is a tangent vector at the image point. -/
def dj {j : N → H0 K} (hj : SmoothIntoH n j) (p : N)
    (w : TangentSpace 𝓘(ℝ, Rn n) p) : Velocity (j p) := by
  let x := chartAt (Rn n) p p
  have hx : x ∈ (chartAt (Rn n) p).target :=
    (chartAt (Rn n) p).map_source (mem_chart_source (Rn n) p)
  refine ⟨fderiv ℝ (liftPlot (localMap n j p)) x w,
    ⟨n, localMap n j p, x, w, ?_, hj p x hx, rfl⟩⟩
  exact congrArg j ((chartAt (Rn n) p).left_inv (mem_chart_source (Rn n) p))

/-- The second fundamental form with its target index lowered by g_L².
The ambient derivative of dj is evaluated by the first-kind Koszul
formula, and the intrinsic Levi-Civita correction is subtracted. -/
def secondFundamentalFormFlat (g : SourceMetric n N) (j : N → H0 K) (p : N)
    (u v : TangentSpace 𝓘(ℝ, Rn n) p) (W : Velocity (j p)) : ℝ :=
  coordinateSecondFlat (mabuchi μ) (liftPlot (localMap n j p)) (g.flat p)
    (chartAt (Rn n) p p) u v W.val

/-- The intrinsic correction is exactly the Mabuchi pairing at j(p)
with dj applied to the source Levi-Civita derivative. -/
lemma secondFundamentalFormFlat_eq (g : SourceMetric n N) {j : N → H0 K}
    (hj : SmoothIntoH n j) (p : N) (u v : TangentSpace 𝓘(ℝ, Rn n) p)
    (W : Velocity (j p)) :
    secondFundamentalFormFlat g j p u v W =
      covariantFlat (mabuchi μ) (liftPlot (localMap n j p))
        (chartAt (Rn n) p p) u v W.val -
      mabuchiMetric (j p)
        (dj hj p (intrinsic (E := Rn n) (g.flat p) (chartAt (Rn n) p p) u v)) W := by
  let x := chartAt (Rn n) p p
  let F := liftPlot (localMap n j p)
  have hz : F x = (j p).coord :=
    congrArg (fun q : N => (j q).coord)
      ((chartAt (Rn n) p).left_inv (mem_chart_source (Rn n) p))
  change covariantFlat (mabuchi μ) F x u v W.val -
      mabuchi μ (F x) (fderiv ℝ F x (intrinsic (E := Rn n) (g.flat p) x u v)) W.val =
    covariantFlat (mabuchi μ) F x u v W.val -
      mabuchi μ (j p).coord (fderiv ℝ F x (intrinsic (E := Rn n) (g.flat p) x u v)) W.val
  rw [hz]

/-- Normality of the second fundamental form in the Mabuchi metric.
The action and equivariance belong to the global setting. The proof
is local at p and works in every finite source dimension n. -/
lemma mabuchiSecondFormNormal
    [T2Space N] [IsManifold 𝓘(ℝ, Rn n) ∞ N]
    [T2Space Y] [ConnectedSpace Y] [IsManifold 𝓘(ℂ, Cn m) ∞ Y]
    {Γ : Type*} [Group Γ] [MulAction Γ N] [MulAction Γ (H0 K)]
    (g : SourceMetric n N) (j : N → H0 K)
    (_source : SourceIsometries Γ g) (_target : TargetIsometries Γ K)
    (_equivariant : ∀ (γ : Γ) (q : N), j (γ • q) = γ • j q)
    (hj : IsometricImmersion g j) (p : N)
    (u v w : TangentSpace 𝓘(ℝ, Rn n) p) :
    secondFundamentalFormFlat g j p u v (dj hj.smooth p w) = 0 := by
  let x := chartAt (Rn n) p p
  have hx : x ∈ (chartAt (Rn n) p).target :=
    (chartAt (Rn n) p).map_source (mem_chart_source (Rn n) p)
  have hf : ContDiffAt ℝ ∞ (liftPlot (localMap n j p)) x := (hj.smooth p x hx).1
  have hg : DifferentiableAt ℝ (metricField (g.flat p)) x :=
    (g.smooth p x hx).differentiableAt (by simp)
  have hi : ∀ᶠ z in 𝓝 x, ∀ a b : Rn n,
      plotPair (mabuchi μ) (liftPlot (localMap n j p)) a b z = g.flat p z a b := by
    filter_upwards [(chartAt (Rn n) p).open_target.mem_nhds hx] with z hz
    intro a b
    exact (metric_on_plot (hj.smooth p z hz) a b).symm.trans (hj.metric p z hz a b)
  exact normalInCoordinates (mabuchi μ) (mabuchi_symm μ)
    (liftPlot (localMap n j p)) (g.flat p) x hf hg hi u v w

end Plots

end NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality

end
