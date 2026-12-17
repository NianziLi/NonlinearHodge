import ComplexFiberBundle.Geometry.ParallelTransport.HorizontalLiftThroughAnyTime
import ComplexFiberBundle.Geometry.ParallelTransport.SmoothHorizontalTransport
import ComplexFiberBundle.Geometry.ParallelTransport.AdaptedHorizontalField
import ComplexFiberBundle.Geometry.ParallelTransport.HorizontalWirtingerVariation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
Li–Sheng, Nonlinear Riemann–Hilbert correspondence, arXiv:2602.13838v3,
§3.2, proof of Lemma 3.15, following equation dbarz_ODE.

The library uses n for the base dimension and m for the fiber dimension.
The result below is the two-velocity step in the converse implication.

HorizontalLiftThroughAnyTime, lines 51–93, defines ComplexBundle by
surjectivity, open base patches containing their centers and subordinate to
base charts, smooth product trivializations over those patches, and their
product charts. The fields triv_source, triv_target and triv_proj specify
the full inverse images, products with the entire typical fiber, and first
projection. The fields chart_source, chart_eq and smooth_coordinates specify
the product chart domains, coordinate functions and smooth changes in both
directions. The remaining data are J, smooth_J, square_J, change_J and
integrable. The latter is vanishing of the vertical Nijenhuis tensor.
The smooth typical fiber need not carry a fixed complex structure.

AdaptedHorizontalField, lines 157–188, supplies the two open partial
homeomorphisms, base_source, projection, complex base_changes in both
directions, smooth_coordinates in both directions and vertical_complex.
The adapted chart may meet arbitrarily many product charts. The comparison
below checks the actual coordinate differentials and vertical complex
structure at every point of this chart.

The interval criterion uses differentiability of every iterated velocity
within the closed interval, with one-sided derivatives at the endpoints.
The connection coefficients are the two projections of verticalLiftInChart,
with horizontalB already including conjugation of the barred vertical
coefficient. The product-chart identity uses the original horizontal equation.
-/

open Set Filter
open scoped Manifold ContDiff Topology BigOperators
open NzLean.HolomorphicConnections.RealBundleTransport
open NzLean.HolomorphicConnections.Definition310 (timeInterval)

namespace ComplexFiberBundle.Geometry.ParallelTransport

noncomputable section

open Wirtinger (dbar)

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u

variable {n m : ℕ}

private theorem realVelocityScalar (r : ℝ) (z : Coord n) :
    r • z = (r : ℂ) • z := by
  funext k
  exact Algebra.smul_def r (z k)

/-- Both coordinate segments stay in the same open chart target. -/
private theorem smallChartRays {U : Set (Coord n)} {x : Coord n}
    (hU : U ∈ 𝓝 x) (v w : Coord n) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ ∀ t ∈ timeInterval,
      x + (t * h) • v ∈ U ∧ x + (t * h) • w ∈ U := by
  have line (z : Coord n) : ∀ᶠ r : ℝ in 𝓝 0, x + r • z ∈ U := by
    have hc : ContinuousAt (fun r : ℝ => x + r • z) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    exact hc.preimage_mem_nhds (by simpa only [zero_smul, add_zero] using hU)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ((line v).and (line w))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)] with h hh hlt
  change 0 < h at hh
  refine ⟨hh, ?_⟩
  intro t ht
  have ht' : t * h ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg ht.1 hh.le)]
    exact (mul_le_of_le_one_left hh.le ht.2).trans_lt hlt
  exact hball ht'

private theorem chartRaySpeed {B : Type u} [TopologicalSpace B]
    (e : OpenPartialHomeomorph B (Coord n)) (x v : Coord n) (h t : ℝ)
    (ht : x + (t * h) • v ∈ e.target) :
    HasDerivAt (fun r : ℝ => e (e.symm (x + (r * h) • v))) (h • v) t := by
  have hd : HasDerivAt (fun r : ℝ => x + (r * h) • v) (h • v) t := by
    simpa using (((hasDerivAt_id' t).mul_const h).smul_const v).const_add x
  apply hd.congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.preimage_mem_nhds
    (e.open_target.mem_nhds ht)] with r hr
  exact e.right_inv hr

/-- Complexifying the parameter gives a holomorphic chart expression on
an open overlap. Restriction to the real axis gives the smooth extensions
required at both endpoints as well as at interior times. -/
private theorem smoothChartSegment {B : Type u} [TopologicalSpace B]
    [ChartedSpace (Coord n) B] (e : OpenPartialHomeomorph B (Coord n))
    (hchange : ∀ s y : B, y ∈ e.source → y ∈ (chartAt (Coord n) s).source →
      DifferentiableAt ℂ (fun z => chartAt (Coord n) s (e.symm z)) (e y))
    (x v : Coord n) (h : ℝ)
    (hstay : ∀ t ∈ timeInterval, x + (t * h) • v ∈ e.target) :
    SmoothBundlePath n (fun t : ℝ => e.symm (x + (t * h) • v)) := by
  constructor
  · intro t ht
    let line : ℝ → Coord n := fun r => x + (r * h) • v
    have hc : ContinuousAt line t := by
      dsimp only [line]
      exact continuousAt_const.add
        ((continuousAt_id.mul continuousAt_const).smul continuousAt_const)
    have htarget : line t ∈ e.target := hstay t ht
    have hs : ContinuousAt e.symm (line t) := e.symm.continuousAt htarget
    exact (hs.comp hc).continuousWithinAt
  intro s t ht hs
  let L : ℂ → Coord n := fun z => x + z • (h • v)
  have hL (z : ℂ) : DifferentiableAt ℂ L z :=
    (((hasDerivAt_id' z).smul_const (h • v)).const_add x).differentiableAt
  have hreal (r : ℝ) : L (r : ℂ) = x + (r * h) • v := by
    change x + (r : ℂ) • (h • v) = _
    rw [mul_smul, realVelocityScalar r]
  let d := chartAt (Coord n) s
  let U : Set ℂ := (L ⁻¹' e.target) ∩ ((fun z => e.symm (L z)) ⁻¹' d.source)
  have hU : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro z hz
    have hz₁ : L z ∈ e.target := hz.1
    have hz₂ : e.symm (L z) ∈ d.source := hz.2
    have hc : ContinuousAt (fun w => e.symm (L w)) z :=
      (e.symm.continuousAt hz₁).comp (hL z).continuousAt
    exact inter_mem
      ((hL z).continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hz₁))
      (hc.preimage_mem_nhds (d.open_source.mem_nhds hz₂))
  let ψ : ℂ → Coord n := fun z => d (e.symm (L z))
  have hψ : DifferentiableOn ℂ ψ U := by
    intro z hz
    have hz₁ : L z ∈ e.target := hz.1
    have hd := hchange s (e.symm (L z)) (e.map_target hz₁) hz.2
    rw [e.right_inv hz₁] at hd
    exact (hd.comp z (hL z)).differentiableWithinAt
  have hψr : ContDiffOn ℝ ∞ ψ U := by
    intro z hz
    have hc : ContDiffAt ℂ ∞ ψ z := by
      apply ((hψ.analyticOnNhd hU) z hz).contDiffAt
    exact (hc.restrict_scalars ℝ).contDiffWithinAt
  let R : ℝ → ℂ := fun r => (r : ℂ)
  have hR : ContDiff ℝ ∞ R := Complex.ofRealCLM.contDiff
  refine ⟨R ⁻¹' U, ψ ∘ R, hU.preimage hR.continuous, ?_,
    hψr.comp hR.contDiffOn (fun _ hw => hw), ?_⟩
  · change L (t : ℂ) ∈ e.target ∧ e.symm (L (t : ℂ)) ∈ d.source
    rw [hreal]
    exact ⟨hstay t ht, hs⟩
  · intro r _
    change d (e.symm (x + (r * h) • v)) = d (e.symm (L (r : ℂ)))
    rw [hreal]

/-- Invert the evaluations at the real and imaginary coordinate velocities. -/
private theorem separateVelocityPair {a : ℂ} {C D U V : Coord m} (ha : a ≠ 0)
    (hr : U = a • (C + D)) (hi : V = Complex.I • (a • (C - D))) :
    C = (2 * a)⁻¹ • (U - Complex.I • V) ∧
    D = (2 * a)⁻¹ • (U + Complex.I • V) := by
  rw [hi, hr, smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_smul, one_smul]
  have hn : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
  have h₁ : a • (C + D) - -(a • (C - D)) = (2 * a) • C := by module
  have h₂ : a • (C + D) + -(a • (C - D)) = (2 * a) • D := by module
  rw [h₁, h₂, inv_smul_smul₀ hn, inv_smul_smul₀ hn]
  exact ⟨rfl, rfl⟩

/-- The barred fiber derivative is complex linear in the output function. -/
private theorem dbarOutputCombination {F G : Coord m → Coord m} {x : Coord m}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x)
    (a b : ℂ) (v : Coord m) :
    dbar (fun z => a • (F z + b • G z)) x v =
      a • (dbar F x v + b • dbar G x v) := by
  have hd : HasFDerivAt (fun z => a • (F z + b • G z))
      (a • (fderiv ℝ F x + b • fderiv ℝ G x)) x :=
    (hF.hasFDerivAt.add (hG.hasFDerivAt.const_smul b)).const_smul a
  let q (H : Coord m → Coord m) :=
    fderiv ℝ H x (star v) + Complex.I • fderiv ℝ H x (Complex.I • star v)
  change (2 : ℝ)⁻¹ • q (fun z => a • (F z + b • G z)) =
    a • ((2 : ℝ)⁻¹ • q F + b • ((2 : ℝ)⁻¹ • q G))
  funext k
  have hr (r : ℝ) (z : ℂ) : r • z = (r : ℂ) * z := Algebra.smul_def r z
  simp only [q, hd.fderiv, smul_apply, add_apply, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, hr]
  ring

/-- Inverting the field equations first proves real differentiability of
both columns. Differentiating and inverting again recovers their barred
fiber derivatives on every vector. -/
private theorem invertFirstVariations {F G C D : Coord m → Coord m}
    {x : Coord m} {a : ℂ}
    (dF : DifferentiableAt ℝ F x) (dG : DifferentiableAt ℝ G x) (ha : a ≠ 0)
    (hF : ∀ z, F z = a • (C z + D z))
    (hG : ∀ z, G z = Complex.I • (a • (C z - D z))) :
    DifferentiableAt ℝ C x ∧ DifferentiableAt ℝ D x ∧
    ∀ v : Coord m,
      dbar F x v = a • (dbar C x v + dbar D x v) ∧
      dbar G x v = Complex.I • (a • (dbar C x v - dbar D x v)) ∧
      dbar C x v = (2 * a)⁻¹ • (dbar F x v - Complex.I • dbar G x v) ∧
      dbar D x v = (2 * a)⁻¹ • (dbar F x v + Complex.I • dbar G x v) := by
  have hinv (z : Coord m) := separateVelocityPair ha (hF z) (hG z)
  have eC : C = (fun z => (2 * a)⁻¹ • (F z - Complex.I • G z)) :=
    funext fun z => (hinv z).1
  have eD : D = (fun z => (2 * a)⁻¹ • (F z + Complex.I • G z)) :=
    funext fun z => (hinv z).2
  have dC : DifferentiableAt ℝ C x := by
    rw [eC]
    exact (dF.sub (dG.const_smul Complex.I)).const_smul ((2 * a)⁻¹)
  have dD : DifferentiableAt ℝ D x := by
    rw [eD]
    exact (dF.add (dG.const_smul Complex.I)).const_smul ((2 * a)⁻¹)
  have eF : F = (fun z => a • (C z + (1 : ℂ) • D z)) := by
    funext z
    rw [one_smul]
    exact hF z
  have eG : G = (fun z => (Complex.I * a) • (C z + (-1 : ℂ) • D z)) := by
    funext z
    rw [neg_smul, one_smul, ← sub_eq_add_neg, mul_smul]
    exact hG z
  refine ⟨dC, dD, fun v => ?_⟩
  have hr : dbar F x v = a • (dbar C x v + dbar D x v) := by
    rw [eF, dbarOutputCombination dC dD, one_smul]
  have hi : dbar G x v = Complex.I • (a • (dbar C x v - dbar D x v)) := by
    rw [eG, dbarOutputCombination dC dD, neg_smul, one_smul,
      ← sub_eq_add_neg, mul_smul]
  exact ⟨hr, hi, separateVelocityPair ha hr hi⟩

variable {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ, TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ, Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ, Coord m) ∞ Y]
  {f : X → S}

section Rays

variable {P : ComplexBundle n m Y f}

/-- Smoothness in the closed interval convention, including both endpoints. -/
def SmoothIntervalInCharts {B : Type*} [TopologicalSpace B]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (e : ι → OpenPartialHomeomorph B E) (c : ℝ → B) : Prop :=
  ContinuousOn c timeInterval ∧
  ∀ i : ι, ∀ t ∈ timeInterval, c t ∈ (e i).source →
    ∀ k : ℕ, DifferentiableWithinAt ℝ
      ((NzLean.HolomorphicConnections.Definition310.velocity (F := E))^[k]
        (fun r => e i (c r))) timeInterval t

private theorem basePathChartCriterion (γ : ℝ → S) :
    SmoothBase n γ ↔
      SmoothIntervalInCharts (fun s : S => chartAt (Coord n) s) γ := by
  rfl

/-- HorizontalLiftThroughAnyTime, lines 134–189 and 259–279.
The real splitting is the first doubled part of the positive lift. -/
private theorem realLiftPositive (A : OneZeroConnection P) (i : S × Y)
    (q : TotalModel n m) (b : Coord n) :
    A.toReal.lift i q b = (doubledParts (positive (A.coeff i q) b)).1 :=
  realBlock_apply (A.coeff i q) b

/-- The complete product-chart description of a smooth horizontal lift.
The doubled velocity, the real splitting and the positive part refer to
the same tangent vector. All derivatives are within the closed interval. -/
def UnitIntervalProductLift (A : OneZeroConnection P) (γ : ℝ → S)
    (c : ℝ → X) : Prop :=
  SmoothIntervalInCharts P.chart c ∧
  ∀ t ∈ timeInterval, f (c t) = γ t ∧
    ∀ i : S × Y, c t ∈ (P.chart i).source →
      let q := P.chart i (c t)
      let v := derivWithin (fun r => chartAt (Coord n) i.1 (γ r)) timeInterval t
      A.toReal.lift i q v = A.coeff i q (v, star v) ∧
      A.toReal.lift i q v = (doubledParts (positive (A.coeff i q) v)).1 ∧
      HasDerivWithinAt (fun r => P.chart i (c r))
        (A.toReal.lift i q v) timeInterval t

private theorem smoothHorizontalUnitInterval (A : OneZeroConnection P)
    (γ : ℝ → S) (c : ℝ → X) :
    (SmoothTotal P c ∧ IsHorizontalOn A γ timeInterval c) ↔
      UnitIntervalProductLift A γ c := by
  unfold UnitIntervalProductLift SmoothIntervalInCharts
  constructor
  · rintro ⟨hs, hh⟩
    have hreal := (horizontal_iff A γ timeInterval c).mp hh
    refine ⟨⟨hh.1, ?_⟩, ?_⟩
    · exact fun i t ht hi => hs.2 t ht i hi
    · intro t ht
      refine ⟨(hreal.2 t ht).1, ?_⟩
      intro i hi
      exact ⟨rfl, realLiftPositive A i (P.chart i (c t)) _,
        (hreal.2 t ht).2 i hi⟩
  · rintro ⟨⟨hc, hs⟩, hh⟩
    refine ⟨?_, (horizontal_iff A γ timeInterval c).mpr ?_⟩
    · exact ⟨hc, fun t ht i hi => hs i t ht hi⟩
    · refine ⟨hc, ?_⟩
      intro t ht
      refine ⟨(hh t ht).1, ?_⟩
      intro i hi
      exact ((hh t ht).2 i hi).2.2

/-- The defining initial-value quantifiers of completeness in product
charts, with the horizontal differential equation and the same one-sided
smoothness convention for the base path and its lift. -/
theorem completeConnectionInIntervalCharts (A : OneZeroConnection P) :
    CompleteConnection A ↔
      ∀ γ : ℝ → S,
        SmoothIntervalInCharts (fun s : S => chartAt (Coord n) s) γ →
        ∀ x : X, f x = γ 0 →
          ∃ c : ℝ → X, c 0 = x ∧ UnitIntervalProductLift A γ c := by
  change (∀ γ : ℝ → S, SmoothBase n γ → ∀ x : X, f x = γ 0 →
    ∃ c : ℝ → X, c 0 = x ∧ SmoothTotal P c ∧
      IsHorizontalOn A γ timeInterval c) ↔ _
  constructor
  · intro h γ hγ x hx
    obtain ⟨c, h0, hs, hh⟩ :=
      h γ ((basePathChartCriterion (n := n) γ).mpr hγ) x hx
    exact ⟨c, h0, (smoothHorizontalUnitInterval A γ c).mp ⟨hs, hh⟩⟩
  · intro h γ hγ x hx
    obtain ⟨c, h0, hc⟩ :=
      h γ ((basePathChartCriterion (n := n) γ).mp hγ) x hx
    exact ⟨c, h0, (smoothHorizontalUnitInterval A γ c).mpr hc⟩

/-- The change from an arbitrary product chart to the adapted chart is
smooth. The intermediate manifold chart is used only on its open overlap. -/
private theorem smoothProductToAdapted (K : AdaptedBundleChart P)
    (x : X) (hx : x ∈ K.total.source) (i : S × Y)
    (hi : x ∈ (P.chart i).source) :
    ContDiffAt ℝ ∞ (fun z => K.total ((P.chart i).symm z)) (P.chart i x) := by
  let e := P.chart i
  let d := chartAt (TotalModel n m) x
  have he : x ∈ e.source := hi
  have hd : e.symm (e x) ∈ d.source := by
    rw [e.left_inv he]
    exact mem_chart_source (TotalModel n m) x
  have hnear : ∀ᶠ z in 𝓝 (e x), e.symm z ∈ d.source :=
    (e.symm.continuousAt (e.map_source he)).preimage_mem_nhds
      (d.open_source.mem_nhds hd)
  have hgerm : (fun z => K.total (e.symm z)) =ᶠ[𝓝 (e x)]
      fun z => K.total (d.symm (d (e.symm z))) := by
    filter_upwards [hnear] with z hz
    exact congrArg K.total (d.left_inv hz).symm
  have hK : ContDiffAt ℝ ∞ (fun z => K.total (d.symm z))
      (d (e.symm (e x))) := by
    rw [e.left_inv he]
    exact (K.smooth_coordinates x hx).1
  have hcomp : ContDiffAt ℝ ∞
      (fun z => K.total (d.symm (d (e.symm z)))) (e x) :=
    ContDiffAt.comp (f := fun z => d (e.symm z))
      (g := fun z => K.total (d.symm z)) (e x) hK
      (P.smooth_coordinates i x hi).2
  have h : ContDiffWithinAt ℝ ∞ (fun z => K.total (e.symm z)) univ (e x) := by
    refine hcomp.contDiffWithinAt.congr_of_eventuallyEq ?_ hgerm.self_of_nhds
    exact hgerm.filter_mono nhdsWithin_le_nhds
  exact h

/-- The actual vertical lift before its two complex projections.
Here R changes the base velocity and T changes the entire lifted tangent
vector. The last identity is valid in every product chart at x. The
preceding identities record the given integrable vertical complex structure
and the complex linearity of the adapted vertical coordinate. -/
def AdaptedProductLiftAt (A : OneZeroConnection P) (K : AdaptedBundleChart P)
    (x : X) : Prop :=
  (K.total x).1 = K.base (f x) ∧
  (∃ i : S × Y, x ∈ (P.chart i).source) ∧
  ∀ i : S × Y, x ∈ (P.chart i).source →
    let q := P.chart i x
    let T := fderiv ℝ (fun z => K.total ((P.chart i).symm z)) q
    let R := fderiv ℝ (fun z => chartAt (Coord n) i.1 (K.base.symm z))
      (K.base (f x))
    q = (chartAt (Coord n) i.1 (f x),
      chartAt (Coord m) i.2 (P.triv i.1 x).2) ∧
    HasFDerivAt (fun z => chartAt (Coord n) i.1 (K.base.symm z)) R
      (K.base (f x)) ∧
    ContDiffAt ℝ ∞ (fun z => K.total ((P.chart i).symm z)) q ∧
    ContDiffAt ℝ ∞ (P.J i) q ∧
    (∀ a : Coord m, P.J i q (P.J i q a) = -a) ∧
    (∀ k : S × Y, x ∈ (P.chart k).source → ∀ a : Coord m,
      let D := fderiv ℝ (fun z => P.chart k ((P.chart i).symm z)) q
      D (0, P.J i q a) = (0, P.J k (P.chart k x) (D (0, a)).2)) ∧
    (∀ a b : Coord m,
      let D := fderiv ℝ (P.J i) q
      D (0, P.J i q a) b - D (0, P.J i q b) a +
        P.J i q (D (0, b) a - D (0, a) b) = 0) ∧
    (∀ a : Coord m,
      T (0, P.J i q a) = (0, Complex.I • (T (0, a)).2)) ∧
    ∀ v : Coord n, verticalLiftInChart A K (K.total x) v =
      (T ((doubledParts (positive (A.coeff i q) (R v))).1)).2

/-- Change the actual real connection splitting to adapted coordinates.
The existence of a product chart is proved pointwise, so the adapted
chart need not be contained in a single trivialization. -/
theorem adaptedProductLiftAt (A : OneZeroConnection P) (K : AdaptedBundleChart P)
    (x : X) (hx : x ∈ K.total.source) : AdaptedProductLiftAt A K x := by
  refine ⟨K.projection x hx, ?_, ?_⟩
  · let i : S × Y := (f x, (P.triv (f x) x).2)
    refine ⟨i, (P.chart_source i x).mpr ?_⟩
    exact ⟨P.mem_patch (f x), mem_chart_source (Coord m) (P.triv (f x) x).2⟩
  · intro i hi
    have hq := (P.chart i).map_source hi
    have hpatch := ((P.chart_source i x).mp hi).1
    have hbase := (K.base_changes i.1 (f x) (K.base_source x hx)
      (P.patch_in i.1 hpatch)).1
    refine ⟨P.chart_eq i x hi, (hbase.restrictScalars ℝ).hasFDerivAt,
      smoothProductToAdapted K x hx i hi, P.smooth_J i _ hq,
      P.square_J i _ hq, fun k hk => P.change_J i k x hi hk,
      P.integrable i _ hq, K.vertical_complex i x hi hx, ?_⟩
    intro v
    have h := verticalLiftInChart_apply A K x hx i hi v
    rw [realLiftPositive A] at h
    exact h

/-- The base path with coordinates s₀ + thw. -/
def coordinateVelocityPath (K : AdaptedBundleChart P) (p : X)
    (w : Coord n) (h t : ℝ) : S :=
  K.base.symm (K.base (f p) + (t * h) • w)

/-- A local coordinate representative of horizontal transport, including
the common positive time interval and open initial neighborhood. The
product-chart and adapted-chart equations describe the same chosen lifts.
The real map in AdaptedProductLiftAt is the one whose two projections in
AdaptedHorizontalField are horizontalA and horizontalB. -/
def IsInitialRayTransport (A : OneZeroConnection P) (hA : CompleteConnection A)
    (K : AdaptedBundleChart P) (p : X) (w : Coord n) (h : ℝ)
    (Z : ℝ → Coord m → Coord m) : Prop :=
  let γ := coordinateVelocityPath K p w h
  γ 0 = f p ∧
  (∀ t ∈ timeInterval, γ t ∈ K.base.source ∧
    K.base (γ t) = K.base (f p) + (t * h) • w) ∧
  baseChartVelocity K.base γ 0 = h • w ∧
  ∃ (hγ : SmoothBundlePath n γ) (V : Set (Coord m)) (b : TransportTime)
      (σ : Coord m → FiberAt f (γ 0)),
    let c := fun u => chosenHorizontalCurve P A hA γ hγ
      (⟨0, le_rfl, zero_le_one⟩ : TransportTime) (σ u)
    0 < b.val ∧ IsOpen V ∧ (K.total p).2 ∈ V ∧
    (σ (K.total p).2).val = p ∧
    Z = (fun t u => (K.total (c u t)).2) ∧
    ContDiffOn ℝ ∞ (fun q : ℝ × Coord m => Z q.1 q.2) (Icc 0 b.val ×ˢ V) ∧
    ∀ u ∈ V, (σ u).val ∈ K.total.source ∧
      K.total (σ u).val = (K.base (f p), u) ∧
      c u 0 = (σ u).val ∧ SmoothTotal P (c u) ∧
      IsHorizontalOn A γ timeInterval (c u) ∧ Z 0 u = u ∧
      UnitIntervalProductLift A γ (c u) ∧
      ∀ t ∈ Icc 0 b.val, c u t ∈ K.total.source ∧
        K.total (c u t) = (K.base (γ t), Z t u) ∧
        AdaptedProductLiftAt A K (c u t) ∧
        let v := baseChartVelocity K.base γ t
        let q := (K.base (γ t), Z t u)
        HasDerivWithinAt (fun r => K.base (γ r)) v (Icc 0 b.val) t ∧
        HasDerivWithinAt (fun r => Z r u)
          (∑ j : Fin n, (v j • horizontalA A K q j +
            star (v j) • horizontalB A K q j)) (Icc 0 b.val) t

/-- Apply smooth horizontal transport and its Wirtinger variation to a
single ray. The interval criterion gives exactly the completeness needed
by the two imported theorems. Continuity of the distinguished lift supplies
a positive initial interval inside the adapted chart. -/
private theorem rayInitialVariation (A : OneZeroConnection P)
    (hcomplete : ∀ β : ℝ → S,
      SmoothIntervalInCharts (fun s : S => chartAt (Coord n) s) β →
      ∀ y : X, f y = β 0 →
        ∃ d : ℝ → X, d 0 = y ∧ UnitIntervalProductLift A β d)
    (K : AdaptedBundleChart P) (p : X) (hp : p ∈ K.total.source)
    (w : Coord n) (h : ℝ)
    (hstay : ∀ t ∈ timeInterval, K.base (f p) + (t * h) • w ∈ K.base.target) :
    let hA := (completeConnectionInIntervalCharts A).mpr hcomplete
    let γ := coordinateVelocityPath K p w h
    baseChartVelocity K.base γ 0 = h • w ∧
    DifferentiableAt ℝ (horizontalField A K γ 0) (K.total p).2 ∧
    ∃ Z : ℝ → Coord m → Coord m, IsInitialRayTransport A hA K p w h Z ∧
      ∀ v : Coord m,
        HasDerivWithinAt (fun r => dbar (Z r) (K.total p).2 v)
          (dbar (horizontalField A K γ 0) (K.total p).2 v) (Ici 0) 0 := by
  let hA : CompleteConnection A := (completeConnectionInIntervalCharts A).mpr hcomplete
  let γ := coordinateVelocityPath K p w h
  have hγ0 : γ 0 = f p := by
    change K.base.symm (K.base (f p) + (0 * h) • w) = f p
    rw [zero_mul, zero_smul, add_zero, K.base.left_inv (K.base_source p hp)]
  have hγ : SmoothBundlePath n γ :=
    smoothChartSegment K.base (fun s y hy hs => (K.base_changes s y hy hs).1)
      (K.base (f p)) w h hstay
  have hcoords (t : ℝ) (ht : t ∈ timeInterval) :
      γ t ∈ K.base.source ∧ K.base (γ t) = K.base (f p) + (t * h) • w :=
    ⟨K.base.map_target (hstay t ht), K.base.right_inv (hstay t ht)⟩
  let a : TransportTime := ⟨0, le_rfl, zero_le_one⟩
  let x : FiberAt f (γ a.val) := ⟨p, hγ0.symm⟩
  let c := chosenHorizontalCurve P A hA γ hγ a x
  have hs := Classical.choose_spec ((Classical.choose_spec
    (smoothHorizontalTransport P A hA γ hγ)).1 a x)
  have hc0 : c 0 = p := hs.1
  have hc : IsHorizontalOn A γ timeInterval c := hs.2.2.1
  have ht0 : (0 : ℝ) ∈ timeInterval := ⟨le_rfl, zero_le_one⟩
  have hx : c 0 ∈ K.total.source := by
    rw [hc0]
    exact hp
  have heq := adaptedChartEquation A K hγ hc ht0 hx
  have hspeed : HasDerivAt (fun r => K.base (γ r)) (h • w) 0 :=
    chartRaySpeed K.base (K.base (f p)) w h 0 (hstay 0 ht0)
  have huniq : UniqueDiffWithinAt ℝ timeInterval (0 : ℝ) :=
    uniqueDiffOn_Icc (show (0 : ℝ) < 1 from zero_lt_one) 0 ht0
  have hvel : baseChartVelocity K.base γ 0 = h • w :=
    (heq.2.1.derivWithin huniq).symm.trans
      (hspeed.hasDerivWithinAt.derivWithin huniq)
  have hd : DifferentiableAt ℝ (horizontalField A K γ 0) (K.total p).2 := by
    have hd' : DifferentiableAt ℝ (horizontalField A K γ 0) (K.total (c 0)).2 :=
      heq.2.2.1
    rw [hc0] at hd'
    exact hd'
  have htend : Tendsto c (𝓝[timeInterval] (0 : ℝ)) (𝓝 (c 0)) := hc.1 0 ht0
  have hn : ∀ᶠ y in 𝓝 (c 0), y ∈ K.total.source := K.total.open_source.mem_nhds hx
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ timeInterval → c t ∈ K.total.source :=
    eventually_nhdsWithin_iff.mp (htend.eventually hn)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hb : 0 < min (ε / 2) 1 := lt_min (half_pos hε) zero_lt_one
  let b : TransportTime := ⟨min (ε / 2) 1, hb.le, min_le_right _ _⟩
  have hseg : ∀ t ∈ Icc a.val b.val, c t ∈ K.total.source := by
    intro t ht
    have hnt : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2.trans (min_le_right (ε / 2) 1)
    have htball : t ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hnt]
      exact (ht.2.trans (min_le_left (ε / 2) 1)).trans_lt (half_lt_self hε)
    have himp : t ∈ timeInterval → c t ∈ K.total.source := hball htball
    exact himp ⟨hnt, ht1⟩
  obtain ⟨V, σ, hV, hpV, hσ, hcurves, _, hsmooth, hvar⟩ :=
    horizontalWirtingerVariation P A hA γ hγ a b hb x K hseg
  let Z : ℝ → Coord m → Coord m := fun t u =>
    (K.total (chosenHorizontalCurve P A hA γ hγ a (σ u) t)).2
  refine ⟨hvel, hd, Z, ?_, (hvar _ hpV).2.2⟩
  refine ⟨hγ0, hcoords, hvel, hγ, V, b, σ, hb, hV, hpV, ?_, rfl, hsmooth, ?_⟩
  · exact congrArg (fun y : FiberAt f (γ 0) => y.val) hσ
  · intro u hu
    obtain ⟨hus, hucoord, hu0, husm, huh, huz, hut⟩ := hcurves u hu
    refine ⟨hus, hucoord.trans (congrArg (fun s : S => (K.base s, u)) hγ0),
      hu0, husm, huh, huz,
      (smoothHorizontalUnitInterval A γ _).mp ⟨husm, huh⟩, ?_⟩
    intro t ht
    have H := hut t ht
    have hfield : HasDerivWithinAt (fun r => Z r u)
        (horizontalField A K γ t (Z t u)) (Icc 0 b.val) t := H.2.2.2.2
    unfold horizontalField at hfield
    exact ⟨H.1, H.2.1, adaptedProductLiftAt A K _ H.1, H.2.2.1, hfield⟩

/-- On a coordinate axis only the j-th summand survives. -/
private theorem initialFieldAtAxis (A : OneZeroConnection P)
    (K : AdaptedBundleChart P) (p : X) (γ : ℝ → S) (hγ0 : γ 0 = f p)
    (j : Fin n) (a : ℂ)
    (hv : baseChartVelocity K.base γ 0 = a • (Pi.single j (1 : ℂ) : Coord n))
    (z : Coord m) :
    horizontalField A K γ 0 z =
      a • horizontalA A K (K.base (f p), z) j +
      star a • horizontalB A K (K.base (f p), z) j := by
  unfold horizontalField
  simp only [hv, hγ0]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

end Rays

/-- For every coordinate axis and all sufficiently small positive h, the
smooth transports along h eⱼ and h i eⱼ recover both barred fiber derivatives.
The right derivatives M and N are evaluated on every fiber vector v.
Their first two equations are the initial horizontal variation equations.
The last two equations are the recovered coefficient derivatives. -/
theorem recoverFiberDerivativesFromVelocities
    (P : ComplexBundle n m Y f) (A : OneZeroConnection P) (hA : CompleteConnection A)
    (K : AdaptedBundleChart P) (p : X) (hp : p ∈ K.total.source) (j : Fin n) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      let e := (Pi.single j (1 : ℂ) : Coord n)
      let u := (K.total p).2
      let C := fun z : Coord m => horizontalA A K (K.base (f p), z) j
      let D := fun z : Coord m => horizontalB A K (K.base (f p), z) j
      0 < h ∧ ∃ Z W : ℝ → Coord m → Coord m,
        IsInitialRayTransport A hA K p e h Z ∧
        IsInitialRayTransport A hA K p (Complex.I • e) h W ∧
        DifferentiableAt ℝ C u ∧ DifferentiableAt ℝ D u ∧
        ∀ v : Coord m,
          let M := derivWithin (fun t => dbar (Z t) u v) (Ici 0) 0
          let N := derivWithin (fun t => dbar (W t) u v) (Ici 0) 0
          HasDerivWithinAt (fun t => dbar (Z t) u v) M (Ici 0) 0 ∧
          HasDerivWithinAt (fun t => dbar (W t) u v) N (Ici 0) 0 ∧
          M = (h : ℂ) • (dbar C u v + dbar D u v) ∧
          N = Complex.I • ((h : ℂ) • (dbar C u v - dbar D u v)) ∧
          dbar C u v = (2 * (h : ℂ))⁻¹ • (M - Complex.I • N) ∧
          dbar D u v = (2 * (h : ℂ))⁻¹ • (M + Complex.I • N) := by
  let e : Coord n := Pi.single j (1 : ℂ)
  have hs : K.base.target ∈ 𝓝 (K.base (f p)) :=
    K.base.open_target.mem_nhds (K.base.map_source (K.base_source p hp))
  have hcomplete := (completeConnectionInIntervalCharts A).mp hA
  filter_upwards [smallChartRays hs e (Complex.I • e)] with h hpaths
  obtain ⟨hpos, hstay⟩ := hpaths
  obtain ⟨hv₁, dF, Z, hZ, dZ⟩ :=
    rayInitialVariation A hcomplete K p hp e h (fun t ht => (hstay t ht).1)
  obtain ⟨hv₂, dG, W, hW, dW⟩ :=
    rayInitialVariation A hcomplete K p hp (Complex.I • e) h
      (fun t ht => (hstay t ht).2)
  let γ := coordinateVelocityPath K p e h
  let η := coordinateVelocityPath K p (Complex.I • e) h
  let F := horizontalField A K γ 0
  let G := horizontalField A K η 0
  let C := fun z : Coord m => horizontalA A K (K.base (f p), z) j
  let D := fun z : Coord m => horizontalB A K (K.base (f p), z) j
  have hv : baseChartVelocity K.base γ 0 = (h : ℂ) • e :=
    hv₁.trans (realVelocityScalar h e)
  have hw : baseChartVelocity K.base η 0 = ((h : ℂ) * Complex.I) • e :=
    hv₂.trans ((realVelocityScalar h (Complex.I • e)).trans
      (smul_smul (h : ℂ) Complex.I e))
  have hrbar : star (h : ℂ) = (h : ℂ) := Complex.conj_ofReal h
  have hibar : star ((h : ℂ) * Complex.I) = -((h : ℂ) * Complex.I) := by
    change (starRingEnd ℂ) ((h : ℂ) * Complex.I) = _
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have hF (z : Coord m) : F z = (h : ℂ) • (C z + D z) := by
    calc
      F z = (h : ℂ) • C z + star (h : ℂ) • D z :=
        initialFieldAtAxis A K p γ hZ.1 j (h : ℂ) hv z
      _ = _ := by rw [hrbar, smul_add]
  have hG (z : Coord m) : G z = Complex.I • ((h : ℂ) • (C z - D z)) := by
    calc
      G z = ((h : ℂ) * Complex.I) • C z + star ((h : ℂ) * Complex.I) • D z :=
        initialFieldAtAxis A K p η hW.1 j ((h : ℂ) * Complex.I) hw z
      _ = _ := by
        rw [hibar, neg_smul, ← sub_eq_add_neg, ← smul_sub,
          smul_smul Complex.I (h : ℂ), mul_comm Complex.I (h : ℂ)]
  have hn : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  obtain ⟨dC, dD, equations⟩ := invertFirstVariations
    (F := F) (G := G) (C := C) (D := D) dF dG hn hF hG
  refine ⟨hpos, Z, W, hZ, hW, dC, dD, ?_⟩
  intro v
  have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := by
    apply uniqueDiffWithinAt_Ici
  have hM := (dZ v).derivWithin hu
  have hN := (dW v).derivWithin hu
  simp only [hM, hN]
  exact ⟨dZ v, dW v, equations v⟩

end

end ComplexFiberBundle.Geometry.ParallelTransport
