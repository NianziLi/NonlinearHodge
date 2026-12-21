import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import NonlinearBKNMorphism.Geometry.KahlerFibrations.EqualityOfInducedConnections

noncomputable section

open Filter ChartedSpace IsManifold
open scoped Manifold Topology ContDiff
open NzLean.RelativelyKahlerFibrations.Lemma426

namespace NzLean.NonlinearHarmonicMetrics.CompatibleConnectionProjection

/- Nonlinear Higgs bundles, §5, Definition 5.3, source line 1845.
This is the realization step used when choosing a principal connection
inducing a prescribed principal dbar operator.

We use the real principal atlas, connection and smooth tangent plots of
Lemma 4.26. The complex chart models B and L represent tangent spaces
of the base and group. T is the real tangent model of the total space.
The fundamental vector is the differential of the actual orbit map. -/

section Charts

variable {𝕜 V U M N : Type} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [TopologicalSpace M] [ChartedSpace V M]
  [TopologicalSpace N] [ChartedSpace U N]

private theorem inCharts {f : M → N} {x : M} :
    ContMDiffAt 𝓘(𝕜,V) 𝓘(𝕜,U) ∞ f x ↔
      ContinuousAt f x ∧ ContDiffAt 𝕜 ∞
        (fun w : V => chartAt U (f x) (f ((chartAt V x).symm w)))
        (chartAt V x x) := by
  constructor
  · intro h
    refine ⟨h.continuousAt, ?_⟩
    have hd := (contMDiffAt_iff.mp h).2
    exact hd.contDiffAt (Filter.mem_of_superset Filter.univ_mem
      (fun w _ => ⟨w, rfl⟩))
  · rintro ⟨hc, hd⟩
    exact contMDiffAt_iff.mpr ⟨hc, hd.contDiffWithinAt⟩

private theorem inChartsD {f : M → N} {x : M} {D : V →L[𝕜] U}
    (h : HasMFDerivAt 𝓘(𝕜,V) 𝓘(𝕜,U) f x D) :
    HasFDerivAt
      (fun w : V => chartAt U (f x) (f ((chartAt V x).symm w)))
      D (chartAt V x x) := by
  exact h.2.hasFDerivAt (Filter.mem_of_superset Filter.univ_mem
    (fun w _ => ⟨w, rfl⟩))

private theorem chartForward [IsManifold 𝓘(𝕜,V) ∞ M]
    {x y : M} (hy : y ∈ (chartAt V x).source) :
    ContMDiffAt 𝓘(𝕜,V) 𝓘(𝕜,V) ∞ (chartAt V x) y := by
  have h : ContMDiffOn 𝓘(𝕜,V) 𝓘(𝕜,V) ∞
      (chartAt V x) (chartAt V x).source := by
    apply contMDiffOn_chart
  exact h.contMDiffAt ((chartAt V x).open_source.mem_nhds hy)

private theorem chartBackward [IsManifold 𝓘(𝕜,V) ∞ M]
    {x : M} {w : V} (hw : w ∈ (chartAt V x).target) :
    ContMDiffAt 𝓘(𝕜,V) 𝓘(𝕜,V) ∞ (chartAt V x).symm w := by
  have h : ContMDiffOn 𝓘(𝕜,V) 𝓘(𝕜,V) ∞
      (chartAt V x).symm (chartAt V x).target := by
    apply contMDiffOn_chart_symm
  exact h.contMDiffAt ((chartAt V x).open_target.mem_nhds hw)

private theorem chainApply {R O : Type}
    [NormedAddCommGroup R] [NormedSpace 𝕜 R]
    [TopologicalSpace O] [ChartedSpace R O]
    {f : M → N} {k : N → O} {x : M}
    (hf : MDifferentiableAt 𝓘(𝕜,V) 𝓘(𝕜,U) f x)
    (hk : MDifferentiableAt 𝓘(𝕜,U) 𝓘(𝕜,R) k (f x)) (v : V) :
    tangentD 𝕜 V R (k ∘ f) x v =
      tangentD 𝕜 U R k (f x) (tangentD 𝕜 V U f x v) := by
  exact congrArg (fun A : V →L[𝕜] R => A v)
    (hk.hasMFDerivAt.comp x hf.hasMFDerivAt).mfderiv

end Charts

/- Smoothness at the center of an individual chart follows from its
inverse identities. For first derivatives away from the center we use
restriction of scalars on the complex manifolds. -/
private def DiffCharts (V M : Type) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [TopologicalSpace M] [ChartedSpace V M] : Prop :=
  (∀ x y : M, y ∈ (chartAt V x).source →
    MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) (chartAt V x) y) ∧
  (∀ (x : M) (w : V), w ∈ (chartAt V x).target →
    MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) (chartAt V x).symm w)

private theorem realCharts (V M : Type) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [TopologicalSpace M] [ChartedSpace V M]
    [IsManifold 𝓘(ℝ,V) ∞ M] : DiffCharts V M := by
  constructor
  · intro x y hy
    exact (chartForward (𝕜 := ℝ) (V := V) (x := x) hy).mdifferentiableAt (by simp)
  · intro x w hw
    exact (chartBackward (𝕜 := ℝ) (V := V) (x := x) hw).mdifferentiableAt (by simp)

section Restriction

variable {V U M N : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace ℂ U]
  [IsScalarTower ℝ ℂ U]
  [TopologicalSpace M] [ChartedSpace V M]
  [TopologicalSpace N] [ChartedSpace U N]

private theorem realD {f : M → N} {x : M}
    (h : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,U) f x) :
    HasMFDerivAt 𝓘(ℝ,V) 𝓘(ℝ,U) f x
      ((tangentD ℂ V U f x).restrictScalars ℝ) := by
  let F : V → U := fun w => chartAt U (f x) (f ((chartAt V x).symm w))
  have hd : HasFDerivAt F (tangentD ℂ V U f x) (chartAt V x x) :=
    inChartsD h.hasMFDerivAt
  have hr : HasFDerivAt F ((tangentD ℂ V U f x).restrictScalars ℝ)
      (chartAt V x x) := hd.restrictScalars ℝ
  exact ⟨h.continuousAt, hr.hasFDerivWithinAt⟩

/-- The underlying real differential of a holomorphic map commutes with i. -/
private theorem complexD {f : M → N} {x : M}
    (h : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,U) f x) (v : V) :
    tangentD ℝ V U f x (Complex.I • v) =
      Complex.I • tangentD ℝ V U f x v := by
  have he : tangentD ℝ V U f x =
      (tangentD ℂ V U f x).restrictScalars ℝ := (realD h).mfderiv
  rw [he]
  exact map_smul (tangentD ℂ V U f x) Complex.I v

end Restriction

private theorem complexCharts (V M : Type) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [TopologicalSpace M] [ChartedSpace V M]
    [IsManifold 𝓘(ℂ,V) ∞ M] : DiffCharts V M := by
  constructor
  · intro x y hy
    have hc := chartForward (𝕜 := ℂ) (V := V) (x := x) hy
    exact (realD (hc.mdifferentiableAt (by simp))).mdifferentiableAt
  · intro x w hw
    have hc := chartBackward (𝕜 := ℂ) (V := V) (x := x) hw
    exact (realD (hc.mdifferentiableAt (by simp))).mdifferentiableAt

def mulI (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] : V →L[ℝ] V :=
  (Complex.I • ContinuousLinearMap.id ℂ V).restrictScalars ℝ

private theorem twiceI {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (v : V) : Complex.I • (Complex.I • v) = -v := by
  rw [← mul_smul, Complex.I_mul_I, neg_one_smul]

private theorem nearby {Z M : Type} [TopologicalSpace Z] [TopologicalSpace M]
    {p : Z → M} {a : Z} {s : Set M} (hp : ContinuousAt p a)
    (ho : IsOpen s) (ha : p a ∈ s) : ∀ᶠ z in 𝓝 a, p z ∈ s := by
  have h : Tendsto p (𝓝 a) (𝓝 (p a)) := hp
  exact h.eventually (show ∀ᶠ y in 𝓝 (p a), y ∈ s from ho.mem_nhds ha)

section Plots

variable {W Z V U M N : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace Z] [ChartedSpace W Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [TopologicalSpace M] [ChartedSpace V M]
  [TopologicalSpace N] [ChartedSpace U N]

private theorem centerTransition (x : M) :
    ContDiffAt ℝ ∞ (fun w : V => (chartAt V x) ((chartAt V x).symm w))
      (chartAt V x x) := by
  let e := chartAt V x
  have he : (fun w : V => e (e.symm w)) =ᶠ[𝓝 (e x)] (id : V → V) := by
    filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source V x))]
      with w hw
    exact e.right_inv hw
  have hi : ContDiffAt ℝ ∞ (id : V → V) (e x) := contDiffAt_id
  exact hi.congr_of_eventuallyEq he

private theorem centerForward (x : M) :
    ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (chartAt V x) x := by
  refine inCharts.mpr ⟨(chartAt V x).continuousAt (mem_chart_source V x), ?_⟩
  exact centerTransition (V := V) x

private theorem centerBackward (x : M) :
    ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (chartAt V x).symm (chartAt V x x) := by
  let e := chartAt V x
  have hx : x ∈ e.source := mem_chart_source V x
  refine inCharts.mpr ⟨e.symm.continuousAt (e.map_source hx), ?_⟩
  change ContDiffAt ℝ ∞
    (fun w : V => chartAt V (e.symm (e x)) (e.symm w)) (e x)
  rw [e.left_inv hx]
  exact centerTransition (V := V) x

private theorem modelSmooth {f : V → U} {x : V} (h : ContDiffAt ℝ ∞ f x) :
    ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,U) ∞ f x :=
  inCharts.mpr ⟨h.continuousAt, h⟩

private theorem modelCoordinates {f : Z → V} {a : Z}
    (h : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ f a) :
    ContDiffAt ℝ ∞ (fun w : W => f ((chartAt W a).symm w)) (chartAt W a a) :=
  (inCharts.mp h).2

private theorem smoothGerm {f g : Z → V} {a : Z}
    (h : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ f a) (he : g =ᶠ[𝓝 a] f) :
    ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ g a := by
  exact h.congr_of_eventuallyEq he

private theorem postLinear (D : V →L[ℝ] U) {f : Z → V} {a : Z}
    (h : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ f a) :
    ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,U) ∞ (fun z => D (f z)) a := by
  have hd : ContDiffAt ℝ ∞ D (f a) := D.contDiff.contDiffAt
  exact (modelSmooth hd).comp a h

/-- Compose a map given by smooth model coordinates with a smooth map
between normed spaces. Keeping the inner function explicit also applies
when its values are pairs. -/
private theorem smoothAfter {F : Z → V} {k : V → U} {a : Z}
    (hc : ContinuousAt F a)
    (hd : ContDiffAt ℝ ∞ (fun w : W => F ((chartAt W a).symm w))
      (chartAt W a a))
    (hk : ContDiffAt ℝ ∞ k (F a)) :
    ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,U) ∞ (fun z => k (F z)) a := by
  have hm : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ F a :=
    inCharts.mpr ⟨hc, hd⟩
  exact (modelSmooth hk).comp a hm

private theorem smoothPair {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {f : Z → V} {g : Z → U} {a : Z} {k : V × U → R}
    (hf : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ f a)
    (hg : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,U) ∞ g a)
    (hk : ContDiffAt ℝ ∞ k (f a, g a)) :
    ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,R) ∞ (fun z => k (f z, g z)) a := by
  exact smoothAfter (W := W) (Z := Z) (V := V × U) (U := R)
    (F := fun z : Z => (f z, g z)) (k := k) (a := a)
    (hf.continuousAt.prodMk hg.continuousAt)
    ((modelCoordinates hf).prodMk (modelCoordinates hg)) hk

private theorem productCoordinates {f : Z × ℝ → V} {a : Z} :
    ContMDiffAt ((𝓘(ℝ,W)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,V) ∞ f (a,0) ↔
      ContinuousAt f (a,0) ∧ ContDiffAt ℝ ∞
        (fun y : W × ℝ => f ((chartAt W a).symm y.1, y.2))
        (chartAt W a a, 0) := by
  constructor
  · intro h
    refine ⟨h.continuousAt, ?_⟩
    have hd := (contMDiffAt_iff.mp h).2
    exact hd.contDiffAt (Filter.mem_of_superset Filter.univ_mem
      (fun y _ => ⟨y, rfl⟩))
  · rintro ⟨hc, hd⟩
    exact contMDiffAt_iff.mpr ⟨hc, hd.contDiffWithinAt⟩

private theorem lineSmooth {a : Z} {l w : Z → V}
    (hl : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ l a)
    (hw : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ w a) :
    ContMDiffAt ((𝓘(ℝ,W)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,V) ∞
      (fun z : Z × ℝ => l z.1 + z.2 • w z.1) (a,0) := by
  apply productCoordinates.mpr
  constructor
  · have h₁ : ContinuousAt (Prod.fst : Z × ℝ → Z) (a,0) :=
      continuous_fst.continuousAt
    have h₂ : ContinuousAt (Prod.snd : Z × ℝ → ℝ) (a,0) :=
      continuous_snd.continuousAt
    exact (hl.continuousAt.comp h₁).add (h₂.smul (hw.continuousAt.comp h₁))
  · let b : W × ℝ := (chartAt W a a, 0)
    have h₁ : ContDiffAt ℝ ∞ (Prod.fst : W × ℝ → W) b :=
      contDiff_fst.contDiffAt
    have h₂ : ContDiffAt ℝ ∞ (Prod.snd : W × ℝ → ℝ) b :=
      contDiff_snd.contDiffAt
    exact ((modelCoordinates hl).comp b h₁).add
      (h₂.smul ((modelCoordinates hw).comp b h₁))

/-- Differentiating the inverse identity in coordinates recovers the
original tangent vector, even for a chart centered at another point. -/
private theorem undoChart (r : DiffCharts V M) (x y : M)
    (hy : y ∈ (chartAt V x).source) (v : V) :
    tangentD ℝ V V (chartAt V x).symm (chartAt V x y)
      (tangentD ℝ V V (chartAt V x) y v) = v := by
  let e := chartAt V x
  let d := chartAt V y
  let D : V →L[ℝ] V :=
    (tangentD ℝ V V e.symm (e y)).comp (tangentD ℝ V V e y)
  have h₁ : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) e y := r.1 x y hy
  have h₂ : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) e.symm (e y) :=
    r.2 x (e y) (e.map_source hy)
  have hc : HasMFDerivAt 𝓘(ℝ,V) 𝓘(ℝ,V) (e.symm ∘ e) y D :=
    h₂.hasMFDerivAt.comp y h₁.hasMFDerivAt
  have hd : HasFDerivAt (fun w : V => chartAt V (e.symm (e y))
      (e.symm (e (d.symm w)))) D (d y) := inChartsD hc
  rw [e.left_inv hy] at hd
  have hs : y ∈ d.source := mem_chart_source V y
  have ht : d y ∈ d.target := d.map_source hs
  have hu : d.symm (d y) ∈ e.source := by
    rw [d.left_inv hs]
    exact hy
  have he : (id : V → V) =ᶠ[𝓝 (d y)]
      (fun w : V => d (e.symm (e (d.symm w)))) := by
    filter_upwards [d.open_target.mem_nhds ht,
      nearby (d.symm.continuousAt ht) e.open_source hu] with w hw hw'
    change w = d (e.symm (e (d.symm w)))
    rw [e.left_inv hw', d.right_inv hw]
  have hid : HasFDerivAt (id : V → V) D (d y) :=
    hd.congr_of_eventuallyEq he
  have hi : HasFDerivAt (id : V → V) (ContinuousLinearMap.id ℝ V) (d y) :=
    (ContinuousLinearMap.id ℝ V).hasFDerivAt
  exact congrArg (fun A : V →L[ℝ] V => A v) (hid.unique hi)

private theorem curveD {c : ℝ → V}
    (hc : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,V) c 0) :
    fderiv ℝ c 0 1 = tangentD ℝ ℝ V c 0 1 := by
  have hd : HasFDerivAt c (tangentD ℝ ℝ V c 0) 0 :=
    inChartsD hc.hasMFDerivAt
  exact congrArg (fun D : ℝ →L[ℝ] V => D 1) hd.fderiv

/-- The differential of a model-to-manifold map takes a curve velocity
to the velocity of its image. -/
private theorem curveImage (f : V → M) (c : ℝ → V) (D : ℝ →L[ℝ] V)
    (q v : V) (hc : HasFDerivAt c D 0) (hq : c 0 = q) (hv : D 1 = v)
    (hf : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) f q) :
    f (c 0) = f q ∧
    MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,V) (fun t => f (c t)) 0 ∧
    tangentD ℝ ℝ V (fun t => f (c t)) 0 1 = tangentD ℝ V V f q v := by
  have hm : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,V) c 0 D :=
    ⟨hc.continuousAt, hc.hasFDerivWithinAt⟩
  have hf' : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) f (c 0) := by
    rw [hq]
    exact hf
  have h := hf'.hasMFDerivAt.comp (0 : ℝ) hm
  refine ⟨congrArg f hq, h.mdifferentiableAt, ?_⟩
  have he : tangentD ℝ ℝ V (fun t => f (c t)) 0 1 =
      tangentD ℝ V V f (c 0) (D 1) :=
    congrArg (fun A : ℝ →L[ℝ] V => A 1) h.mfderiv
  rw [hq, hv] at he
  exact he

private theorem lineImage (f : V → M) (q v : V)
    (hf : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) f q) :
    f (q + (0 : ℝ) • v) = f q ∧
    MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,V) (fun t : ℝ => f (q + t • v)) 0 ∧
    tangentD ℝ ℝ V (fun t : ℝ => f (q + t • v)) 0 1 =
      tangentD ℝ V V f q v := by
  let D : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hD : HasFDerivAt D D (0 : ℝ) := D.hasFDerivAt
  have hc : HasFDerivAt (fun t : ℝ => q + t • v) D 0 := hD.const_add q
  have hq : q + (0 : ℝ) • v = q := by rw [zero_smul, add_zero]
  have hv : D 1 = v := by
    change (1 : ℝ) • v = v
    exact one_smul ℝ v
  exact curveImage (V := V) (M := M) f (fun t : ℝ => q + t • v)
    D q v hc hq hv hf

/-- Affine lines in a chart realize a smooth family of coordinate
vectors as velocities of genuine curves. -/
private theorem chartPlot (r : DiffCharts V M) (x : M)
    {a : Z} {l w : Z → V}
    (hl : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ l a)
    (hw : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ w a)
    (hx : l a = chartAt V x x) :
    TangentPlot V W a (fun z => (chartAt V x).symm (l z))
      (fun z => tangentD ℝ V V (chartAt V x).symm (l z) (w z)) := by
  let e := chartAt V x
  have ht : l a ∈ e.target := by
    rw [hx]
    exact e.map_source (mem_chart_source V x)
  refine ⟨fun z : Z × ℝ => e.symm (l z.1 + z.2 • w z.1), ?_, ?_⟩
  · have hs : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ e.symm
        (l a + (0 : ℝ) • w a) := by
      rw [zero_smul, add_zero, hx]
      exact centerBackward (V := V) x
    exact hs.comp (a, (0 : ℝ)) (lineSmooth hl hw)
  · filter_upwards [nearby hl.continuousAt e.open_target ht] with z hz
    exact lineImage (V := V) (M := M) e.symm (l z) (w z) (r.2 x _ hz)

private theorem mapPlot {f : M → N} (hf : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,U) ∞ f)
    {a : Z} {p : Z → M} {v : Z → V} (hv : TangentPlot V W a p v) :
    TangentPlot U W a (f ∘ p) (fun z => tangentD ℝ V U f (p z) (v z)) := by
  obtain ⟨c, hc, he⟩ := hv
  refine ⟨f ∘ c, (hf (c (a,0))).comp (a, (0 : ℝ)) hc, ?_⟩
  filter_upwards [he] with z hz
  have hd := (hf (c (z,0))).mdifferentiableAt (by simp)
  refine ⟨congrArg f hz.1,
    (hd.hasMFDerivAt.comp 0 hz.2.1.hasMFDerivAt).mdifferentiableAt, ?_⟩
  have h : tangentD ℝ ℝ U (fun t : ℝ => f (c (z,t))) 0 1 =
      tangentD ℝ V U f (c (z,0))
        (tangentD ℝ ℝ V (fun t : ℝ => c (z,t)) 0 1) :=
    chainApply hz.2.1 hd 1
  rw [hz.1, hz.2.2] at h
  exact h

/-- The velocity depends smoothly on the parameter of a smooth family
of curves, by taking a partial Fréchet derivative. -/
private theorem velocity {f : Z × ℝ → V} {a : Z}
    (hf : ContMDiffAt ((𝓘(ℝ,W)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,V) ∞ f (a,0)) :
    ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞
      (fun z => fderiv ℝ (fun t : ℝ => f (z,t)) 0 1) a := by
  let e := chartAt W a
  let F : W → ℝ → V := fun w t => f (e.symm w,t)
  have hF : ContDiffAt ℝ ∞ (Function.uncurry F) (e a, 0) :=
    (productCoordinates.mp hf).2
  have h₀ : ContDiffAt ℝ ∞ (fun _ : W => (0 : ℝ)) (e a) := contDiffAt_const
  have hd : ContDiffAt ℝ ∞ (fun w => fderiv ℝ (F w) 0) (e a) :=
    ContDiffAt.fderiv (f := F) (g := fun _ : W => (0 : ℝ)) hF h₀ (by simp)
  have h₁ : ContDiffAt ℝ ∞ (fun _ : W => (1 : ℝ)) (e a) := contDiffAt_const
  have hv : ContDiffAt ℝ ∞ (fun w => fderiv ℝ (F w) 0 1) (e a) :=
    hd.clm_apply h₁
  have he : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ e a := centerForward (V := W) a
  apply smoothGerm ((modelSmooth hv).comp a he)
  filter_upwards [e.open_source.mem_nhds (mem_chart_source W a)] with z hz
  change fderiv ℝ (fun t : ℝ => f (z,t)) 0 1 =
    fderiv ℝ (fun t : ℝ => f (e.symm (e z),t)) 0 1
  rw [e.left_inv hz]

private theorem plotCoordinates (r : DiffCharts V M)
    {a : Z} {p : Z → M} {v : Z → V}
    (hp : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ p a)
    (hv : TangentPlot V W a p v) :
    ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞
      (fun z => tangentD ℝ V V (chartAt V (p a)) (p z) (v z)) a := by
  obtain ⟨c, hc, he⟩ := hv
  let e := chartAt V (p a)
  have hx : p a ∈ e.source := mem_chart_source V (p a)
  have he₀ : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ e (c (a,0)) := by
    rw [he.self_of_nhds.1]
    exact centerForward (V := V) (p a)
  have hχ : ContMDiffAt ((𝓘(ℝ,W)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,V) ∞
      (fun q : Z × ℝ => e (c q)) (a,0) := he₀.comp (a, (0 : ℝ)) hc
  apply smoothGerm (velocity hχ)
  filter_upwards [he, nearby hp.continuousAt e.open_source hx] with z hz hmem
  have hm : c (z,0) ∈ e.source := by
    rw [hz.1]
    exact hmem
  have hd : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) e (c (z,0)) :=
    r.1 (p a) _ hm
  have hc' : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,V)
      (fun t : ℝ => e (c (z,t))) 0 :=
    (hd.hasMFDerivAt.comp 0 hz.2.1.hasMFDerivAt).mdifferentiableAt
  have h : fderiv ℝ (fun t : ℝ => e (c (z,t))) 0 1 =
      tangentD ℝ V V e (c (z,0))
        (tangentD ℝ ℝ V (fun t : ℝ => c (z,t)) 0 1) :=
    (curveD hc').trans (chainApply hz.2.1 hd 1)
  rw [hz.1, hz.2.2] at h
  exact h.symm

private theorem plotOfCoordinates (r : DiffCharts V M)
    {a : Z} {p : Z → M} {v : Z → V}
    (hp : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ p a)
    (hv : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞
      (fun z => tangentD ℝ V V (chartAt V (p a)) (p z) (v z)) a) :
    TangentPlot V W a p v := by
  let e := chartAt V (p a)
  have hx : p a ∈ e.source := mem_chart_source V (p a)
  have hl : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ (fun z => e (p z)) a :=
    (centerForward (V := V) (p a)).comp a hp
  obtain ⟨c, hc, h⟩ := chartPlot r (p a) hl hv rfl
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, nearby hp.continuousAt e.open_source hx] with z hz hm
  exact ⟨hz.1.trans (e.left_inv hm), hz.2.1,
    hz.2.2.trans (undoChart r (p a) (p z) hm (v z))⟩

private theorem addPlot (r : DiffCharts V M)
    {a : Z} {p : Z → M} {v w : Z → V}
    (hp : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ p a)
    (hv : TangentPlot V W a p v) (hw : TangentPlot V W a p w) :
    TangentPlot V W a p (fun z => v z + w z) := by
  apply plotOfCoordinates r hp
  simp only [map_add]
  exact smoothPair (k := fun q : V × V => q.1 + q.2)
    (plotCoordinates r hp hv) (plotCoordinates r hp hw)
    (contDiff_fst.contDiffAt.add contDiff_snd.contDiffAt)

private theorem fixedPlot (r : DiffCharts V M) (x : M)
    {a : Z} {v : Z → V} (hv : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ v a) :
    TangentPlot V W a (fun _ : Z => x) v := by
  have hp : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ (fun _ : Z => x) a := by
    apply contMDiffAt_const
  apply plotOfCoordinates r hp
  exact postLinear (tangentD ℝ V V (chartAt V x) x) hv

private theorem complexPlot [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [IsManifold 𝓘(ℂ,V) ∞ M]
    {a : Z} {p : Z → M} {v : Z → V}
    (hp : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ p a)
    (hv : TangentPlot V W a p v) :
    TangentPlot V W a p (fun z => Complex.I • v z) := by
  let e := chartAt V (p a)
  have hx : p a ∈ e.source := mem_chart_source V (p a)
  apply plotOfCoordinates (complexCharts V M) hp
  apply smoothGerm (postLinear (mulI V) (plotCoordinates (complexCharts V M) hp hv))
  filter_upwards [nearby hp.continuousAt e.open_source hx] with z hz
  have hc : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,V) ∞ e (p z) :=
    chartForward (𝕜 := ℂ) (V := V) (x := p a) hz
  exact complexD (hc.mdifferentiableAt (by simp)) (v z)

/-- A smooth one-form evaluates smoothly on a smooth tangent plot. -/
private theorem evalOne (r : DiffCharts V M) {α : M → V → U}
    (hα : SmoothOne V U α) {a : Z} {p : Z → M} {v : Z → V}
    (hp : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ p a)
    (hv : TangentPlot V W a p v) :
    ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,U) ∞ (fun z => α (p z) (v z)) a := by
  let e := chartAt V (p a)
  let w : Z → V := fun z => tangentD ℝ V V e (p z) (v z)
  have hx : p a ∈ e.source := mem_chart_source V (p a)
  have hl : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ (fun z => e (p z)) a :=
    (centerForward (V := V) (p a)).comp a hp
  have hw : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ w a := plotCoordinates r hp hv
  have hk : ContDiffAt ℝ ∞ (fun q : V × V =>
      α (e.symm q.1) (tangentD ℝ V V e.symm q.1 q.2)) (e (p a), w a) :=
    hα (p a) (w a)
  apply smoothGerm (smoothPair hl hw hk)
  filter_upwards [nearby hp.continuousAt e.open_source hx] with z hz
  rw [e.left_inv hz]
  exact congrArg (α (p z)) (undoChart r (p a) (p z) hz (v z)).symm

end Plots

/-- Evaluate a composite one-form on the tangent plot of an inverse chart. -/
private theorem precomposeAt {V U M W : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace M] [ChartedSpace V M]
    (r : DiffCharts V M) {α : M → V → U} {J : M → V → V}
    (hα : SmoothOne V U α) (hJ : SmoothLift V V (id : M → M) J)
    (x : M) {a : W} {l w : W → V} (hl : ContDiffAt ℝ ∞ l a)
    (hw : ContDiffAt ℝ ∞ w a) (hx : l a = chartAt V x x) :
    ContDiffAt ℝ ∞ (fun z => α ((chartAt V x).symm (l z))
      (J ((chartAt V x).symm (l z))
        (tangentD ℝ V V (chartAt V x).symm (l z) (w z)))) a := by
  let e := chartAt V x
  let p : W → M := fun z => e.symm (l z)
  let v : W → V := fun z => tangentD ℝ V V e.symm (l z) (w z)
  have he : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ e.symm (l a) := by
    rw [hx]
    exact centerBackward (V := V) x
  have hp : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ p a :=
    he.comp a (modelSmooth hl)
  have hv : TangentPlot V W a p v := chartPlot r x (modelSmooth hl) (modelSmooth hw) hx
  have hj : TangentPlot V W a p (fun z => J (p z) (v z)) := hJ W W a p v hp hv
  exact (inCharts.mp (evalOne r hα hp hj)).2

/-- For a right principal action the equivariance factor is Ad of the inverse. -/
abbrev adjointInv (L : Type) [NormedAddCommGroup L] [NormedSpace ℝ L]
    {H : Type} [Group H] [TopologicalSpace H] [ChartedSpace L H] (g : H) :
    L →L[ℝ] L :=
  tangentD ℝ L L (fun k : H => g⁻¹ * k * g) 1

private theorem conjugationHolomorphic {L H : Type}
    [NormedAddCommGroup L] [NormedSpace ℂ L]
    [Group H] [TopologicalSpace H] [ChartedSpace L H]
    [LieGroup 𝓘(ℂ,L) ∞ H] (g : H) :
    ContMDiffAt 𝓘(ℂ,L) 𝓘(ℂ,L) ∞ (fun k : H => g⁻¹ * k * g) 1 := by
  have hl : ContMDiffAt 𝓘(ℂ,L) 𝓘(ℂ,L) ∞ (fun _ : H => g⁻¹) (1 : H) := by
    apply contMDiffAt_const
  have hr : ContMDiffAt 𝓘(ℂ,L) 𝓘(ℂ,L) ∞ (fun _ : H => g) (1 : H) := by
    apply contMDiffAt_const
  have hi : ContMDiffAt 𝓘(ℂ,L) 𝓘(ℂ,L) ∞ (id : H → H) (1 : H) := by
    apply contMDiffAt_id
  exact (hl.mul hi).mul hr

section Bundle

variable {B L T S H P : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace S] [ChartedSpace B S]
  [Group H] [TopologicalSpace H] [ChartedSpace L H]
  [TopologicalSpace P] [ChartedSpace T P]

abbrev projectionD (π : PrincipalAtlas ℝ B L T S H P) (p : P) : T →L[ℝ] B :=
  tangentD ℝ T B π.proj p

abbrev fundamental (π : PrincipalAtlas ℝ B L T S H P) (p : P) : L →L[ℝ] T :=
  tangentD ℝ L T (fun g : H => π.act (p,g)) 1

abbrev translationD (π : PrincipalAtlas ℝ B L T S H P) (g : H) (p : P) : T →L[ℝ] T :=
  tangentD ℝ T T (fun q : P => π.act (q,g)) p

private theorem orbitDifferentiable (π : PrincipalAtlas ℝ B L T S H P)
    (p : P) (g : H) :
    MDifferentiableAt 𝓘(ℝ,L) 𝓘(ℝ,T) (fun k : H => π.act (p,k)) g := by
  have hc : ContMDiffAt 𝓘(ℝ,L) 𝓘(ℝ,T) ∞ (fun _ : H => p) g := by
    apply contMDiffAt_const
  have hi : ContMDiffAt 𝓘(ℝ,L) 𝓘(ℝ,L) ∞ (id : H → H) g := by
    apply contMDiffAt_id
  exact ((π.regularAct (p,g)).comp g (hc.prodMk hi)).mdifferentiableAt (by simp)

private theorem translationDifferentiable (π : PrincipalAtlas ℝ B L T S H P)
    (g : H) (p : P) :
    MDifferentiableAt 𝓘(ℝ,T) 𝓘(ℝ,T) (fun q : P => π.act (q,g)) p := by
  have hc : ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,L) ∞ (fun _ : P => g) p := by
    apply contMDiffAt_const
  have hi : ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,T) ∞ (id : P → P) p := by
    apply contMDiffAt_id
  exact ((π.regularAct (p,g)).comp p (hi.prodMk hc)).mdifferentiableAt (by simp)

variable {π : PrincipalAtlas ℝ B L T S H P}

private theorem splitVector (A : PrincipalConnection π) (p : P) (u : T) :
    A.horizontal p (projectionD π p u) + fundamental π p (A.form p u) = u :=
  A.decompose p u

private theorem horizontalBase (A : PrincipalConnection π) (p : P) (b : B) :
    projectionD π p (A.horizontal p b) = b := A.splits p b

private theorem verticalForm (A : PrincipalConnection π) (p : P) (ξ : L) :
    A.form p (fundamental π p ξ) = ξ := A.reproduces p ξ

private theorem horizontalRight (A : PrincipalConnection π) (g : H) (p : P) (b : B) :
    translationD π g p (A.horizontal p b) = A.horizontal (π.act (p,g)) b :=
  A.invariant g p b

private theorem formRight (A : PrincipalConnection π) (g : H) (p : P) (u : T) :
    A.form (π.act (p,g)) (translationD π g p u) = adjointInv L g (A.form p u) :=
  A.formEquivariant g p u

/-- The splitting identifies the vertical tangent space with the Lie
algebra. Its inverse is the restriction of the connection form. -/
private theorem verticalBase (A : PrincipalConnection π) (p : P) (ξ : L) :
    projectionD π p (fundamental π p ξ) = 0 := by
  have h := splitVector A p (fundamental π p ξ)
  rw [verticalForm] at h
  have hh : A.horizontal p (projectionD π p (fundamental π p ξ)) = 0 :=
    add_right_cancel (h.trans (zero_add _).symm)
  calc
    _ = projectionD π p (A.horizontal p (projectionD π p (fundamental π p ξ))) :=
      (horizontalBase A p _).symm
    _ = 0 := by rw [hh, map_zero]

variable [NormedSpace ℂ L] [IsScalarTower ℝ ℂ L]

/-- In a principal frame the orbit is k ↦ (s,gk), with velocity
(0,dL_g ξ). Globally these velocities are obtained by applying the smooth
action to a smooth family of curves based at the group identity. -/
private theorem fundamentalPlot [IsManifold 𝓘(ℂ,L) ∞ H]
    (π : PrincipalAtlas ℝ B L T S H P)
    {W Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace Z] [ChartedSpace W Z] [IsManifold 𝓘(ℝ,W) ∞ Z]
    {a : Z} {p : Z → P} {ξ : Z → L}
    (hp : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,T) ∞ p a)
    (hξ : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,L) ∞ ξ a) :
    TangentPlot T W a p (fun z => fundamental π (p z) (ξ z)) := by
  obtain ⟨c, hc, he⟩ := fixedPlot (complexCharts L H) (1 : H) hξ
  have hf : ContMDiffAt ((𝓘(ℝ,W)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,W) ∞
      (Prod.fst : Z × ℝ → Z) (a,0) := contMDiff_fst _
  have hpair := (hp.comp (a, (0 : ℝ)) hf).prodMk hc
  refine ⟨fun q : Z × ℝ => π.act (p q.1,c q), ?_, ?_⟩
  · exact (π.regularAct (p a,c (a,0))).comp (a, (0 : ℝ)) hpair
  · filter_upwards [he] with z hz
    have hd := orbitDifferentiable π (p z) (c (z,0))
    refine ⟨(congrArg (fun k : H => π.act (p z,k)) hz.1).trans (π.rightOne _),
      (hd.hasMFDerivAt.comp 0 hz.2.1.hasMFDerivAt).mdifferentiableAt, ?_⟩
    have h : tangentD ℝ ℝ T (fun t : ℝ => π.act (p z,c (z,t))) 0 1 =
        tangentD ℝ L T (fun k : H => π.act (p z,k)) (c (z,0))
          (tangentD ℝ ℝ L (fun t : ℝ => c (z,t)) 0 1) :=
      chainApply hz.2.1 hd 1
    rw [hz.1, hz.2.2] at h
    exact h

section RightAction

variable [LieGroup 𝓘(ℂ,L) ∞ H]

private theorem adjointI (g : H) (ξ : L) :
    adjointInv L g (Complex.I • ξ) = Complex.I • adjointInv L g ξ :=
  complexD ((conjugationHolomorphic (L := L) g).mdifferentiableAt (by simp)) ξ

/-- Differentiate (p·k)·g = (p·g)·(g⁻¹kg) at k = 1. -/
private theorem fundamentalRight (π : PrincipalAtlas ℝ B L T S H P)
    (g : H) (p : P) (ξ : L) :
    translationD π g p (fundamental π p ξ) =
      fundamental π (π.act (p,g)) (adjointInv L g ξ) := by
  let o : H → P := fun k => π.act (p,k)
  let R : P → P := fun q => π.act (q,g)
  let o' : H → P := fun k => π.act (π.act (p,g),k)
  let c : H → H := fun k => g⁻¹ * k * g
  have he : R ∘ o = o' ∘ c := by
    funext k
    change π.act (π.act (p,k),g) = π.act (π.act (p,g),g⁻¹ * k * g)
    rw [π.rightMul, π.rightMul, ← mul_assoc g (g⁻¹ * k) g,
      ← mul_assoc g g⁻¹ k, mul_inv_cancel, one_mul]
  have h₁ : tangentD ℝ L T (R ∘ o) 1 ξ =
      translationD π g (π.act (p,1)) (fundamental π p ξ) :=
    chainApply (orbitDifferentiable π p 1)
      (translationDifferentiable π g (π.act (p,1))) ξ
  have hc : MDifferentiableAt 𝓘(ℝ,L) 𝓘(ℝ,L) c 1 :=
    (realD ((conjugationHolomorphic (L := L) g).mdifferentiableAt
      (by simp))).mdifferentiableAt
  have h₂ : tangentD ℝ L T (o' ∘ c) 1 ξ =
      tangentD ℝ L T o' (g⁻¹ * (1 : H) * g) (adjointInv L g ξ) :=
    chainApply hc (orbitDifferentiable π (π.act (p,g)) (c 1)) ξ
  rw [π.rightOne, he] at h₁
  rw [mul_one, inv_mul_cancel] at h₂
  exact h₁.symm.trans h₂

private theorem projectionRight (A : PrincipalConnection π) (g : H) (p : P) (u : T) :
    projectionD π (π.act (p,g)) (translationD π g p u) = projectionD π p u := by
  have h := congrArg (translationD π g p) (splitVector A p u)
  rw [map_add, horizontalRight, fundamentalRight] at h
  rw [← h, map_add, horizontalBase, verticalBase A, add_zero]

end RightAction

section Forward

variable [NormedSpace ℂ B]

/-- Smoothness uses the tangent-plot test for the identity projection.
The final two fields express the prescribed base and vertical actions. -/
structure Compatible (π : PrincipalAtlas ℝ B L T S H P)
    (J : P → T →L[ℝ] T) : Prop where
  smooth : SmoothLift T T (id : P → P) (fun p u => J p u)
  square (p : P) (u : T) : J p (J p u) = -u
  invariant (g : H) (p : P) (u : T) :
    translationD π g p (J p u) = J (π.act (p,g)) (translationD π g p u)
  projects (p : P) (u : T) :
    projectionD π p (J p u) = Complex.I • projectionD π p u
  vertical (p : P) (ξ : L) :
    J p (fundamental π p ξ) = fundamental π p (Complex.I • ξ)

variable [IsScalarTower ℝ ℂ B]

/-- Apply the base and Lie algebra complex structures in the horizontal
and vertical splitting of the connection. -/
def induced (A : PrincipalConnection π) (p : P) : T →L[ℝ] T :=
  (A.horizontal p).comp ((mulI B).comp (projectionD π p)) +
    (fundamental π p).comp ((mulI L).comp (A.form p))

theorem induced_apply (A : PrincipalConnection π) (p : P) (u : T) :
    induced A p u = A.horizontal p (Complex.I • projectionD π p u) +
      fundamental π p (Complex.I • A.form p u) := rfl

theorem induced_split (A : PrincipalConnection π) (p : P) (b : B) (ξ : L) :
    induced A p (A.horizontal p b + fundamental π p ξ) =
      A.horizontal p (Complex.I • b) + fundamental π p (Complex.I • ξ) := by
  rw [induced_apply, map_add (projectionD π p), horizontalBase, verticalBase A,
    add_zero, map_add (A.form p), A.kills, verticalForm, zero_add]

variable [IsManifold 𝓘(ℂ,B) ∞ S]
  [LieGroup 𝓘(ℂ,L) ∞ H] [IsManifold 𝓘(ℝ,T) ∞ P]

private theorem inducedSmooth (A : PrincipalConnection π) :
    SmoothLift T T (id : P → P) (fun p u => induced A p u) := by
  intro W Z _ _ _ _ _ a p v hp hv
  have hv' : TangentPlot T W a p v := hv
  have hb := mapPlot π.regularProj hv'
  have hπ : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,B) ∞ (π.proj ∘ p) a :=
    (π.regularProj (p a)).comp a hp
  have hi := complexPlot hπ hb
  have hh := A.smoothHorizontal W Z a p
    (fun z => Complex.I • projectionD π (p z) (v z)) hp hi
  have hform := evalOne (realCharts T P) A.smoothForm hp hv'
  have hvert := fundamentalPlot π hp (postLinear (mulI L) hform)
  exact addPlot (realCharts T P) hp hh hvert

theorem inducedCompatible (A : PrincipalConnection π) : Compatible π (induced A) := by
  refine ⟨inducedSmooth A, ?_, ?_, ?_, ?_⟩
  · intro p u
    rw [induced_apply A p u, induced_split, twiceI, twiceI, map_neg, map_neg,
      add_comm, ← neg_add_rev]
    exact congrArg (fun w : T => -w) (splitVector A p u)
  · intro g p u
    rw [induced_apply, map_add, horizontalRight, fundamentalRight, induced_apply,
      projectionRight A, formRight, adjointI]
  · intro p u
    rw [induced_apply, map_add, horizontalBase, verticalBase A, add_zero]
  · intro p ξ
    rw [induced_apply, verticalBase A, smul_zero, map_zero, verticalForm, zero_add]

end Forward

/-- The complex-linear projection of the arbitrary reference connection D. -/
def projectedForm (D : PrincipalConnection π) (J : P → T →L[ℝ] T) (p : P) :
    T →L[ℝ] L :=
  (2 : ℝ)⁻¹ • (D.form p - (mulI L).comp ((D.form p).comp (J p)))

theorem projectedForm_apply (D : PrincipalConnection π) (J : P → T →L[ℝ] T)
    (p : P) (u : T) :
    projectedForm D J p u =
      (2 : ℝ)⁻¹ • (D.form p u - Complex.I • D.form p (J p u)) := rfl

private theorem iHalf (x y : L) :
    Complex.I • ((2 : ℝ)⁻¹ • (x - Complex.I • y)) =
      (2 : ℝ)⁻¹ • (y + Complex.I • x) := by
  change mulI L ((2 : ℝ)⁻¹ • (x - Complex.I • y)) = _
  rw [map_smul, map_sub]
  change (2 : ℝ)⁻¹ • (Complex.I • x - Complex.I • (Complex.I • y)) = _
  rw [twiceI, sub_neg_eq_add, add_comm]

/-- Remove the vertical component measured by the projected form from
the reference horizontal lift. -/
def projectedLift (D : PrincipalConnection π) (J : P → T →L[ℝ] T) (p : P) :
    B →L[ℝ] T :=
  D.horizontal p + (fundamental π p).comp
    ((-(projectedForm D J p)).comp (D.horizontal p))

private theorem projectedLift_apply (D : PrincipalConnection π)
    (J : P → T →L[ℝ] T) (p : P) (b : B) :
    projectedLift D J p b = D.horizontal p b +
      fundamental π p (-(projectedForm D J p (D.horizontal p b))) := rfl

variable [NormedSpace ℂ B] {J : P → T →L[ℝ] T}

private theorem projectedSmooth [IsManifold 𝓘(ℝ,T) ∞ P]
    (D : PrincipalConnection π) (hJ : Compatible π J) :
    SmoothOne T L (fun p u => projectedForm D J p u) := by
  intro x u
  let e := chartAt T x
  let z₀ : T × T := (e x,u)
  let v : T × T → T := fun z => tangentD ℝ T T e.symm z.1 z.2
  let f : T × T → L := fun z => D.form (e.symm z.1) (v z)
  let g : T × T → L := fun z => D.form (e.symm z.1) (J (e.symm z.1) (v z))
  have hf : ContDiffAt ℝ ∞ f z₀ := D.smoothForm x u
  have hg : ContDiffAt ℝ ∞ g z₀ :=
    precomposeAt (realCharts T P) D.smoothForm hJ.smooth x
      (a := z₀) (l := (Prod.fst : T × T → T)) (w := (Prod.snd : T × T → T))
      contDiff_fst.contDiffAt contDiff_snd.contDiffAt rfl
  have hi : ContDiffAt ℝ ∞ (mulI L) (g z₀) := (mulI L).contDiff.contDiffAt
  have hh : ContDiffAt ℝ ∞ (fun _ : T × T => (2 : ℝ)⁻¹) z₀ := contDiffAt_const
  exact hh.smul (hf.sub (hi.comp z₀ hg))

private theorem projectedVertical (D : PrincipalConnection π) (hJ : Compatible π J)
    (p : P) (ξ : L) : projectedForm D J p (fundamental π p ξ) = ξ := by
  rw [projectedForm_apply, hJ.vertical, verticalForm D p ξ,
    verticalForm D p (Complex.I • ξ), twiceI, sub_neg_eq_add,
    ← two_smul ℝ ξ, ← mul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul]

private theorem projectedRight [LieGroup 𝓘(ℂ,L) ∞ H]
    (D : PrincipalConnection π) (hJ : Compatible π J)
    (g : H) (p : P) (u : T) :
    projectedForm D J (π.act (p,g)) (translationD π g p u) =
      adjointInv L g (projectedForm D J p u) := by
  rw [projectedForm_apply, ← hJ.invariant, formRight D g p u,
    formRight D g p (J p u), projectedForm_apply,
    map_smul (adjointInv L g) ((2 : ℝ)⁻¹), map_sub, adjointI]

private theorem projectedComplex (D : PrincipalConnection π) (hJ : Compatible π J)
    (p : P) (u : T) :
    projectedForm D J p (J p u) = Complex.I • projectedForm D J p u := by
  rw [projectedForm_apply D J p (J p u), hJ.square, map_neg, smul_neg,
    sub_neg_eq_add, projectedForm_apply D J p u, iHalf]

private theorem projectedLiftSmooth [IsManifold 𝓘(ℂ,L) ∞ H]
    [IsManifold 𝓘(ℝ,T) ∞ P]
    (D : PrincipalConnection π) (hJ : Compatible π J) :
    SmoothLift T B π.proj (fun p b => projectedLift D J p b) := by
  intro W Z _ _ _ _ _ a p b hp hb
  have hh := D.smoothHorizontal W Z a p b hp hb
  have hq := evalOne (realCharts T P) (projectedSmooth D hJ) hp hh
  have hn := postLinear (-(ContinuousLinearMap.id ℝ L)) hq
  exact addPlot (realCharts T P) hp hh (fundamentalPlot π hp hn)

/-- The projected form and its horizontal lift satisfy all the defining
properties of a principal connection. -/
def projectedConnection [LieGroup 𝓘(ℂ,L) ∞ H] [IsManifold 𝓘(ℝ,T) ∞ P]
    (D : PrincipalConnection π) (hJ : Compatible π J) :
    PrincipalConnection π where
  horizontal := projectedLift D J
  form := projectedForm D J
  smoothHorizontal := projectedLiftSmooth D hJ
  smoothForm := projectedSmooth D hJ
  splits p b := by
    change projectionD π p (projectedLift D J p b) = b
    rw [projectedLift_apply, map_add, horizontalBase, verticalBase D, add_zero]
  kills p b := by
    change projectedForm D J p (projectedLift D J p b) = 0
    rw [projectedLift_apply, map_add, projectedVertical D hJ, add_neg_cancel]
  reproduces := projectedVertical D hJ
  decompose p u := by
    let b := projectionD π p u
    let ξ := D.form p u
    have hs : D.horizontal p b + fundamental π p ξ = u := splitVector D p u
    have hq : projectedForm D J p u =
        projectedForm D J p (D.horizontal p b) + ξ := by
      calc
        _ = projectedForm D J p (D.horizontal p b + fundamental π p ξ) :=
          congrArg (projectedForm D J p) hs.symm
        _ = _ := by rw [map_add, projectedVertical D hJ]
    change projectedLift D J p b + fundamental π p (projectedForm D J p u) = u
    rw [projectedLift_apply, hq, add_assoc, ← map_add (fundamental π p),
      ← add_assoc, neg_add_cancel, zero_add]
    exact hs
  invariant g p b := by
    change translationD π g p (projectedLift D J p b) =
      projectedLift D J (π.act (p,g)) b
    rw [projectedLift_apply, map_add, horizontalRight D, fundamentalRight,
      projectedLift_apply, map_neg (adjointInv L g), ← projectedRight D hJ,
      horizontalRight D]
  formEquivariant := projectedRight D hJ

variable [IsScalarTower ℝ ℂ B] [IsManifold 𝓘(ℂ,B) ∞ S]
  [LieGroup 𝓘(ℂ,L) ∞ H] [IsManifold 𝓘(ℝ,T) ∞ P]

/-- Realization of compatible almost complex structures by principal
connections. D denotes the arbitrary reference connection B of the paper.
The identity C(Ju) = i C(u) gives invariance of the horizontal kernel.
Applying the connection splitting to Ju then determines J on every vector. -/
theorem realization (π : PrincipalAtlas ℝ B L T S H P) :
    (∀ A : PrincipalConnection π,
      (∀ (p : P) (b : B) (ξ : L),
        induced A p (A.horizontal p b + fundamental π p ξ) =
          A.horizontal p (Complex.I • b) + fundamental π p (Complex.I • ξ)) ∧
      Compatible π (induced A)) ∧
    (∀ J : P → T →L[ℝ] T, Compatible π J →
      ∀ D : PrincipalConnection π, ∃ C : PrincipalConnection π,
        (∀ (p : P) (u : T), C.form p u =
          (2 : ℝ)⁻¹ • (D.form p u - Complex.I • D.form p (J p u))) ∧
        (∀ (p : P) (u : T), C.form p (J p u) = Complex.I • C.form p u) ∧
        induced C = J) := by
  refine ⟨fun A => ⟨induced_split A, inducedCompatible A⟩, ?_⟩
  intro J hJ D
  let C := projectedConnection D hJ
  have hcomplex : ∀ (p : P) (u : T),
      C.form p (J p u) = Complex.I • C.form p u := projectedComplex D hJ
  refine ⟨C, ?_, hcomplex, ?_⟩
  · intro p u
    exact projectedForm_apply D J p u
  · funext p
    apply ContinuousLinearMap.ext
    intro u
    have hs := splitVector C p (J p u)
    rw [hJ.projects, hcomplex] at hs
    rw [induced_apply]
    exact hs

end Bundle

end NzLean.NonlinearHarmonicMetrics.CompatibleConnectionProjection

end