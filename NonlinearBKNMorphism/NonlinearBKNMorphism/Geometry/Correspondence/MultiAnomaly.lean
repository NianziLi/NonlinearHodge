import NonlinearBKNMorphism.Geometry.Correspondence.MultiDegree
import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedAnomaly

/-!
# The source comoment of a holomorphic lift

The covector on the source is obtained by composing the ambient
comoment in a base chart with the actual differential of the projection.
The symmetric second derivative cancels even at critical points.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open MeasureTheory
noncomputable section
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {D : Type d} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] {T : Type t} [TopologicalSpace T] [ChartedSpace D T]
    {I : TotalJ P}

namespace HolomorphicLift

variable {θ : HiggsTensor P} {H : Horizontal P}
    {m : (x : X) → Graphs.Hermitian _ (P.J x)}
    {e : (x : X) → Graphs.Hermitian.Model (m x) (firstDim P x)}
    {Ω : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ}
    {ζ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ}
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    (F : HolomorphicLift I D T)
    {a n : ℕ}

open scoped Topology


open ImmersedFamily

variable (d : Fields I θ H e L)

theorem test (x : T) (r : B) (s : D) {h : X → ℝ} {z : L (F.u x)} {q : ℝ}
    (t : HamiltonianJet (H.unshift I θ) (F.u x) (F.π x s) (m (F.u x)) (e (F.u x))
      (d.dir (F.u x) r) z q h) :
    AmbientJet (F.realization θ H e) x s h ((d.dir (F.u x) r).ev z)
      ((d.dir (F.u x) r).μ z) q where
  value := t.value
  diff := t.diff
  parallel := t.parallel
  vertical v := by
    obtain ⟨a,rfl⟩ := (e (F.u x)).toEuclidean.surjective v
    change mvfderiv 𝓘(ℝ,B × V) h (F.u x)
      (F.inclusion e x ((e (F.u x)).toEuclidean a)) = _
    rw [F.iota_coord]
    exact t.vertical a

private theorem pull_difference {D B : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {h : D → B →L[ℝ] ℝ} {π : D → B} {x : D}
    (hh : ContDiffAt ℝ 1 h x) (hp : ContDiffAt ℝ 2 π x) (v w : D) :
    fderiv ℝ (fun y => (h y).comp (fderiv ℝ π y)) x v w -
      fderiv ℝ (fun y => (h y).comp (fderiv ℝ π y)) x w v =
    fderiv ℝ h x v (fderiv ℝ π x w) - fderiv ℝ h x w (fderiv ℝ π x v) := by
  have ht := (hh.differentiableAt one_ne_zero).hasFDerivAt.clm_comp
    ((hp.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [ht.fderiv]
  simp [(hp.isSymmSndFDerivAt (by simp)).eq v w]

variable [MeasurableSpace T] [MeasurableSpace D]
    {μ : Measure T} {ν : Measure D} {A : VolumeAtlas μ ν}
    (f : T → Module.Basis (Fin n) ℂ D)
    (g : Balanced A n)

/-- The chart expression of the actual projection. -/
def localMap (i : Fin A.count) (c : S → B) : D → B :=
  c ∘ P.f ∘ F.u ∘ (A.patch i).chart.symm

/-- A balanced source, a pointwise frame and chart tests on the ambient
bundle. The coefficients of the pulled-back form are not inputs. -/
structure SourcePotentials where
  first : ∀ i x, x ∈ (A.patch i).chart.source → ∀ j,
    g.v i x j = mvfderiv 𝓘(ℝ,D) (A.patch i).chart x (f x j)
  second : ∀ i x, x ∈ (A.patch i).chart.source → ∀ j,
    g.w i x j = mvfderiv 𝓘(ℝ,D) (A.patch i).chart x (Complex.I • f x j)
  c : Fin A.count → S → B
  h : Fin A.count → X → B →L[ℝ] ℝ
  projection : ∀ i y, y ∈ (A.patch i).chart.target →
    ContDiffAt ℝ 2 (F.localMap (A := A) i (c i)) y
  smooth : ∀ i y, y ∈ (A.patch i).chart.target →
    ContDiffAt ℝ 1 (h i ∘ F.u ∘ (A.patch i).chart.symm) y
  tests : ∀ i x, x ∈ (A.patch i).chart.source → ∀ j,
    let l := fderiv ℝ (F.localMap (A := A) i (c i)) ((A.patch i).chart x)
    let r := F.π x (f x j)
    ChartTests (H.unshift I θ) (F.u x) r (h i) (m (F.u x)) (e (F.u x))
      (d.dir (F.u x) r) (l (g.v i x j)) (l (g.w i x j))

variable {F d f g}
namespace SourcePotentials

variable (p : F.SourcePotentials d f g)

def balance : HorizontalBalance (n := n) A D A.dim
    (fun x j => f x j) (fun x j => Complex.I • f x j) where
  b := A.basis
  D := g.D
  v := g.v
  w := g.w
  smooth := g.smooth
  closed := g.closed
  inverse i x hx q := by
    rw [g.inverse i x hx]
    simp only [p.first i x hx, p.second i x hx, VolumeAtlas.coordVector]

def form : p.balance.Form where
  α i y := (p.h i (F.u ((A.patch i).chart.symm y))).comp
    (fderiv ℝ (F.localMap (A := A) i (p.c i)) y)
  smooth i y hy := (p.smooth i y hy).clm_comp ((p.projection i y hy).fderiv_right (by norm_num))
  p x j := let l := d.dir (F.u x) (F.π x (f x j)); l.μ l.kx
  q x j := let l := d.dir (F.u x) (F.π x (f x j)); l.μ l.ky
  first i x hx j := by
    obtain ⟨_,_,t⟩ := p.tests i x hx j
    rw [(A.patch i).chart.left_inv hx]
    exact t.value
  second i x hx j := by
    obtain ⟨_,t,_⟩ := p.tests i x hx j
    rw [(A.patch i).chart.left_inv hx]
    exact t.value

theorem derivative (i : Fin A.count) (x : T) (hx : x ∈ (A.patch i).chart.source)
    (v : D) (w : B) (r : B) {z : L (F.u x)} {q : ℝ}
    (t : HamiltonianJet (H.unshift I θ) (F.u x) (F.π x v) (m (F.u x)) (e (F.u x))
      (d.dir (F.u x) r) z q (fun y => p.h i y w)) :
    fderiv ℝ (p.h i ∘ F.u ∘ (A.patch i).chart.symm) ((A.patch i).chart x)
      (mvfderiv 𝓘(ℝ,D) (A.patch i).chart x v) w =
      q + symp ((F.jet θ H e x).A v) ((d.dir (F.u x) r).ev z) := by
  let R := F.realization θ H e
  have ht := F.test d x r v t
  have h := graph_differential (a := p.h i ∘ F.u ∘ (A.patch i).chart.symm)
    (h := fun _ => 0) (k := fun y => p.h i y w) w (A.chart_diff i x hx) (R.diff x)
    ((p.smooth i _ ((A.patch i).chart.map_source hx)).differentiableAt one_ne_zero)
    mdifferentiableAt_const ht.diff (by
      filter_upwards [(A.patch i).chart.open_source.mem_nhds hx] with y hy
      simp [R, realization, (A.patch i).chart.left_inv hy]) v
  rw [h, mvfderiv_const]
  change (0 : ℝ) + _ = _
  rw [zero_add, R.split, map_add]
  exact congrArg₂ (· + ·) ht.parallel (ht.vertical _)

local notation "J" => F.jet θ H e
local notation "C" => Frame.sampled (fun x => RelativeJet.op ((J) x)) f
local notation "F₀" => (fun x => RelativeJet.tangent ((J) x))
local notation "N" => Frame.normal (C) (F₀)
local notation "L₀" => (fun x j => d.dir (F.u x) (F.π x (f x j)))

theorem trace_eq (i : Fin A.count) (x : T) (hx : x ∈ (A.patch i).chart.source) :
    p.form.trace i x = Frame.divergence (C) (L₀) x := by
  unfold HorizontalBalance.Form.trace Frame.divergence
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨δ,hx₁,hx₂⟩ := p.tests i x hx j
  let y := (A.patch i).chart x
  let a := p.h i ∘ F.u ∘ (A.patch i).chart.symm
  let l := F.localMap (A := A) i (p.c i)
  let r := F.π x (f x j)
  let o := (F.jet θ H e x).op
  have hv : A.coordVector (fun y => f y j) i x = g.v i x j := (p.first i x hx j).symm
  have hw : A.coordVector (fun y => Complex.I • f y j) i x = g.w i x j := (p.second i x hx j).symm
  rw [hv, hw]
  change fderiv ℝ (fun t => (a t).comp (fderiv ℝ l t)) y (g.v i x j) (g.w i x j) -
    fderiv ℝ (fun t => (a t).comp (fderiv ℝ l t)) y (g.w i x j) (g.v i x j) =
    (d.dir (F.u x) r).dAlpha (o.p (f x j)) (o.q (f x j))
  have hy := (A.patch i).chart.map_source hx
  rw [pull_difference (p.smooth i _ hy) (p.projection i _ hy)]
  have ht := p.derivative i x hx (f x j) (fderiv ℝ l y (g.w i x j)) r hx₁
  have hu := p.derivative i x hx (Complex.I • f x j) (fderiv ℝ l y (g.v i x j)) r
    (q := alongY (d.dir (F.u x) r) + δ) (z := (d.dir (F.u x) r).kx) (by
      rw [map_smul (F.π x)]; exact hx₂)
  rw [← p.first i x hx j] at ht
  rw [← p.second i x hx j] at hu
  refine (congrArg₂ (· - ·) ht hu).trans ?_
  rw [← TypeParts.rotate, ← RelativeJet.real_part]
  change (alongX (d.dir (F.u x) r) + δ +
    symp (o.p (f x j) + o.q (f x j)) ((d.dir (F.u x) r).ev (d.dir (F.u x) r).ky)) -
    (alongY (d.dir (F.u x) r) + δ + symp (Complex.I • (o.p (f x j) - o.q (f x j)))
      ((d.dir (F.u x) r).ev (d.dir (F.u x) r).kx)) = _
  unfold Direction.dAlpha Direction.xDerivative Direction.yDerivative alongX alongY symp
  ring

omit [MeasurableSpace D] [MeasurableSpace T] in
theorem components (x : T) (j : Fin n) :
    (C) x j = ((L₀) x j).coefficients ((C) x j).p ((C) x j).q := by
  let r := F.π x (f x j)
  let o := ((J) x).op
  change Components.mk (o.p (f x j)) (o.q (f x j)) (TypeParts.hol ((J) x).K (f x j))
    (TypeParts.anti ((J) x).K (f x j)) = (d.dir (F.u x) r).coefficients (o.p (f x j)) (o.q (f x j))
  rw [(F.shift_parts θ H e x (f x j)).1, (F.shift_parts θ H e x (f x j)).2, d.theta, d.bar]
  rfl

/-- The curvature term is retained before imposing harmonicity. -/
theorem curvature_identity (i : Fin A.count) (x : T) (hx : x ∈ (A.patch i).chart.source) :
    Frame.conjugate (N) x - Frame.energy (N) x =
      -2 * p.form.trace i x + 2 * (∑ j, let l := (L₀) x j
        l.μ (diag (l.pseudoPrime - l.pseudoDouble))) - Frame.anomaly (C) (F₀) x := by
  rw [p.trace_eq i x hx]
  unfold Frame.conjugate Frame.energy Frame.divergence Frame.anomaly
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold Frame.normal
  rw [components (F := F) (f := f) (d := d) x j]
  exact Direction.normal_dc_identity _ _ _ _

omit [MeasurableSpace D] [MeasurableSpace T] in
theorem compatible (hd : d.Harmonic) : Frame.Compatible (C) (L₀) where
  theta x j := by
    rw [components (F := F) (f := f) (d := d) x j]
    rfl
  thetaBar x j := by
    rw [components (F := F) (f := f) (d := d) x j]
    rfl
  preserves x j := (hd _ _).1
  pseudo x j := (hd _ _).2

/-- Theorem 5.34 with the actual chart expression of d(u*α) in the
harmonic case. This is pointwise and precedes any integration. -/
theorem identity (hd : d.Harmonic) (i : Fin A.count) (x : T) (hx : x ∈ (A.patch i).chart.source) :
    Frame.conjugate (N) x - Frame.energy (N) x =
      -2 * p.form.trace i x - Frame.anomaly (C) (F₀) x := by
  rw [p.trace_eq i x hx]
  exact Frame.harmonic_anomaly (C) (F₀) (L₀)
    (compatible hd) x

variable [FiniteDimensional ℝ D] [BorelSpace D] [Measure.IsAddHaarMeasure ν]

include p in
theorem stokes : Integrable (Frame.divergence (C) (L₀)) μ ∧
    (∫ x, Frame.divergence (C) (L₀) x ∂μ) = 0 := by
  have hd : A.HasDivergence p.form.field (Frame.divergence (C) (L₀)) :=
    ⟨p.form.regular, fun i x hx => (p.trace_eq i x hx).symm.trans (p.form.div_eq i x hx).symm⟩
  exact hd.stokes


variable [OpensMeasurableSpace T] [CompactSpace T] [IsFiniteMeasureOnCompacts μ]

include p in
/-- As the anomaly vanishes pointwise, the source Stokes identity
directly forces a flat lift to be a Higgs lift. -/
theorem flat_to_higgs (hd : d.Harmonic) (hc : Continuous (Frame.conjugate (N)))
    (flat : F.IsFlat H) : F.IsHiggs θ := by
  let _ := A.openPos
  have hf := (F.flat_frame θ H e f).mp flat
  have h := Frame.harmonic_anomaly (C) (F₀) (L₀) (compatible hd)
  have ha : Integrable (Frame.anomaly (C) (F₀)) μ := by
    rw [F.anomaly_zero (θ := θ) (H := H) (e := e) f]
    exact integrable_zero _ _ _
  rw [F.higgs_frame θ H e f]
  apply ((Frame.obstruction (N) _ _ hc ha p.stokes.1 p.stokes.2 h).2 hf).mpr
  rw [F.anomaly_zero (θ := θ) (H := H) (e := e) f]
  simp

end SourcePotentials
end HolomorphicLift
end NonlinearBKNMorphism.Subfibrations
