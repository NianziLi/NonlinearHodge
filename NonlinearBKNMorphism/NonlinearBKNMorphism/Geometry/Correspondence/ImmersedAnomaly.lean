import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedDegree

/-!
# The anomaly for an immersed family

Use the full balanced tensor on the source to integrate the pulled
back comoment form. The second derivative of the map to the base drops
out by symmetry. The source frame need only be unitary pointwise, and
the differential tests concern functions on the original bundle.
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

namespace ImmersedFamily

variable {θ : HiggsTensor P} {H : Horizontal P}
    {m : (x : X) → Hermitian _ (P.J x)}
    {e : (x : X) → Hermitian.Model (m x) (firstDim P x)}
    {Ω : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ}
    {ζ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ}
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    (F : ImmersedFamily I D T)
    {a n : ℕ}

open scoped Topology

/-- Evaluation on the original fiber, without any flatness or
pseudo-curvature equations. -/
structure Fields (I : TotalJ P) (θ : HiggsTensor P) (H : Horizontal P)
    (e : (x : X) → Hermitian.Model (m x) (firstDim P x))
    (L : X → Type*) [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)] where
  dir : (x : X) → B → Direction (EuclideanSpace ℂ (Fin (firstDim P x))) (L x)
  theta : ∀ x r, (e x).toEuclidean (θ.theta x r) = (dir x r).ev (dir x r).theta
  bar : ∀ x r, (e x).toEuclidean (H.anti I x r) = (dir x r).ev (dir x r).thetaBar

def fields (a : FactorData I θ H m e Ω ζ L) : Fields I θ H e L :=
  ⟨a.dir, a.theta, a.bar⟩

variable (d : Fields I θ H e L)

def Fields.Harmonic : Prop :=
  ∀ x r, (d.dir x r).Preserves ∧ (d.dir x r).pseudoDouble = 0

theorem fields_harmonic (a : FactorData I θ H m e Ω ζ L) : (fields a).Harmonic :=
  fun x r => ⟨a.preserves x r, a.pseudo x r⟩

theorem test (x : T) (r s : B) {h : X → ℝ} {z : L (F.u x)} {q : ℝ}
    (t : HamiltonianJet (H.unshift I θ) (F.u x) s (m (F.u x)) (e (F.u x))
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
  have ht := F.test d x r _ t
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
  change Components.mk (o.p (f x j)) (o.q (f x j)) (TypeParts.hol ((J) x).K r)
    (TypeParts.anti ((J) x).K r) = (d.dir (F.u x) r).coefficients (o.p (f x j)) (o.q (f x j))
  rw [(F.shift_parts θ H e x r).1, (F.shift_parts θ H e x r).2, d.theta, d.bar]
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

include p in
theorem zero_of_higgs (hd : d.Harmonic) (h : F.IsHiggs θ) :
    (∫ x, Frame.anomaly (C) (F₀) x ∂μ) = 0 := by
  have hh := (F.higgs_frame (H := H) (e := e) f).mp h
  have he (x : T) : Frame.anomaly (C) (F₀) x = -2 * Frame.divergence (C) (L₀) x := by
    have hx := Frame.harmonic_anomaly (C) (F₀) (L₀) (compatible hd) x
    rw [Frame.higgs_conjugate _ hh, sub_self] at hx
    exact (sub_eq_zero.mp hx.symm).symm
  simp only [he, integral_const_mul, p.stokes.2, mul_zero]

variable [OpensMeasurableSpace T]

/-- Apply the two Stokes computations with their respective volume
forms. No continuity or integrability of the anomaly is postulated. -/
theorem zero_of_flat [FiniteDimensional ℂ D] {a k : ℕ} {σ : Measure T}
    {τ : Measure D} [Measure.IsAddHaarMeasure τ] {A' : VolumeAtlas σ τ}
    {b : T → Module.Basis (Fin a) ℂ B}
    {G : HorizontalBalance (n := a) A' B k
      (fun x j => (F.jet θ H e x).horizontal (b x j))
      (fun x j => (F.jet θ H e x).horizontal (Complex.I • b x j))}
    {d' : FactorData I θ H m e Ω ζ L}
    (u : F.SourcePotentials (fields d') f g) (v : F.Potentials d' b G) (h : F.IsFlat H) :
    (∫ x, Frame.anomaly (C) (F₀) x ∂μ) = 0 :=
  u.zero_of_higgs (fields_harmonic d') (v.flat_to_higgs h)

variable [CompactSpace T] [IsFiniteMeasureOnCompacts μ]

include p in
/-- For a flat family, continuity of the conjugate energy suffices.
Integrability of the anomaly then follows from Stokes and the pointwise
identity. -/
theorem criterion (hd : d.Harmonic) (hc : Continuous (Frame.conjugate (N)))
    (flat : F.IsFlat H) :
    F.IsHiggs θ ↔ (∫ x, Frame.anomaly (C) (F₀) x ∂μ) = 0 := by
  let _ := A.openPos
  have hf := (F.flat_frame (θ := θ) (e := e) f).mp flat
  have h := Frame.harmonic_anomaly (C) (F₀) (L₀) (compatible hd)
  have ha : Integrable (Frame.anomaly (C) (F₀)) μ := by
    have he (x : T) : Frame.energy (N) x = 0 :=
      Finset.sum_eq_zero fun i _ => ((N) x i).energy_zero_iff.mpr (hf x i)
    refine ((p.stokes.1.const_mul (-2)).sub
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).congr
      (Filter.Eventually.of_forall fun x => ?_)
    change -2 * Frame.divergence (C) (L₀) x - Frame.conjugate (N) x =
      Frame.anomaly (C) (F₀) x
    have hx := h x
    rw [he, sub_zero] at hx
    rw [hx, sub_sub_cancel]
  rw [F.higgs_frame (H := H) (e := e) f]
  exact (Frame.obstruction (N) _ _ hc ha p.stokes.1 p.stokes.2 h).2 hf

end SourcePotentials
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
