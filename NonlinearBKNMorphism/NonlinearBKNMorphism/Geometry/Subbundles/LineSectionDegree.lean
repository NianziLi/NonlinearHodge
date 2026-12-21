import NonlinearBKNMorphism.Geometry.Subbundles.GaugeCompression
import NonlinearBKNMorphism.Examples.ProjectiveRadial

/-!
# Degree of the section associated to a line subbundle

In an adapted unitary gauge the line is represented by the first basis
vector. Its derivative in that gauge is zero. The difference from its
horizontal lift for the induced line connection is radial, so it does
not affect the curvature of the dual tautological bundle.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subbundles.Adapted

open Bochner MetricTensor MeasureTheory Coupling Coupling.Global Graphs.Hamiltonian Filter
open scoped Matrix Manifold Topology ContDiff InnerProductSpace

namespace Line

open Projective537

variable {B E G U : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
    [Fintype U] [Unique U] [DecidableEq U]
    (d : OrthonormalBasis U ℂ G) (A : Gauge B E) (j : G →ₗᵢ[ℂ] E)

omit [FiniteDimensional ℂ G] [DecidableEq U] in
private theorem scalar (v : G) :
    (d.toBasis.repr v default) • d default = v := by
  simpa only [Fintype.sum_unique, OrthonormalBasis.coe_toBasis] using d.toBasis.sum_repr v

omit [FiniteDimensional ℂ G] in
private theorem rayleigh_trace (L : G →ₗ[ℂ] G) (h : d default ≠ 0) :
    rayleigh L (Projectivization.mk ℂ (d default) h) = LinearMap.trace ℂ G L := by
  rw [rayleigh_mk, LinearMap.trace_eq_matrix_trace ℂ d.toBasis, Matrix.trace,
    Fintype.sum_unique, Matrix.diag_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    OrthonormalBasis.coe_toBasis, d.norm_eq_one]
  simp

theorem curvature {x : B} (ha : DifferentiableAt ℝ A x) (a b : B) :
    chernForm ((-1 : ℝ) • coefficient A) (x,j (d default)) (a,0) (b,0) =
      -firstChern (Projective537.induced A j) x a b := by
  let K := Projective537.induced A j
  have hk : DifferentiableAt ℝ K x := induced_differentiable A j ha
  have hw : d default ≠ 0 := d.orthonormal.ne_zero _
  have hi (v : B) : includeRep j (v,0) = (v,0) := Prod.ext rfl (map_zero j)
  rw [← hi a, ← hi b, inclusion_pullback A j ha hw]
  let r (v : B) := d.toBasis.repr (K x v (d default)) default
  have eh (v : B) : (v, (0 : G)) - (0, r v • d default) = lift K x (d default) v := by
    rw [show r v • d default = K x v (d default) from scalar d _]
    simp [Projective537.lift]
  rw [← chern_radial K hk hw (a,0) (b,0) (r a) (r b), eh, eh,
    chernForm, extDeriv_smul, neg_smul, one_smul, ContinuousAlternatingMap.neg_apply,
    horizontal_curvature K hk hw, rayleigh_trace d, firstChern, Complex.neg_im, neg_neg,
    neg_div, neg_neg]

end Line

namespace Gauges

universe u v w z

open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Definition216
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Vanishing

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  (u : SmoothSection B V P.f)
  (ωX : Subfibrations.TwoForm (B × V) X)
  [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace S] [BorelSpace S]
  (Ω : Subfibrations.TwoForm B S)
  (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

local instance lineSectionBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance lineSectionReal : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

variable {U Z E G : Type*} [Fintype U] [Unique U] [DecidableEq U]
    [Fintype Z] [DecidableEq Z]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
    (H : Gauges B S U Z)

local notation "W" => (fun x => bilinear (Global.val ωX x))

/-- Local nonzero representative for the projective bundle near u(s).
The two coordinates are the centered base chart and a lift to nonzero
vectors. The curvature reading is on all ambient tangent vectors. -/
structure LineChart (s : S) (e : OrthonormalBasis (U ⊕ Z) ℂ E)
    (d : OrthonormalBasis U ℂ G) (j : G →ₗᵢ[ℂ] E) where
  adapted : ∀ i, j (d i) = e (.inl i)
  p : X → B × E
  smooth : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,B × E) p (u.map s)
  section_read : ∀ᶠ y in 𝓝 s, p (u.map y) = (chartAt B s y - chartAt B s s,j (d default))
  dual : ∀ a b : B × V, Global.val ωX (u.map s) ![a,b] =
    chernForm ((-1 : ℝ) • Projective537.coefficient (H.projectiveGauge e s)) (p (u.map s))
      (D (B × V) (B × E) p (u.map s) a) (D (B × V) (B × E) p (u.map s) b)

variable {s : S} {e : OrthonormalBasis (U ⊕ Z) ℂ E}
    {d : OrthonormalBasis U ℂ G} {j : G →ₗᵢ[ℂ] E}
    (C : H.LineChart u ωX s e d j)

omit [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S] [FiniteDimensional ℂ G] in
theorem LineChart.derivative (a : B) :
    D (B × V) (B × E) C.p (u.map s) (du u s a) = (a,0) := by
  let c := chartAt B s
  let f (z : B) := (z - c s, j (d default))
  have eq : C.p ∘ u.map =ᶠ[𝓝 s] f ∘ c := C.section_read
  have hc : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) c s :=
    (mdifferentiable_chart s).mdifferentiableAt (mem_chart_source _ _)
  have hfc : HasFDerivAt f (ContinuousLinearMap.inl ℝ B E) (c s) :=
    ((hasFDerivAt_id (c s)).sub_const (c s)).prodMk (hasFDerivAt_const _ _)
  have h := eq.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B × E))
  rw [mfderiv_comp s C.smooth ((u.smooth s).mdifferentiableAt (by simp)),
    mfderiv_comp s (mdifferentiableAt_iff_differentiableAt.mpr hfc.differentiableAt) hc,
    mfderiv_eq_fderiv, hfc.fderiv] at h
  have hm : D B B c s = ContinuousLinearMap.id ℝ B :=
    mfderiv_extChartAt_self (I := 𝓘(ℝ,B)) (x := s)
  exact (DFunLike.congr_fun h a).trans
    (congrArg (ContinuousLinearMap.inl ℝ B E) (DFunLike.congr_fun hm a))

include C in
omit [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S] in
theorem LineChart.pullback (a b : B) :
    sectionForm u W s a b = -H.firstChern s a b := by
  change Global.val ωX (u.map s) ![du u s a,du u s b] = _
  erw [C.dual (du u s a) (du u s b), C.section_read.self_of_nhds, sub_self, C.derivative, C.derivative,
    Line.curvature d _ j (H.projectiveGauge_differentiable e s),
    H.firstChern_induced e d j C.adapted s]

variable (e' : S → OrthonormalBasis (U ⊕ Z) ℂ E) (d' : S → OrthonormalBasis U ℂ G)
    (j' : S → G →ₗᵢ[ℂ] E) (cover : ∀ s, H.LineChart u ωX s (e' s) (d' s) (j' s))

include cover

theorem line_degree :
    Bochner.degree (wedgeVolume Ω hΩ) (unitaryFrame Ω hΩ) (sectionForm u W) =
      -H.degree Ω hΩ := by
  have h (s : S) := (cover s).pullback
  simp only [Bochner.degree, degree, contraction, h, Finset.sum_neg_distrib,
    neg_div, integral_neg]

/-- Lemma 4.25. Both sides are actual exterior integrals on the base.
Neither harmonicity of the bundle nor the Higgs condition on the line
is required. -/
theorem line_wedge_degree (hn : 0 < Module.finrank ℂ B) :
    wedgeDegree Ω hΩ (sectionForm u W) = -wedgeDegree Ω hΩ H.firstChern := by
  rw [wedgeDegree_eq_degree hΩ hn, ← wedgeVolume_eq_metric, ← H.degree_eq_wedge Ω hΩ hn]
  exact H.line_degree u ωX Ω hΩ e' d' j' cover

end Gauges
end NonlinearBKNMorphism.Subbundles.Adapted
