import NonlinearBKNMorphism.Geometry.Correspondence.BalancedMeasure
import NonlinearBKNMorphism.Analysis.Integration.BalancedSmooth
import NonlinearBKNMorphism.Analysis.Bochner.SubordinateAtlas

/-!
# The smooth metric obtained by integration over the fibers

The metric lives on the tangent bundle with its original complex
scalar multiplication. In a smooth real chart its fundamental form
has a divergence-free volume-weighted inverse. This describes the
closed complementary exterior power without using a preassigned
volume measure on the base.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Graphs.Hamiltonian MeasureTheory Filter
open scoped Manifold ContDiff Topology

variable {B V S F X : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace B S]
    [TopologicalSpace F] [MeasurableSpace F] [ChartedSpace V F]
    [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace (B × V) X]
    {μ : Measure X} {ν : Measure (B × V)} {σ : Measure S} {τ : Measure B}
    {δ : Measure F} {dV : Measure V} {n : ℕ} {T : VolumeAtlas μ ν}
    {g : Balanced T n} {A : VolumeAtlas σ τ} {C : VolumeAtlas δ dV}
    {π : X → S}



open Graphs

variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]

abbrev BaseHermitian (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] :=
  Hermitian B (Complex.I • LinearMap.id : B →ₗ[ℝ] B)

namespace BaseHermitian

variable (h : S → BaseHermitian B) (A : VolumeAtlas σ τ)

def coord (i : Fin A.count) (y u v : B) : ℂ :=
  let c := (A.patch i).chart
  let e := Coupling.Global.D B B c.symm y
  (h (c.symm y)).form (e u) (e v)

def fundamental (i : Fin A.count) (y : B) : Matrix (Fin A.dim) (Fin A.dim) ℝ :=
  Matrix.of fun j l => (coord h A i y (A.basis j) (A.basis l)).im

def weighted (i : Fin A.count) (j l : Fin A.dim) (y : B) : ℝ :=
  Real.sqrt (fundamental h A i y).det * (fundamental h A i y).transpose⁻¹ j l

/-- The coordinate equations for a semi-Kähler Hermitian form. -/
structure BalancedIn : Prop where
  regular : A.Regular
  smooth : ∀ i y, y ∈ (A.patch i).chart.target → ∀ u v,
    ContDiffAt ℝ ∞ (fun z => coord h A i z u v) y
  balanced : ∀ i l y, y ∈ (A.patch i).chart.target →
    ∑ j, fderiv ℝ (weighted h A i j l) y (A.basis j) = 0

end BaseHermitian

namespace FiberBlocks.ComplexProjection
variable {P : FiberBlocks g A C π} (D : P.ComplexProjection)
    (hI : D.InverseComplex)

omit [IsScalarTower ℝ ℂ B] in
include hI in
theorem complex_tangent (s : S) (u : B) :
    D.globalJ s u = (Complex.I • u : B) := by
  let i := (A.covers s).choose
  have hi : s ∈ (A.patch i).chart.source := (A.covers s).choose_spec
  let e := A.tangentCoords i s hi
  exact (hI i s hi (e u)).trans (congrArg (fun y : B => Complex.I • y)
    (e.symm_apply_apply u))

variable [BorelSpace V] [FiniteDimensional ℝ V] [Measure.IsAddHaarMeasure dV] [Nonempty F]
    [FiniteDimensional ℝ B] (O : P.Transitions) (hm : 2 < A.dim)

def baseMetric (hI : D.InverseComplex) (s : S) : BaseHermitian B where
  form := (D.globalMetric s).form
  linear_I a b := by
    change (D.globalMetric s).form a (Complex.I • b : B) = _
    rw [← D.complex_tangent hI s b]
    exact (D.globalMetric s).linear_I a b
  symm := (D.globalMetric s).symm
  pos := (D.globalMetric s).pos

include O hm in
/-- The positive root is smooth and balanced in the given real atlas. -/
theorem baseMetric_balanced (ha : A.Regular)
    (h : ∀ p j l z, z ∈ (T.patch p).chart.target → ContDiffAt ℝ ∞ (g.D p j l) z)
    (hJ : ∀ i y, y ∈ (A.patch i).chart.target →
      ContDiffAt ℝ ∞ (fun z => D.J i ((A.patch i).chart.symm z)) y) :
    BaseHermitian.BalancedIn (D.baseMetric hI) A := by
  refine ⟨ha,?_,D.balanced O hm⟩
  intro i y hy u v
  exact (D.regular_of_source O hm (r := ⊤) h i y hy (hJ i y hy)
    (contDiffAt_const (c := u)) (contDiffAt_const (c := v))).2

end FiberBlocks.ComplexProjection
end NonlinearBKNMorphism.Bochner
