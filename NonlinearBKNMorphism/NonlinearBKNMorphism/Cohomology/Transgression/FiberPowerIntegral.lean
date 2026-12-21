import NonlinearBKNMorphism.Cohomology.Transgression.FiberChartIntegral
import NonlinearBKNMorphism.Cohomology.Sections.ClosedPowerOfClosed

/-!
# Integrating exterior powers along a submersion

The reference form fixes the orientation of the vertical bundle. Its
top vertical power only enters through its sign. In each product chart
the two base vectors precede the vertical basis, and Haar measure is
normalized by that basis.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SubmersionAtlas

open MeasureTheory Filter Set Coupling.Global
open scoped Topology ContDiff Manifold

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [TopologicalSpace S]
    [MeasurableSpace B] [MeasurableSpace V] [MeasurableSpace X]
    {μ : Measure X} {τ : Measure B} {ν : Measure V} {f : X → S}
    {q : OpenPartialHomeomorph S B}
    (P : SubmersionAtlas μ τ ν f q)
    [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]
    {k : ℕ} (e : Module.Basis (Fin (2*k)) ℝ V)
    (O α : Subfibrations.TwoForm (B × V) X)

/-- The coefficient of the vertical top form in a product chart. -/
def verticalCoeff (i : Fin P.count) (t : B × V) :=
  powerPlot α k (P.patch i).chart.symm t (fun j => (0, e j))

/-- The reference two-form is smooth and gives an orientation in every chart. -/
def Orients : Prop :=
  Subfibrations.SmoothTwo O ∧ ∀ i t, t ∈ (P.patch i).chart.target → t.1 ∈ q.target →
    P.verticalCoeff e O i t ≠ 0

def orientation (i : Fin P.count) (t : B × V) :=
  Real.sign (P.verticalCoeff e O i t)

def volumeCoeff (i : Fin P.count) (t : B × V) :=
  P.orientation e O i t * P.verticalCoeff e α i t

def pairCoeff (a b : B) (i : Fin P.count) (t : B × V) :=
  P.orientation e O i t * powerPlot α (k+1) (P.patch i).chart.symm t
    (Fin.cons (a,0) (Fin.cons (b,0) (fun j => (0, e j))))

/-- The coordinate representative of the fiber volume in Definition 5.30. -/
def fiberVolume := P.fiberIntegral (P.volumeCoeff e O α)

/-- The coordinate representative of the normalized pushforward of the
next exterior power. The same definition works for relative dimension zero. -/
def fiberPair (a b : B) (y : B) :=
  P.fiberIntegral (P.pairCoeff e O α a b) y / ((k : ℝ)+1)

variable {P e O α}

theorem regular_vertical (e : Module.Basis (Fin (2*k)) ℝ V)
    (hα : Subfibrations.SmoothTwo α) : P.RegularCoeff (P.verticalCoeff e α) := by
  intro i t ht _
  have h := (contDiffOn_powerPlot hα k (P.patch i).chart.open_target (P.inverse i)).contDiffAt
    ((P.patch i).chart.open_target.mem_nhds ht)
  exact (ContinuousAlternatingMap.apply ℝ (B × V) ℝ (fun j => (0, e j))).contDiff.contDiffAt.comp t h

theorem Orients.locally_constant (ho : P.Orients e O)
    (i : Fin P.count) {t : B × V} (ht : t ∈ (P.patch i).chart.target) (hy : t.1 ∈ q.target) :
    P.orientation e O i =ᶠ[𝓝 t] (fun _ => P.orientation e O i t) := by
  have h := (regular_vertical (P := P) e ho.1 i t ht hy).continuousAt
  rcases lt_or_gt_of_ne (ho.2 i _ ht hy) with h₁ | h₁
  · filter_upwards [h.eventually (gt_mem_nhds h₁)] with z hz
    exact (Real.sign_of_neg hz).trans (Real.sign_of_neg h₁).symm
  · filter_upwards [h.eventually (lt_mem_nhds h₁)] with z hz
    exact (Real.sign_of_pos hz).trans (Real.sign_of_pos h₁).symm

theorem Orients.regular (ho : P.Orients e O) : P.RegularCoeff (P.orientation e O) :=
  fun i _ ht hy => contDiffAt_const.congr_of_eventuallyEq (ho.locally_constant i ht hy)

theorem Orients.volume_regular (ho : P.Orients e O) (hα : Subfibrations.SmoothTwo α) :
    P.RegularCoeff (P.volumeCoeff e O α) :=
  fun i t ht hy => (ho.regular i t ht hy).mul (regular_vertical (P := P) e hα i t ht hy)

theorem Orients.pair_regular (ho : P.Orients e O) (hα : Subfibrations.SmoothTwo α)
    (a b : B) : P.RegularCoeff (P.pairCoeff e O α a b) := by
  intro i t ht hy
  apply (ho.regular i t ht hy).mul
  have h := (contDiffOn_powerPlot hα (k+1) (P.patch i).chart.open_target (P.inverse i)).contDiffAt
    ((P.patch i).chart.open_target.mem_nhds ht)
  exact (ContinuousAlternatingMap.apply ℝ (B × V) ℝ
    (Fin.cons (a,0) (Fin.cons (b,0) (fun j => (0, e j))))).contDiff.contDiffAt.comp t h

variable [BorelSpace V] [ν.IsAddHaarMeasure]

theorem Orients.volume_smooth (ho : P.Orients e O) (hα : Subfibrations.SmoothTwo α) :
    ContDiffOn ℝ ∞ (P.fiberVolume e O α) q.target :=
  (ho.volume_regular hα).smooth

theorem Orients.pair_smooth (ho : P.Orients e O) (hα : Subfibrations.SmoothTwo α)
    (a b : B) : ContDiffOn ℝ ∞ (P.fiberPair e O α a b) q.target :=
  (ho.pair_regular hα a b).smooth.div_const _

end NonlinearBKNMorphism.Bochner.SubmersionAtlas

