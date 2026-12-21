import NonlinearBKNMorphism.Geometry.Correspondence.GraphEnergies
import NonlinearBKNMorphism.Analysis.Bochner.UnitaryVolume

/-!
# The volume of a Hermitian source in the graph convention

The source is a real manifold equipped with a varying almost complex
structure. The unitary graph chart and its rotation give a real frame
and a dual coframe. The top exterior power in this coframe produces the
metric measure with the factor n!, even for discontinuous frame choices.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs

noncomputable section

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}

open MeasureTheory Coupling Transgression

open Sections SmoothMorphism
open Bochner (MetricTensor interleave wedgeEval)
open NzLean.DifferentialGeometry.Definition216

variable {I : TotalJ P}

/-- The real part of a Hermitian source metric on the real tangent bundle. -/
def realSourceMetric (h : (x : X) → Hermitian _ (I.J x))
    (cm : ContinuousForm (B × V) (fun x => (h x).realPart)) :
    MetricTensor (B × V) X where
  form x := (h x).realPart
  symm x v w := by
    change ((h x).form v w).re = ((h x).form w v).re
    exact (congrArg Complex.re ((h x).symm v w)).trans (by simp)
  pos x := (h x).pos
  regular _ _ _ hp hq := cm.eval (p := id) hp hq

section Source
variable (H : RealConnection B V P.f)
    (h : (x : X) → Hermitian _ ((inducedJ P H).J x))
    (cont : ContinuousForm (B × V) (fun x => (h x).fundamentalForm))

/-- The only continuity input is for the original fundamental form. -/
def sourceMetric : MetricTensor (B × V) X :=
  realSourceMetric h (continuous_sourceMetric H h cont)

variable [FiniteDimensional ℝ B] [MeasurableSpace (B × V)] [BorelSpace (B × V)]
    [MeasurableSpace X] [BorelSpace X]

/-- Source measure normalized by the top power, without dividing by n!. -/
def sourceVolume : Measure X :=
  (sourceMetric H h cont).volume (Module.finBasis ℝ (B × V)) (sourceDim B V)

theorem sourceVolume_locallyFinite : IsLocallyFiniteMeasure (sourceVolume H h cont) :=
  (sourceMetric H h cont).locallyFinite _ _

theorem sourceVolume_openPos : (sourceVolume H h cont).IsOpenPosMeasure :=
  (sourceMetric H h cont).openPos _ _

end Source

namespace GraphChart

variable {F : SmoothMorphism P Q} {E : X → Type*} {n : ℕ}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    (C : GraphChart F I E n) (g : GraphMetric P Q I)

local notation "T" => B × V

def firstDual (x : X) (i : Fin n) : Module.Dual ℝ T :=
  (g.source x).realPart (C.frame x i)

def secondDual (x : X) (i : Fin n) : Module.Dual ℝ T :=
  (g.source x).realPart (I.J x (C.frame x i))

/-- Expand a real alternating form in the two halves of the real coframe. -/
def sourceExterior (x : X) (A : RealT B V x → RealT B V x → ℝ) :
    ExteriorAlgebra ℝ (Module.Dual ℝ T) :=
  let e := C.frame x
  let f := I.J x ∘ e
  HermitianTwoForm.form (C.firstDual g x) (C.secondDual g x)
    (fun i => A (e i) (f i)) (fun i j => A (e i) (e j)) (fun i j => A (e i) (f j))
    (fun i j => A (f i) (e j)) (fun i j => A (f i) (f j))

def sourceOmega (x : X) : ExteriorAlgebra ℝ (Module.Dual ℝ T) :=
  C.sourceExterior g x (fun v w => (g.source x).fundamentalForm v w)

def sourceTop (x : X) := C.sourceOmega g x ^ n

variable {g} (u : C.IsUnitaryFor g)

include u in
theorem sourceOmega_eq (x : X) :
    C.sourceOmega g x = Transgression.volumeForm (C.firstDual g x) (C.secondDual g x) := by
  let M := (g.source x).fundamentalForm
  let e := C.frame x
  let f := I.J x ∘ e
  have xy (i j) : M (e i) (f j) = if i = j then 1 else 0 := by
    change ((g.source x).form (C.frame x i) (I.J x (C.frame x j))).im = _
    rw [(g.source x).linear_I, u.orthonormal]
    split <;> simp
  have xx (i j) : M (e i) (e j) = 0 := by
    change ((g.source x).form (C.frame x i) (C.frame x j)).im = _
    rw [u.orthonormal]
    split <;> simp
  have flip (v w) : M v w = -M w v := by
    change ((g.source x).form v w).im = -((g.source x).form w v).im
    rw [(g.source x).symm]
    simp
  have yx (i j) : M (f i) (e j) = -M (e j) (f i) := flip _ _
  have yy (i j) : M (f i) (f j) = 0 := by
    change ((g.source x).form (I.J x (C.frame x i)) (I.J x (C.frame x j))).im = _
    rw [(g.source x).linear_I, (g.source x).symm (I.J x _), (g.source x).linear_I,
      u.orthonormal]
    split <;> simp
  change HermitianTwoForm.form _ _ (fun i => M (e i) (f i)) (fun i j => M (e i) (e j))
    (fun i j => M (e i) (f j)) (fun i j => M (f i) (e j)) (fun i j => M (f i) (f j)) = _
  unfold HermitianTwoForm.form
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
  · simp only [xy, ite_true, one_smul]
    rfl
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
    have hij := (Finset.mem_filter.mp hj).2.ne
    simp [HermitianTwoForm.off, xx, yy, yx, xy, hij, hij.symm]

private theorem sum_interleave {D : Type*} (x y : Fin n → D) (f : D → ℝ) :
    ∑ i, f (interleave x y i) = ∑ i, (f (x i) + f (y i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [interleave]
    erw [Fin.sum_univ_succ (n := 2*n+1), Fin.sum_univ_succ (n := 2*n),
      Fin.sum_univ_succ (n := n)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
    rw [ih]
    ring

include u in
theorem source_coordinates (x : X) (v w : RealT B V x) :
    (g.source x).realPart v w =
      ∑ i, interleave (C.firstDual g x) (C.secondDual g x) i v *
        interleave (C.firstDual g x) (C.secondDual g x) i w := by
  rw [sum_interleave _ _ (fun f : Module.Dual ℝ T => f v * f w), Finset.sum_add_distrib]
  have he := congrArg (fun a => (g.source x).realPart a w) (C.real_expansion u x v)
  rw [map_sum, LinearMap.sum_apply] at he
  simp only [map_smul, LinearMap.smul_apply,
    smul_eq_mul, Fintype.sum_sum_type, realFrame, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply] at he
  exact he.symm

include u in
/-- Pointwise density on any ordered family of 2n real vectors. -/
theorem sourceTop_gram (x : X) (v : Fin (2*n) → T) :
    |wedgeEval v (C.sourceTop g x)| = (n.factorial : ℝ) *
      Real.sqrt |(Matrix.of fun i j => (g.source x).realPart (v i) (v j)).det| := by
  let M := Matrix.of fun i j => interleave (C.firstDual g x) (C.secondDual g x) i (v j)
  have he : Matrix.of (fun i j => (g.source x).realPart (v i) (v j)) = M.transpose * M := by
    ext i j
    exact C.source_coordinates u x (v i) (v j)
  rw [sourceTop, C.sourceOmega_eq u, Bochner.volumeForm_power, map_smul,
    Bochner.wedgeEval_multi, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n.factorial),
    he, Matrix.det_mul, Matrix.det_transpose, ← sq, abs_of_nonneg (sq_nonneg M.det),
    Real.sqrt_sq_eq_abs]

/-- A chart pushes the reference real basis into the tangent space. -/
def sourceVectors (b : Module.Basis (Fin (2*n)) ℝ T) (p x : X) (i : Fin (2*n)) : T :=
  (trivializationAt T (TangentSpace 𝓘(ℝ,T)) p).symmL ℝ x (b i)

variable (cm : ContinuousForm (B × V) (fun x => (g.source x).realPart))

include u in
theorem sourceTop_density (b : Module.Basis (Fin (2*n)) ℝ T) (p x : X) :
    |wedgeEval (sourceVectors b p x) (C.sourceTop g x)| =
      (realSourceMetric g.source cm).density b n p x := by
  rw [C.sourceTop_gram u]
  unfold MetricTensor.density
  congr 4
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply]
  rfl

variable [FiniteDimensional ℝ B]

/-- Real dimension is obtained at the evaluation point, so an empty
source requires no choice of a base point. -/
def reference (x : X) : Module.Basis (Fin (2*n)) ℝ T :=
  Module.finBasisOfFinrankEq ℝ T (by rw [Module.finrank_prod, C.real_dimension ⟨g,u⟩ x])

variable [MeasurableSpace (B × V)] [BorelSpace (B × V)] [MeasurableSpace X] [BorelSpace X]

include u in
/-- The metric measure is the unique measure obtained by integrating
the absolute top exterior power in every source chart. -/
theorem sourceVolume_iff (b : Module.Basis (Fin (2*n)) ℝ T) (μ : Measure X) :
    μ = (realSourceMetric g.source cm).volume (Module.finBasis ℝ T) n ↔
      ∀ (p : X) (A : Set X), MeasurableSet A → A ⊆ (chartAt T p).source →
        μ A = ∫⁻ z in (chartAt T p) '' A,
          ENNReal.ofReal |wedgeEval (sourceVectors b p ((chartAt T p).symm z))
            (C.sourceTop g ((chartAt T p).symm z))| ∂b.addHaar := by
  let m := realSourceMetric g.source cm
  rw [m.volume_basis _ _ b]
  have iff : μ = m.volume b n ↔ m.IsVolume b n μ :=
    ⟨fun he => he.symm ▸ m.volume_spec b n, fun he =>
      (m.existsUnique_volume b n).unique he (m.volume_spec b n)⟩
  rw [iff]
  unfold MetricTensor.IsVolume
  refine forall_congr' fun p => forall_congr' fun A => forall_congr' fun ha =>
    forall_congr' fun hp => ?_
  rw [m.chartMeasure_image b n p ha hp]
  simp only [C.sourceTop_density u cm, MetricTensor.weight, m]

/-- Integral of A wedged with the penultimate power of the fundamental
form. The quotient is signed, while the measure uses the absolute density. -/
def wedgeIntegral (A : (x : X) → RealT B V x → RealT B V x → ℝ) : ℝ :=
  ∫ x, wedgeEval (sourceVectors (C.reference u x) x x)
      (C.sourceExterior g x (A x) * C.sourceOmega g x ^ (n - 1)) /
    wedgeEval (sourceVectors (C.reference u x) x x) (C.sourceTop g x)
      ∂(realSourceMetric g.source cm).volume (Module.finBasis ℝ T) n

theorem wedgeIntegral_eq (hn : 0 < n) (A : (x : X) → RealT B V x → RealT B V x → ℝ) :
    C.wedgeIntegral u cm A =
      ∫ x, (∑ i, A x (C.frame x i) (I.J x (C.frame x i))) / n
        ∂(realSourceMetric g.source cm).volume (Module.finBasis ℝ T) n := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hp : wedgeEval (sourceVectors (C.reference u x) x x) (C.sourceTop g x) ≠ 0 := by
    rw [← abs_pos, C.sourceTop_density u cm]
    exact (realSourceMetric g.source cm).density_pos _ _ _ _ (mem_chart_source T x)
  have he : C.sourceExterior g x (A x) * C.sourceOmega g x ^ (n - 1) =
      ((∑ i, A x (C.frame x i) (I.J x (C.frame x i))) / (n : ℝ)) • C.sourceTop g x := by
    rw [sourceTop, C.sourceOmega_eq u]
    exact Bochner.wedge_trace (C.firstDual g x) (C.secondDual g x) hn _ _ _ _ _
  dsimp only
  rw [he, map_smul, smul_eq_mul, div_eq_iff hp]

end GraphChart

end
end NonlinearBKNMorphism.Graphs
