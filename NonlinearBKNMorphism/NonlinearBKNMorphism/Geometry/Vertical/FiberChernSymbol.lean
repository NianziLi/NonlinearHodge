import NonlinearBKNMorphism.Geometry.Vertical.MetricAlong
import NonlinearBKNMorphism.Analysis.ChernLu.ChernUnitary
import NonlinearBKNMorphism.Geometry.Correspondence.VerticalCharts

/-!
# Fiber Chern coefficients from the relative metric

On a fiber-holomorphic product chart the vertical block of the Chern
matrix can be computed using any smooth unitary gauge. No assumption
on the complex structure of the total space is used.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.Vertical.Native
open HarmonicMetric

set_option maxHeartbeats 1000000

universe u v w z r
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z} {ι : Type r}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {u : SmoothSection B E P.f}

local notation "IX" => 𝓘(ℝ,B × E)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open VectorField Coupling Coupling.Global Graphs.Hamiltonian Graphs.ComplexCoordinates
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Bochner


open Complex ChernLu ChernLu.HomChart
open NonlinearHodge.PaperGeometry.MultiComplexRegularity

local instance complexDim : FiniteDimensional ℂ E :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ E

namespace FiberChern
variable (C : ProductChart P E) (g : FiberwiseKahlerMetric P) {y : B × E}

def metric : LocalMetric E C.c.target where
  pair := MetricChart.pairing C g
  positive _ hy := ⟨MetricChart.hermitian C g hy, fun _ _ => rfl⟩
  smooth a b _ hy := (MetricChart.pairing_smooth C g hy a b).contDiffWithinAt

def gauge := (metric C g).J C.c.open_target

theorem gram (hy : y ∈ C.c.target) (a b : E) :
    inner ℂ (gauge C g y a) (gauge C g y b) = form C g y a b :=
  (metric C g).gram C.c.open_target y hy a b

theorem smooth (hy : y ∈ C.c.target) : ContDiffAt ℝ ∞ (op (gauge C g)) y :=
  (metric C g).regular C.c.open_target y hy

/-- Pull the vertical unitary Chern matrix back to the holomorphic
fiber frame, including the derivative of the frame change. -/
def symbol (y : B × E) : E →L[ℝ] E →L[ℂ] E :=
  let J := gauge C g
  let Q := op J y
  let col (w : E) := (J y).symm.toContinuousLinearMap.comp
    (fderiv ℝ (op J) y (0,w) + (chern J y (0,w)).comp Q)
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) {
    toFun := col
    map_add' := by
      intro a b
      ext v
      have e : ((0:B),a+b) = (0,a) + (0,b) := by simp
      simp only [col,e,map_add,ContinuousLinearMap.comp_apply,_root_.add_apply]
      abel
    map_smul' := by
      intro r a
      ext v
      have e : ((0:B),r • a) = r • ((0:B),a) := by simp
      simp only [col,e,RingHom.id_apply,map_smul,ContinuousLinearMap.comp_apply,
        _root_.add_apply,_root_.smul_apply,← smul_add]
      exact map_smul ((J y).symm.restrictScalars ℝ) r _ }

theorem symbol_smooth (hy : y ∈ C.c.target) : ContDiffAt ℝ ∞ (symbol C g) y := by
  let J := gauge C g
  have hh := smooth C g hy
  have hi : ContDiffAt ℝ ∞ (fun t => (J t).symm.toContinuousLinearMap) y := by
    have h := (contDiffAt_map_inverse (n := ∞) (J y)).restrict_scalars ℝ
    apply (h.comp y hh).congr_of_eventuallyEq
    exact Eventually.of_forall fun z => (ContinuousLinearMap.inverse_equiv (J z)).symm
  refine contDiffAt_clm_of_apply _ _ fun w => ?_
  have h₁ := (hh.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := ((0:B),w)))
  have h₂ := (smooth_chern _ hh).clm_apply (contDiffAt_const (c := ((0:B),w)))
  refine contDiffAt_clm_of_apply _ _ fun a => ?_
  let T := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have ha := contDiffAt_const (𝕜 := ℝ) (c := a) (x := y) (n := ∞)
  exact (T.contDiff.contDiffAt.comp y hi).clm_apply
    (((T.contDiff.contDiffAt.comp y h₁).clm_apply ha).add
      ((T.contDiff.contDiffAt.comp y h₂).clm_apply
      ((T.contDiff.contDiffAt.comp y hh).clm_apply ha)))

theorem column (hy : y ∈ C.c.target) (w a : E) :
    gauge C g y (symbol C g y w a) =
      Chern.column (gauge C g) (fun v z => chern (gauge C g) y v z) y (0,w) a := by
  let J := gauge C g
  let Q := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have he : Chern.realMatrix J = Q ∘ op J := rfl
  have de := (Q.hasFDerivAt.comp y
    ((smooth C g hy).differentiableAt (by simp)).hasFDerivAt).fderiv
  change J y ((J y).symm (fderiv ℝ (op J) y (0,w) a +
    chern J y (0,w) (J y a))) = Chern.column J _ y (0,w) a
  rw [ContinuousLinearEquiv.apply_symm_apply,Chern.column,he]
  unfold J
  rw [de]
  rfl

theorem symbol_I (hy : y ∈ C.c.target) (w : E) :
    symbol C g y (I • w) = I • symbol C g y w := by
  ext a
  apply (gauge C g y).injective
  rw [column C g hy,_root_.smul_apply,map_smul,column C g hy]
  rw [show ((0:B),I • w) = I • ((0:B),w) by simp]
  exact (chern_at _ (smooth C g hy)).hol (0,w) a

theorem symbol_metric (hy : y ∈ C.c.target) (w a b : E) :
    fderiv ℝ (fun t => form C g t a b) y (0,w) =
      form C g y (symbol C g y w a) b + form C g y a (symbol C g y w b) := by
  have he : (fun t => form C g t a b) =ᶠ[𝓝 y] fun t => Chern.gram (gauge C g) t a b := by
    filter_upwards [C.c.open_target.eventually_mem hy] with t ht
    exact (gram C g ht a b).symm
  rw [he.fderiv_eq,← gram C g hy,← gram C g hy,column C g hy,column C g hy]
  exact (chern_at _ (smooth C g hy)).gram_derivative _ _ _

end FiberChern
end NonlinearBKNMorphism.Vertical.Native
