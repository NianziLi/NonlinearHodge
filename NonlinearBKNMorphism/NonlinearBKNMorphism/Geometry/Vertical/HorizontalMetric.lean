import NonlinearBKNMorphism.Geometry.Vertical.AmbientDbar
import NonlinearBKNMorphism.Geometry.Vertical.CartanMetric
import NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalTransport

/-!
# Horizontal compatibility from preservation of the relative form

The horizontal lift comes from the given quotient splittings. The
Cartan calculation uses their underlying real connection, and the
two-form is its canonical extension of the given relative form.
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


local instance smoothBaseMetric : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance realBaseDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

variable (C : ProductChart P E) (H : RealConnection B E P.f) {y : B × E}
  (g : FiberwiseKahlerMetric P) (A : AlmostConnection P) (D : QuotientDbar P)

/-- Both quotient splittings read the same real horizontal vector. -/
theorem horizontal_induced (ha : InducesPartial P H A) (hd : InducesDbar P H D)
    (hy : y ∈ C.c.target) (v : B) :
    horizontal C A D v y = fiberComponentD B E C.g (C.c.symm y)
      (H.lift (C.c.symm y) (Linearization.baseD C.d.symm y.1 v)) := by
  let x := C.c.symm y
  let b := Linearization.baseD C.d.symm y.1 v
  let L := fiberComponentD B E C.g x
  let R := reader L
  have e (a : B) : R (cMap (H.lift x) (incl10 a)) + R (cMap (H.lift x) (incl01 a)) =
      L (H.lift x a) := by
    change (2 : ℂ)⁻¹ • (L (H.lift x a) + Complex.I • L (H.lift x (-(Complex.I • a)))) +
      (2 : ℂ)⁻¹ • (L (H.lift x a) + Complex.I • L (H.lift x (Complex.I • a))) = _
    rw [map_neg, map_neg, smul_neg, ← sub_eq_add_neg, ← smul_add,sub_add_add_cancel]
    rw [← two_smul ℂ,inv_smul_smul₀ (by norm_num)]
  have h (Z W : ComplexTangent B E x) (he : (P.T01 x).mkQ Z = (P.T01 x).mkQ W) :
      R Z = R W :=
    read_same _ (P.J x) (P.square x) _ (C.cr _ (C.c.map_target hy)) Z W
      ((quotient_eq_iff _ _ _).mp he)
  have ht : R (representative P A D true x b) = R (cMap (H.lift x) (incl10 b)) := by
    apply h
    rw [class_eq]
    exact (ha x b).symm
  have hu : R (representative P A D false x b) = R (cMap (H.lift x) (incl01 b)) := by
    apply h
    rw [class_eq]
    exact (hd x (baseBar b)).symm
  exact (congrArg₂ (· + ·) ht hu).trans (e b)


theorem push_horizontal (ha : InducesPartial P H A) (hd : InducesDbar P H D)
    (hy : y ∈ C.c.target) (v : B) :
    realD (B × E) (B × E) C.c (C.c.symm y)
      (H.lift (C.c.symm y) (Linearization.baseD C.d.symm y.1 v)) = (v,horizontal C A D v y) := by
  let x := C.c.symm y
  let b := Linearization.baseD C.d.symm y.1 v
  let u : B × E := H.lift x b
  have hx : x ∈ C.c.source := C.c.map_target hy
  have ht : y.1 ∈ C.d.target := by
    have e := (C.over _ hx).2
    change (C.c (C.c.symm y)).1 = _ at e
    rw [C.c.right_inv hy] at e
    rw [e]
    exact C.d.map_source (C.over _ hx).1
  have he : projected (B := B) (E := B × E) (P := P) id x u = b := by
    unfold projected
    rw [mfderiv_id]
    exact H.right x b
  have e₁ := direction_fst (E := B × E) C id (s := x) hx mdifferentiableAt_id u
  have e₂ := direction_snd (E := B × E) C id (s := x) hx mdifferentiableAt_id u
  rw [he] at e₁
  have eb := congrArg (fun s : S => (show B →L[ℂ] B from mfderiv IC IC C.d s) b) (C.projection hy)
  rw [mfderiv_id] at e₂
  rw [horizontal_induced C H A D ha hd hy v]
  exact Prod.ext (e₁.trans (eb.trans (C.base_right ht v))) e₂

/-- Proposition 2.17 in the horizontal directions. In particular neither
of the two horizontal fields need be holomorphic along the fibers. -/
theorem horizontal_metric (ha : InducesPartial P H A) (hd : InducesDbar P H D)
    (hp : PreservesFiberForm g H)
    (hy : y ∈ C.c.target) (v : B) (a b : E) :
    fderiv ℝ (fun z => MetricChart.omega C g z a b) y (v,horizontal C A D v y) =
      MetricChart.omega C g y (-verticalPrime (horizontal C A D v) y a) b +
      MetricChart.omega C g y a (-verticalPrime (horizontal C A D v) y b) := by
  have hr := horizontal_smooth C A D (C.c.map_target hy) v
  rw [C.c.right_inv hy] at hr
  have he : ∀ᶠ z in 𝓝 y, ∃ u : B,
      realD (B × E) (B × E) C.c.symm z (v,horizontal C A D v z) = H.lift (C.c.symm z) u := by
    filter_upwards [C.c.open_target.eventually_mem hy] with z hz
    have hf := (C.chartAt (C.c.map_target hz)).mdifferentiableAt (by simp)
    have hi := (C.invAt hz).mdifferentiableAt (by simp)
    let u := Linearization.baseD C.d.symm z.1 v
    have h := realD_left_inv C.c (C.c.map_target hz) hf
      (by rw [C.c.right_inv hz]; exact hi) (H.lift (C.c.symm z) u)
    unfold u at h
    rw [C.c.right_inv hz,push_horizontal C H A D ha hd hz v] at h
    exact ⟨u,h⟩
  apply averaged_metric _ _ a b
  · filter_upwards [C.c.open_target.eventually_mem hy] with z hz
    exact MetricChart.invariant C g hz
  · intro i j
    rw [VerticalDet.omega_transport C g H hp hy v _ (hr.differentiableAt (by simp)) he,
      map_neg,LinearMap.neg_apply,map_neg,sub_eq_add_neg]

namespace FiberConnection
variable (L : FiberConnection P E)

/-- Compatibility of the connection supplied on the fibers with the
restriction of the relative Kähler form. -/
def FiberMetric : Prop := ∀ i x, x ∈ (L.chart i).c.source → ∀ w a b : E,
  let c := L.chart i
  let z := c.c x
  let Q := MetricChart.omega c g
  fderiv ℝ (fun y => Q y a b) z (0,w) =
    Q z (L.symbol i z w a) b + Q z a (L.symbol i z w b)

theorem matrix_metric (ha : InducesPartial P H A) (hd : InducesDbar P H D)
    (hp : PreservesFiberForm g H) (hL : L.FiberMetric g)
    (i x : X) (hx : x ∈ (L.chart i).c.source) (Z : B × E) (a b : E) :
    let c := L.chart i
    let Q := MetricChart.omega c g
    let M := matrix c A D (L.symbol i) x Z
    fderiv ℝ (fun y => Q y a b) (c.c x) Z = Q (c.c x) (M a) b + Q (c.c x) a (M b) := by
  let c := L.chart i
  let z := c.c x
  let F := horizontal c A D Z.1
  let Q := MetricChart.omega c g
  have he : fderiv ℝ (fun y => Q y a b) z Z =
      fderiv ℝ (fun y => Q y a b) z (Z.1,F z) +
      fderiv ℝ (fun y => Q y a b) z (0,Z.2-F z) := by
    rw [← map_add]
    simp
  have hv := hL i x hx (Z.2-F z) a b
  have hh := horizontal_metric c H g A D ha hd hp (c.c.map_source hx) Z.1 a b
  change fderiv ℝ (fun y => Q y a b) z (Z.1,F z) = _ at hh
  dsimp only [matrix,coefficient]
  dsimp only at hv
  unfold Q z at he hh
  unfold c at he hh
  rw [he,hh,hv,map_add,LinearMap.add_apply,map_add]
  abel

end FiberConnection
end NonlinearBKNMorphism.Vertical.Native
