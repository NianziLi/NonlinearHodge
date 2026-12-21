import NonlinearBKNMorphism.Geometry.HarmonicMetric.SectionUnitary
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChartFlat
import NonlinearBKNMorphism.Geometry.Correspondence.SymplecticPreservation

/-!
# Metric compatibility from preservation of the relative form

Cartan's identity with two vertical arguments and a horizontal one
in an adapted chart gives the Lie derivative of the fiber form.
Holomorphicity of the horizontal coefficient in the fiber variables
converts this identity into the metric equation along the section.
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

namespace NonlinearBKNMorphism.HarmonicMetric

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

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open VectorField Coupling Coupling.Global Graphs.Hamiltonian Graphs.ComplexCoordinates
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Bochner

omit [FiniteDimensional ℂ B] [FiniteDimensional ℝ E] in
private theorem metric_cartan {t : B} {v : B} {F : B × E → E}
    {W : B × E → TwoForm (B × E)} {g : B → E → E → E → ℝ}
    (hr : Regular F t) (hd : DifferentiableAt ℝ W (t,0))
    (hm : ∀ᶠ p : B × E in 𝓝 (t,0), ∀ a b,
      g p.1 p.2 a b = W p ![(0,a),(0,Complex.I • b)])
    (ho : ∀ᶠ p : B × E in 𝓝 (t,0), ∀ a, W p ![(v,F p),(0,a)] = 0)
    (hc : ∀ a b : E, extDeriv W (t,0) ![(v,F (t,0)),(0,a),(0,b)] = 0)
    (a b : E) :
    fderiv ℝ (fun q => g q 0 a b) t v + metricLie (g t) (fiber F t) 0 a b = 0 := by
  let p := (t,(0:E))
  let L (y : B × E) := (v,F y)
  let V (z : E) (_ : B × E) := ((0:B),z)
  let K (z : E) := lieBracket ℝ (fiber F t) (fun _ => z) 0
  have dv (z : E) : DifferentiableAt ℝ (V z) p := differentiableAt_const _
  have hl := (hasFDerivAt_const (𝕜 := ℝ) v p).prodMk
    (hr.smooth.differentiableAt two_ne_zero).hasFDerivAt
  have dl : DifferentiableAt ℝ L p := hl.differentiableAt
  have hk (z : E) : K z = -jet F t z := by
    unfold K lieBracket jet
    rw [fderiv_fun_const,hr.hol.self_of_nhds.fderiv_restrictScalars ℝ]
    simp
  have hj : K (Complex.I • b) = Complex.I • K b := by rw [hk,hk,map_smul,smul_neg]
  have br (z : E) : lieBracket ℝ L (V z) p = (0,K z) := by
    rw [hk,jet_eq hr]
    have d : fderiv ℝ L p = _ := hl.fderiv
    simp [lieBracket,V,d,p]
  have bv (z w : E) : lieBracket ℝ (V z) (V w) p = 0 := by simp [lieBracket,V]
  have vv (z : E) : pairing W L (V z) =ᶠ[𝓝 p] fun _ => (0:ℝ) :=
    ho.mono fun _ h => h _
  have hz (z : B × E) : W p ![0,z] = 0 := (W p).map_coord_zero 0 rfl
  let q := pairing W (V a) (V (Complex.I • b))
  have hq : DifferentiableAt ℝ q p := by
    let ev : TwoForm (B × E) →L[ℝ] ℝ :=
      ContinuousAlternatingMap.apply ℝ (B × E) ℝ ![(0,a),(0,Complex.I • b)]
    have e := (ev.differentiableAt (x := W p)).comp p hd
    exact e
  have e : fderiv ℝ q p (L p) = fderiv ℝ (fun s => g s 0 a b) t v +
      fderiv ℝ (fun z => g t z a b) 0 (F p) := by
    have db := (hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (0:E) t)
    have df := (hasFDerivAt_const (𝕜 := ℝ) t (0:E)).prodMk (hasFDerivAt_id (0:E))
    have eb : (fun s => g s 0 a b) =ᶠ[𝓝 t] fun s => q (s,0) :=
      (db.continuousAt.eventually hm).mono fun _ h => h a b
    have ef : (fun z => g t z a b) =ᶠ[𝓝 (0:E)] fun z => q (t,z) :=
      (df.continuousAt.eventually hm).mono fun _ h => h a b
    have eb' := (hq.hasFDerivAt.comp t db).fderiv
    have ef' := (hq.hasFDerivAt.comp (0:E) df).fderiv
    rw [eb.fderiv_eq,ef.fderiv_eq]
    change fderiv ℝ q p (L p) = fderiv ℝ (q ∘ (fun y => (id y,0))) t v +
      fderiv ℝ (q ∘ Prod.mk t) 0 (F p)
    rw [eb',ef',ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,← map_add]
    simp [L]
  have eq := cartan_two hd dl (dv a) (dv (Complex.I • b))
  have hh : extDeriv W p ![L p,V a p,V (Complex.I • b) p] = 0 := hc _ _
  rw [hh,(vv a).fderiv_eq,(vv (Complex.I • b)).fderiv_eq,fderiv_fun_const,
    br,br,hj,bv,hz,swap_two (W p) (0,Complex.I • K b) (V a p)] at eq
  change 0 = fderiv ℝ q p (L p) - (0:ℝ) + 0 -
    W p ![(0,K a),(0,Complex.I • b)] + - W p ![(0,a),(0,Complex.I • K b)] - 0 at eq
  rw [e,← hm.self_of_nhds,← hm.self_of_nhds] at eq
  change fderiv ℝ (fun s => g s 0 a b) t v +
    (fderiv ℝ (fun z => g t z a b) 0 (F p) - g t 0 (K a) b - g t 0 a (K b)) = 0
  exact (by dsimp only [p] at eq ⊢; linarith)

local notation "IX" => 𝓘(ℝ,B × E)
local instance metricRealManifold : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
local instance metricRealDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

namespace Centered

variable (C : Centered P u) (H : RealConnection B E P.f) {y : B × E}
  (g : FiberwiseKahlerMetric P) (A : AlmostConnection P) (D : QuotientDbar P)
  (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)

local notation "O" => kahlerOperators g A D θ θbar

/-- The horizontal field in the harmonic chart is precisely the
coordinate representative of the given metric connection. -/
theorem realLift_induced (ha : InducesPartial P H A) (hd : InducesDbar P H D)
    (hy : y ∈ C.total.target) (v : B) :
    (C.data O).H v y = C.realCoefficient H y v := by
  let x := C.total.symm y
  let b := Linearization.baseD C.base.symm y.1 v
  let L := fiberComponentD B E C.product.g x
  let R := reader L
  have e (a : B) : R (cMap (H.lift x) (incl10 a)) + R (cMap (H.lift x) (incl01 a)) =
      L (H.lift x a) := by
    change (2 : ℂ)⁻¹ • (L (H.lift x a) + Complex.I • L (H.lift x (-(Complex.I • a)))) +
      (2 : ℂ)⁻¹ • (L (H.lift x a) + Complex.I • L (H.lift x (Complex.I • a))) = _
    rw [map_neg, map_neg, smul_neg, ← sub_eq_add_neg, ← smul_add,sub_add_add_cancel]
    exact half_complex _
  have h (Z W : ComplexTangent B E x) (he : (P.T01 x).mkQ Z = (P.T01 x).mkQ W) :
      R Z = R W :=
    read_same _ (P.J x) (P.square x) _ (C.product.cr _ (C.total.map_target hy)) Z W
      ((quotient_eq_iff _ _ _).mp he)
  have ht : R (representative P A D true x b) = R (cMap (H.lift x) (incl10 b)) := by
    apply h
    rw [class_eq]
    exact (ha x b).symm
  have hu : R (representative P A D false x b) = R (cMap (H.lift x) (incl01 b)) := by
    apply h
    rw [class_eq]
    exact (hd x (baseBar b)).symm
  exact (C.realLift_eq O hy v).trans ((congrArg₂ (· + ·) ht hu).trans (e b))

variable {Ω : Subfibrations.TwoForm (B × E) X}
  (hΩ : Induces g H (fun x => bilinear (val Ω x)))

include hΩ in
theorem metric_plot (hy : y ∈ C.total.target) (a b : E) :
    (C.data O).g y.1 y.2 a b = plot Ω C.total.symm y ![(0,a),(0,Complex.I • b)] := by
  classical
  let L := C.product.frame (C.total.map_target hy)
  have eq (z : E) : MetricChart.back C.product hy z = realRepresentative _ (L.symm z) := by
    have e := MetricChart.back_frame C.product hy (L.symm z)
    exact (congrArg (MetricChart.back C.product hy) (L.apply_symm_apply z).symm).trans e
  rw [plot_eval]
  have h := hΩ.restricts (C.total.symm y) (MetricChart.back C.product hy a)
    (MetricChart.back C.product hy (Complex.I • b))
  apply Eq.trans _ h.symm
  erw [MetricChart.back_complex C.product hy b,eq a,eq b]
  simp only [data, Prod.mk.eta, dite_eq_left hy]
  rfl

include hΩ in
theorem orthogonal_plot (ha : InducesPartial P H A) (hd : InducesDbar P H D)
    (hy : y ∈ C.total.target) (v : B) (a : E) :
    plot Ω C.total.symm y ![(v,(C.data O).H v y),(0,a)] = 0 := by
  have hf : MDifferentiableAt IX IX C.total (C.total.symm y) :=
    (C.product.chartAt (C.total.map_target hy)).mdifferentiableAt (by simp)
  have hi : MDifferentiableAt IX IX C.total.symm y := (C.product.invAt hy).mdifferentiableAt (by simp)
  have h := realD_left_inv C.total (C.total.map_target hy) hf
    (by rw [C.total.right_inv hy]; exact hi) (C.liftedAxis H v (C.total.symm y))
  rw [C.total.right_inv hy, ← C.axis_eq H hy v] at h
  rw [C.realLift_induced H g A D θ θbar ha hd hy v,plot_eval]
  change val Ω (C.total.symm y) ![realD (B × E) (B × E) C.total.symm y (C.axis H v y),
    C.product.back y a] = 0
  rw [h]
  exact hΩ.orthogonal _ _ (MetricChart.back C.product hy a)

include hΩ in
theorem metric_of_mixed (ha : InducesPartial P H A) (hd : InducesDbar P H D)
    (hA : RelativeLift A) (hD : Lifting D) (hs : Subfibrations.SmoothTwo Ω)
    (hc : Graphs.MixedClosed (B × E) B P.f Ω)
    (t : B) (ht : t ∈ C.base.target) (v : B) (a b : E) :
    fderiv ℝ (fun q => (C.data O).g q 0 a b) t v +
      metricLie ((C.data O).g t) (fiber ((C.data O).H v) t) 0 a b = 0 := by
  have hr := C.regular_realLift O (C.base.map_target ht) hA hD v
  have hy := C.target (C.base.map_target ht)
  rw [C.base.right_inv ht] at hr hy
  have hw := (regularity_plot hs C.total.open_target C.total_inverse).1.contDiffAt
    (C.total.open_target.mem_nhds hy)
  refine metric_cartan hr (hw.differentiableAt (by simp)) ?_ ?_ ?_ a b
  · filter_upwards [C.total.open_target.eventually_mem hy] with z hz
    exact C.metric_plot H g A D θ θbar hΩ hz
  · filter_upwards [C.total.open_target.eventually_mem hy] with z hz
    exact C.orthogonal_plot H g A D θ θbar hΩ ha hd hz v
  · have d (w : E) : Coupling.Global.D (B × E) B (P.f ∘ C.total.symm) (t,0) (0,w) = 0 := by
      have di : MDifferentiableAt IX IX C.total.symm (t,0) :=
        (C.product.invAt hy).mdifferentiableAt (by simp)
      exact (DFunLike.congr_fun (realD_comp (t,0)
        ((P.smooth _).mdifferentiableAt (by simp)) di) (0,w)).trans (C.product.back_vertical hy w)
    intro i j
    exact hc C.total.symm _ C.total.open_target C.total_inverse (t,0) hy _ _ _ (d i) (d j)

include hΩ in
theorem metric_of_preserves (ha : InducesPartial P H A) (hd : InducesDbar P H D)
    (hA : RelativeLift A) (hD : Lifting D) (hs : Subfibrations.SmoothTwo Ω)
    (hp : PreservesFiberForm g H)
    (t : B) (ht : t ∈ C.base.target) (v : B) (a b : E) :
    fderiv ℝ (fun q => (C.data O).g q 0 a b) t v +
      metricLie ((C.data O).g t) (fiber ((C.data O).H v) t) 0 a b = 0 :=
  C.metric_of_mixed H g A D θ θbar hΩ ha hd hA hD hs
    (hp.mixed_closed hΩ hs) t ht v a b

end Centered

end NonlinearBKNMorphism.HarmonicMetric
