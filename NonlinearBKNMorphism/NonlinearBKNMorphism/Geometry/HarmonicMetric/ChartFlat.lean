import NonlinearBKNMorphism.Geometry.HarmonicMetric.SectionLinearization
import NonlinearBKNMorphism.Geometry.Graphs.InducedAtlas
import NonlinearBKNMorphism.Geometry.Correspondence.CurvatureAction

/-!
# Curvature of the original flat connection in any adapted chart

The coordinates of a section need not be preferred charts on the base.
The derivative terms in the change of axes cancel by the symmetry of
the second differential. Lie bracket naturality then identifies the
chart curvature used to linearize along the section.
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

open VectorField Coupling.Global Graphs.Hamiltonian Graphs.ComplexCoordinates
local notation "IX" => 𝓘(ℝ,B × E)
local instance realManifold : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
local instance realDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
local instance completeProd : CompleteSpace (B × E) := FiniteDimensional.completeSpace ℝ (B × E)

namespace Centered

variable (C : Centered P u) (K : RealConnection B E P.f) {x : X} {y : B × E}

/-- The horizontal lift of a constant field in the given base chart. -/
def liftedAxis (a : B) (x : X) : TangentSpace IX x :=
  K.lift x (Linearization.baseD C.base.symm (C.base (P.f x)) a)

private theorem coeff_deriv (T : S → B →L[ℝ] B)
    (ht : ContMDiffAt IB 𝓘(ℝ,B →L[ℝ] B) ∞ T (P.f x)) (a : B) (v : B × E) :
    mvfderiv IX (fun y => T (P.f y) a) x v =
      mvfderiv IB T (P.f x) (D (B × E) B P.f x v) a := by
  let L := ContinuousLinearMap.apply ℝ B a
  have h := ht.mdifferentiableAt (by simp)
  have k := (P.smooth x).mdifferentiableAt (by simp)
  have d := mfderiv_comp x (L.differentiableAt (x := T (P.f x))).mdifferentiableAt (h.comp x k)
  rw [mfderiv_eq_fderiv,L.fderiv,mfderiv_comp x h k] at d
  exact DFunLike.congr_fun d v

theorem flat_liftedAxis (hK : Graphs.FlatConnection (P := P) K)
    (hx : P.f x ∈ C.base.source) (a b : B) :
    mlieBracket IX (C.liftedAxis K a) (C.liftedAxis K b) x = 0 := by
  let s := P.f x
  let e := chartAt B s
  let f := C.base
  have he : s ∈ e.source := mem_chart_source _ _
  have hf : s ∈ f.source := hx
  have ce : ContMDiffOn IB IB ∞ e e.source := contMDiffOn_chart
  have ci : ContMDiffOn IB IB ∞ e.symm e.target := contMDiffOn_chart_symm
  let W (y : X) : B →ₗ[ℝ] TangentSpace IX y :=
    (K.lift y).comp (anchor e s (P.f y)).toLinearMap
  let T := transition e f s
  let p (v : B) (y : X) := T (P.f y) v
  have ht : ContMDiffAt IB 𝓘(ℝ,B →L[ℝ] B) ∞ T s :=
    transition_smooth e f s he hf ce C.real C.invReal
  have hp (v : B) : ContMDiffAt IX IB ∞ (p v) x :=
    (ht.comp x (P.smooth x)).clm_apply contMDiffAt_const
  have hw (v : B) : ContMDiffAt IX (ModelWithCorners.prod IX IX) ∞
      (fun y => (⟨y,W y v⟩ : TangentBundle IX X)) x :=
    horizontal_smooth (P := P) (K := K) (r := s) he (axisCoord s v)
  have germ (v : B) : C.liftedAxis K v =ᶠ[𝓝 x] (fun y => W y (p v y)) := by
    filter_upwards [(P.smooth x).continuousAt.eventually
      (transition_comp e f s he hf ce ci C.invReal)] with y hy
    exact congrArg (K.lift y) (DFunLike.congr_fun hy.symm v)
  have dp (v : B) : D (B × E) B P.f x (W x (p v x)) = D B B f.symm (f s) v := by
    rw [← (germ v).eq_of_nhds]
    exact K.right _ _
  have symm : mvfderiv IX (p b) x (W x (p a x)) = mvfderiv IX (p a) x (W x (p b x)) := by
    have ha := coeff_deriv (P := P) (x := x) T ht b (W x (p a x))
    have hb := coeff_deriv (P := P) (x := x) T ht a (W x (p b x))
    rw [dp] at ha hb
    exact ha.trans ((transition_symm e f s he hf ce C.real C.invReal a b).trans hb.symm)
  have eq := ((germ a).mlieBracket_vectorField_eq (germ b)).trans
    (bracket_freeze W hw (hp a) (hp b) symm)
  exact eq.trans (hK s x he (axisCoord s (p a x)) (axisCoord s (p b x)))

def axis (a : B) (y : B × E) := (a,C.realCoefficient K y a)

theorem axis_eq (hy : y ∈ C.total.target) (a : B) :
    C.axis K a y = realD (B × E) (B × E) C.total (C.total.symm y)
      (C.liftedAxis K a (C.total.symm y)) := by
  let x := C.total.symm y
  have hx : x ∈ C.total.source := C.total.map_target hy
  have ht : C.base (P.f x) = y.1 := (C.projection _ hx).symm.trans
    (congrArg Prod.fst (C.total.right_inv hy))
  let b := Linearization.baseD C.base.symm y.1 a
  have h : MDifferentiableAt IX IX C.total x := (C.product.chartAt hx).mdifferentiableAt (by simp)
  have hb : MDifferentiableAt IB IB C.base (P.f x) :=
    (C.product.baseAt (C.lies_over _ hx)).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt IX IB Prod.fst (C.total x) :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
  have hg : MDifferentiableAt IX 𝓘(ℝ,E) Prod.snd (C.total x) :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd
  have e : Prod.fst ∘ C.total =ᶠ[𝓝 x] C.base ∘ P.f := by
    filter_upwards [C.total.open_source.mem_nhds hx] with z hz
    exact C.projection _ hz
  have de := realD_congr (D := B × E) (A := B) e
  rw [realD_comp x hf h,realD_model,hasFDerivAt_fst.fderiv,
    realD_comp x hb ((P.smooth x).mdifferentiableAt (by simp))] at de
  have dg := realD_comp x hg h
  rw [realD_model,hasFDerivAt_snd.fderiv] at dg
  have el : C.liftedAxis K a x = K.lift x b := by rw [liftedAxis,ht]
  rw [el]
  apply Prod.ext
  · have ea : realD B B C.base (P.f x) b = a := by
      unfold b
      rw [← ht]
      exact chart_inverse C.base _ (C.lies_over _ hx) C.real C.invReal a
    exact ((DFunLike.congr_fun de (K.lift x b)).trans
      ((congrArg (realD B B C.base (P.f x)) (K.right x b)).trans ea)).symm
  · exact DFunLike.congr_fun dg (K.lift x b)

theorem axis_smooth (hy : y ∈ C.total.target) (a : B) :
    ContDiffAt ℝ ∞ (C.axis K a) y := by
  have hp : ContMDiffAt IX IX ∞ C.total.symm y := C.product.invAt hy
  have hq : ContMDiffAt IX IX ∞ C.total (C.total.symm y) :=
    C.product.chartAt (C.total.map_target hy)
  apply (chart_horizontal K hp hq (a,0)).congr_of_eventuallyEq
  filter_upwards [C.total.open_target.eventually_mem hy] with z hz
  rw [C.axis_eq K hz]
  have e : P.f ∘ C.total.symm =ᶠ[𝓝 z] C.base.symm ∘ Prod.fst :=
    (C.total.open_target.eventually_mem hz).mono fun _ h => C.product.projection h
  have hd : MDifferentiableAt IX IB Prod.fst z :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
  have hi : MDifferentiableAt IB IB C.base.symm z.1 :=
    (C.product.invBaseAt (C.in_base hz)).mdifferentiableAt (by simp)
  have de := realD_congr (D := B × E) (A := B) e
  have dj : MDifferentiableAt IX IX C.total.symm z :=
    (C.product.invAt hz).mdifferentiableAt (by simp)
  rw [realD_comp z ((P.smooth _).mdifferentiableAt (by simp)) dj,
    realD_comp z hi hd,realD_model,
    hasFDerivAt_fst.fderiv] at de
  have ht := C.projection _ (C.total.map_target hz)
  rw [C.total.right_inv hz] at ht
  unfold liftedAxis
  rw [← ht]
  exact congrArg (fun v => realD (B × E) (B × E) C.total (C.total.symm z)
    (K.lift (C.total.symm z) v)) (DFunLike.congr_fun de.symm (a,0))

private theorem invert (hx : x ∈ C.total.source) :
    (realD (B × E) (B × E) C.total x).inverse =
      realD (B × E) (B × E) C.total.symm (C.total x) := by
  have hf : MDifferentiableAt IX IX C.total x :=
    (C.product.chartAt hx).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt IX IX C.total.symm (C.total x) :=
    (C.product.invAt (C.total.map_source hx)).mdifferentiableAt (by simp)
  have he := realD_left_inv C.total.symm (C.total.map_source hx) hg
    (by rw [C.total.left_inv hx]; exact hf)
  rw [C.total.left_inv hx] at he
  exact ContinuousLinearMap.inverse_eq (ContinuousLinearMap.ext he)
    (ContinuousLinearMap.ext (realD_left_inv C.total hx hf hg))

private theorem pull_axis (hx : x ∈ C.total.source) (a : B) :
    mpullback IX IX C.total (C.axis K a) =ᶠ[𝓝 x] C.liftedAxis K a := by
  filter_upwards [C.total.open_source.eventually_mem hx] with z hz
  change (realD (B × E) (B × E) C.total z).inverse (C.axis K a (C.total z)) = _
  rw [C.invert hz,C.axis_eq K (C.total.map_source hz) a,C.total.left_inv hz]
  exact realD_left_inv C.total hz
    ((C.product.chartAt hz).mdifferentiableAt (by simp))
    ((C.product.invAt (C.total.map_source hz)).mdifferentiableAt (by simp)) _

/-- The curved coordinate field has vanishing bracket whenever the
original real connection has zero curvature on preferred base axes. -/
theorem flat_axis (hK : Graphs.FlatConnection (P := P) K)
    (hy : y ∈ C.total.target) (a b : B) :
    lieBracket ℝ (C.axis K a) (C.axis K b) y = 0 := by
  obtain ⟨x,hx,rfl⟩ := C.total.surjOn hy
  have hmin : minSmoothness ℝ 2 = 2 := by
    unfold minSmoothness
    simp [show IsRCLikeNormedField ℝ from inferInstance]
  let _ : IsManifold IX (minSmoothness ℝ 2) X := by rw [hmin]; infer_instance
  have hf : ContMDiffAt IX IX ∞ C.total x := C.product.chartAt hx
  have hg : ContMDiffAt IX IX ∞ C.total.symm (C.total x) := C.product.invAt (C.total.map_source hx)
  have haxis (v : B) : MDifferentiableAt IX (ModelWithCorners.prod IX IX)
      (fun z => (⟨z,C.axis K v z⟩ : TangentBundle IX (B × E))) (C.total x) := by
    apply ContMDiffAt.mdifferentiableAt (n := ∞) _ (by simp)
    refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id,?_⟩
    simpa only [trivializationAt_model_space_apply] using!
      (contMDiffAt_iff_contDiffAt.mpr (C.axis_smooth K (C.total.map_source hx) v))
  have h := mpullback_mlieBracket (I := IX) (I' := IX)
    (f := ⇑C.total) (x₀ := x) (V := C.axis K a) (W := C.axis K b)
    (haxis a) (haxis b) hf (by rw [hmin]; simp)
  have he := h.trans (((C.pull_axis K hx a).mlieBracket_vectorField_eq (C.pull_axis K hx b)).trans
    (C.flat_liftedAxis K hK (C.lies_over x hx) a b))
  change (realD (B × E) (B × E) C.total x).inverse
    (mlieBracket IX (C.axis K a) (C.axis K b) (C.total x)) = 0 at he
  rw [C.invert hx] at he
  have hri := realD_left_inv C.total.symm (C.total.map_source hx) (hg.mdifferentiableAt (by simp))
    (by rw [C.total.left_inv hx]; exact hf.mdifferentiableAt (by simp))
  let U (a : B) (z : B × E) : TangentSpace IX z := C.axis K a z
  have ee := mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ) (E := B × E)
    (V := U a) (W := U b) (s := Set.univ)
  rw [lieBracketWithin_univ] at ee
  exact (congrFun ee _).symm.trans (hri.injective (he.trans (map_zero _).symm))

theorem flat_realCoefficient (hK : Graphs.FlatConnection (P := P) K)
    (hy : y ∈ C.total.target) (a b : B) :
    RealChart.curvature (C.realCoefficient K) (fun _ => a) (fun _ => b) y = 0 := by
  have hb : lieBracket ℝ (fun _ : B => a) (fun _ => b) = 0 := by
    funext t
    simp [lieBracket]
  have e (v w : B) :
      (fderiv ℝ (C.axis K v) y (C.axis K w y)).2 =
        fderiv ℝ (RealChart.lift (C.realCoefficient K) (fun _ => v)) y (C.axis K w y) := by
    have d := (C.axis_smooth K hy v).differentiableAt (by simp)
    have h := (hasFDerivAt_snd.comp y d.hasFDerivAt).fderiv
    exact (DFunLike.congr_fun h (C.axis K w y)).symm
  have h := congrArg Prod.snd (C.flat_axis K hK hy a b)
  rw [lieBracket,Prod.snd_sub,e,e] at h
  rw [RealChart.curvature,hb]
  simpa only [RealChart.lift,Pi.zero_apply,map_zero,sub_zero,axis,Prod.snd_zero] using h

/-- The curvature germ required in the two linearization theorems. -/
theorem flat_curvature_germ (hK : Graphs.FlatConnection (P := P) K)
    (s : S) (hs : s ∈ C.base.source) (a b : B) :
    ∀ᶠ z in 𝓝 (0:E), RealChart.curvature (C.realCoefficient K)
      (fun _ => a) (fun _ => b) (C.base s,z) = 0 := by
  have d : ContinuousAt (fun z : E => (C.base s,z)) 0 := continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [d.eventually (C.total.open_target.mem_nhds (C.target hs))] with z hz
  exact C.flat_realCoefficient K hK hz a b

end Centered
end NonlinearBKNMorphism.HarmonicMetric
