import NonlinearBKNMorphism.Geometry.Graphs.ChartRegularity
import NonlinearBKNMorphism.Geometry.Correspondence.BundleMetrics

/-!
# Recovering the almost Higgs operator from its real contractions

For Proposition 6.8, first work only with a smooth vertical tensor.
The fixed coordinate directions suffice to test smoothness against moving
base vectors. Holomorphic contractions in a smooth complex atlas imply
this test without imposing any complex model on the real fiber.
-/

noncomputable section

namespace NonlinearBKNMorphism.Graphs

open Sections
open TopologicalSpace
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

universe u v w z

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
  (P : ComplexFiberBundleOver B V X S Y)

open Filter ComplexCoordinates NonlinearHodge.PaperGeometry
open scoped Topology

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)

local instance liftBase : IsManifold IB ∞ S := realBaseSmooth B S
local instance liftRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

theorem realVertical_injective (x : X) : Function.Injective (realVertical P x) := by
  intro v w e
  rw [realVertical_eq, realVertical_eq] at e
  exact (Bochner.graph10_representative x v).symm.trans
    ((congrArg (graph10 P x) e).trans (Bochner.graph10_representative x w))

theorem realHiggs_injective : Function.Injective (realHiggs P) := by
  rintro ⟨u,hu⟩ ⟨v,hv⟩ e
  have eq : u = v := by
    funext x
    apply LinearMap.ext
    intro b
    apply realVertical_injective P x
    exact congrArg (fun η : HiggsTensor P => η.theta x b) e
  subst v
  rfl

variable {P}

/-- Smoothness of the contractions in every constant coordinate direction. -/
def HiggsTensor.Smooth (η : HiggsTensor P) : Prop :=
  ∀ (x : X) (s : S), P.f x ∈ (chartAt B s).source → ∀ b,
    SmoothTangentAt B V (η.contraction s b) x

omit [T2Space S] [SecondCountableTopology S] in
private theorem base_chart_inverse (s t : S) (h : t ∈ (chartAt B s).source) :
    let e := chartAt B s
    Function.LeftInverse (realD B B e.symm (e t)) (inChartD ℂ e t) ∧
    Function.RightInverse (realD B B e.symm (e t)) (inChartD ℂ e t) := by
  let e := chartAt B s
  have hc : ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,B) 1 e t :=
    contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds h)
  have ce : ContMDiffOn IB IB ∞ e e.source := contMDiffOn_chart
  have ci : ContMDiffOn IB IB ∞ e.symm e.target := contMDiffOn_chart_symm
  have hr := (ce.contMDiffAt (e.open_source.mem_nhds h)).mdifferentiableAt (by simp)
  have hi := (ci.contMDiffAt (e.open_target.mem_nhds (e.map_source h))).mdifferentiableAt
    (by simp)
  have he (a : B) : inChartD ℂ e t a = realD B B e t a :=
    Linearization.Curved.base_deriv_real (hc.mdifferentiableAt one_ne_zero) hr _
  have hr' := realD_left_inv e.symm (e.map_source h) hi (by rw [e.left_inv h]; exact hr)
  rw [e.left_inv h] at hr'
  constructor
  · intro a
    rw [he]
    exact realD_left_inv e h hr hi a
  · intro a
    rw [he]
    exact hr' a

/-- An almost Higgs field passes the fixed-direction smoothness test. -/
theorem realHiggs_smooth (P : ComplexFiberBundleOver B V X S Y) (θ : AlmostHiggsField P) :
    (realHiggs P θ).Smooth := by
  intro x s hs b
  let e := chartAt B s
  let a (y : X) := realD B B e.symm (e (P.f y)) b
  have ha : ∀ᶠ y in 𝓝 x, inChartD ℂ e (P.f y) (a y) = b := by
    filter_upwards [(P.smooth x).continuousAt.eventually (e.open_source.eventually_mem hs)]
      with y hy
    exact (base_chart_inverse s (P.f y) hy).2 b
  have hab : SmoothBaseAt B V P.f (fun y => incl10 (a y)) x := by
    refine ⟨s,hs,?_,?_⟩
    · exact (contMDiffAt_const (c := b)).congr_of_eventuallyEq ha
    · change ContMDiffAt IX IB ∞ (fun y => inChartD ℂ e (P.f y) (-(Complex.I • a y))) x
      apply (contMDiffAt_const (c := -(Complex.I • b))).congr_of_eventuallyEq
      filter_upwards [ha] with y hy
      rw [map_neg, map_smul, hy]
  exact (θ.smooth a x hab).1

namespace HiggsTensor

variable {η : HiggsTensor P}

private def columns (η : HiggsTensor P) (s : S) (x y : X) : B →L[ℝ] (B × V) :=
  LinearMap.toContinuousLinearMap ((chartD B V x y).comp
    ((verticalSpace B V P.f y).subtype.comp ((η.theta y).comp
      (realD B B (chartAt B s).symm (chartAt B s (P.f y))).toLinearMap)))

private theorem Smooth.columns_smooth (hη : η.Smooth) (x : X) (s : S)
    (hs : P.f x ∈ (chartAt B s).source) :
    ContMDiffAt IX 𝓘(ℝ,B →L[ℝ] (B × V)) ∞ (η.columns s x) x := by
  let e := Module.finBasis ℝ B
  let I := Fin (Module.finrank ℝ B)
  let T : (B →L[ℝ] (B × V)) →ₗ[ℝ] (I → B × V) := {
    toFun := fun u i => u (e i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hin : Function.Injective T := by
    intro u v he
    have h : u.toLinearMap = v.toLinearMap := e.ext fun i => congrFun he i
    exact ContinuousLinearMap.ext fun a => DFunLike.congr_fun h a
  obtain ⟨L,hL⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hin)
  let u := η.columns s x
  have ht : ContMDiffAt IX 𝓘(ℝ,I → B × V) ∞ (T ∘ u) x := by
    apply contMDiffAt_pi_module_iff.mpr
    exact fun i => hη x s hs (e i)
  have eq : L.toContinuousLinearMap ∘ (T ∘ u) = u := by
    funext y
    exact DFunLike.congr_fun hL (u y)
  change ContMDiffAt _ _ _ u x
  rw [← eq]
  exact (L.toContinuousLinearMap.contDiff.contMDiff _).comp x ht

theorem Smooth.moving (hη : η.Smooth) (a : X → B) (x : X)
    (ha : SmoothBaseAt B V P.f (fun y => incl10 (a y)) x) :
    SmoothTangentAt B V (fun y => (η.theta y (a y)).val) x := by
  obtain ⟨s,hs,hb,_⟩ := ha
  let e := chartAt B s
  change ContMDiffAt IX IB ∞ (fun y => inChartD ℂ e (P.f y) (a y)) x at hb
  apply ((hη.columns_smooth x s hs).clm_apply hb).congr_of_eventuallyEq
  filter_upwards [(P.smooth x).continuousAt.eventually (e.open_source.eventually_mem hs)]
    with y hy
  exact congrArg (fun b => chartD B V x y (η.theta y b).val)
    ((base_chart_inverse s (P.f y) hy).1 (a y)).symm

/-- The complex-linear lift uses the fixed graph convention for (1,0) vectors. -/
def lift10 (η : HiggsTensor P) (x : X) : B →ₗ[ℂ] P.T10 x where
  toFun b := graph10 P x (η.theta x b)
  map_add' b a := by
    apply realVertical_injective P x
    apply Subtype.ext
    change (η.theta x (b + a)).val = vr ((graph10 P x (η.theta x b)).val +
      (graph10 P x (η.theta x a)).val)
    rw [map_add, vr_add]
    rfl
  map_smul' c a := by
    apply realVertical_injective P x
    apply Subtype.ext
    change (η.theta x (c • a)).val = vr (c • (graph10 P x (η.theta x a)).val)
    rw [complex_smul_split, map_add, map_smul, map_smul, η.linear_I, vr_smul]
    change _ = c.re • (η.theta x a).val - c.im • (-(P.J x (η.theta x a)).val)
    rw [smul_neg, sub_neg_eq_add]
    rfl

def Smooth.almostHiggs (hη : η.Smooth) : AlmostHiggsField P where
  field := η.lift10
  smooth a x ha := by
    have hr := hη.moving a x ha
    refine ⟨hr,?_⟩
    have hi := P.smooth_J (fun y => η.theta y (a y)) x hr
    change SmoothTangentAt B V (fun y => -(P.J y (η.theta y (a y))).val) x
    unfold SmoothTangentAt
    simp only [map_neg]
    exact hi.neg

@[simp] theorem Smooth.realHiggs_almostHiggs (hη : η.Smooth) :
    realHiggs P hη.almostHiggs = η := rfl

/-- The operator exists and is unique before either integrability equation is imposed. -/
theorem Smooth.existsUnique_almostHiggs (hη : η.Smooth) :
    ∃! θ : AlmostHiggsField P, realHiggs P θ = η :=
  ⟨hη.almostHiggs, hη.realHiggs_almostHiggs,
    fun _ h => realHiggs_injective P (h.trans hη.realHiggs_almostHiggs.symm)⟩

variable {I : TotalJ P} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E] {C : Cover I.endomorphism E}

private theorem Integrable.smooth_coefficients (hη : η.Integrable C)
    (x : X) (s : S) (hs : P.f x ∈ (chartAt B s).source) (b : B) :
    ContDiffAt ℝ ∞ ((C.atPoint x).field (η.contraction s b)) ((C.atPoint x).e x) := by
  let c := C.atPoint x
  let _ := FiniteDimensional.completeSpace ℂ E
  have hx := C.mem x
  have hy := c.e.map_source hx
  have hc : ContinuousAt (P.f ∘ c.e.symm) (c.e x) :=
    P.smooth.continuous.continuousAt.comp (c.e.symm.continuousAt hy)
  have ht : (P.f ∘ c.e.symm) (c.e x) ∈ (chartAt B s).source := by
    rw [Function.comp_apply, c.e.left_inv hx]
    exact hs
  have hd : ∀ᶠ z in 𝓝 (c.e x), DifferentiableAt ℂ (c.field (η.contraction s b)) z := by
    filter_upwards [c.e.open_target.eventually_mem hy,
      hc.eventually ((chartAt B s).open_source.eventually_mem ht)] with z hz hs'
    exact hη.hol x s z hz hs' b
  obtain ⟨U,hu,ho,hz⟩ := mem_nhds_iff.mp hd
  have h : DifferentiableOn ℂ (c.field (η.contraction s b)) U := fun z hz =>
    (show DifferentiableAt ℂ _ z from hu hz).differentiableWithinAt
  have ha := MultiComplexRegularity.differentiableOn_analyticOnNhd ho h
  exact ((ha.contDiffOn ho.uniqueDiffOn).contDiffAt (ho.mem_nhds hz)).restrict_scalars ℝ

/-- Express the holomorphic contractions in the original smooth tangent charts. -/
theorem Integrable.smooth (hη : η.Integrable C) (hC : C.Smooth) : η.Smooth := by
  intro x s hs b
  let c := C.atPoint x
  let e := chartAt (B × V) x
  let f := e ∘ c.e.symm
  have hx : x ∈ c.e.source := C.mem x
  have he : x ∈ e.source := mem_chart_source _ _
  have ho : ContMDiffOn IX IX ∞ e e.source := contMDiffOn_chart
  have hp := (c.smooth_symm (hC x)).contMDiffAt
    (c.e.open_target.mem_nhds (c.e.map_source hx))
  have hq := (hC x).contMDiffAt (c.e.open_source.mem_nhds hx)
  have hf : ContDiffAt ℝ ∞ f (c.e x) := contMDiffAt_iff_contDiffAt.mp
    ((ho.contMDiffAt (e.open_source.mem_nhds he)).comp_of_eq hp (c.e.left_inv hx))
  have hd := (hf.fderiv_right (m := ∞) (by simp)).clm_apply
    (hη.smooth_coefficients x s hs b)
  apply ((contMDiffAt_iff_contDiffAt.mpr hd).comp x hq).congr_of_eventuallyEq
  filter_upwards [c.e.open_source.eventually_mem hx, e.open_source.eventually_mem he]
    with y hy hey
  have hc : MDifferentiableAt IX IX e (c.e.symm (c.e y)) := by
    rw [c.e.left_inv hy]
    exact (ho.contMDiffAt (e.open_source.mem_nhds hey)).mdifferentiableAt (by simp)
  have hi := (c.inverse _ (c.e.map_source hy)).mdifferentiableAt one_ne_zero
  change realD (B × V) (B × V) e y (η.contraction s b y) =
    fderiv ℝ (e ∘ c.e.symm) (c.e y) (c.field (η.contraction s b) (c.e y))
  rw [← realD_model, realD_comp _ hc hi, Chart.field, c.e.left_inv hy,
    ContinuousLinearMap.comp_apply, c.left hy]

theorem Integrable.existsUnique_almostHiggs (hη : η.Integrable C) (hC : C.Smooth) :
    ∃! θ : AlmostHiggsField P, realHiggs P θ = η :=
  (hη.smooth hC).existsUnique_almostHiggs

end HiggsTensor
end NonlinearBKNMorphism.Graphs
