import NonlinearBKNMorphism.Geometry.HarmonicMetric.HarmonicFromHiggs
import NonlinearBKNMorphism.Geometry.Correspondence.GeneratorCriterion

/-!
# Infinitesimal symmetries of the vertical form

Closedness of the contraction on each fiber can be tested on arbitrary
smooth parametrizations of that fiber. For a relatively holomorphic
generator this implies the Killing equation in every centered chart.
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

set_option maxHeartbeats 2000000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}

local notation "IB" => 𝓘(ℝ,B)

open NzLean.RelativelyKahlerFibrations.Definition42
open Coupling Coupling.Global Graphs.Hamiltonian Graphs.Hamiltonian.AdaptedCoordinates
open Graphs.Hamiltonian.GeometricData Graphs.SmoothMorphism
open Bochner VectorField

local instance sectionSymmetryBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
local instance sectionSymmetryDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

/-- Test the closedness of the contraction with the relative Kähler form
on parametrizations of one fiber. Only vertical vectors enter the test. -/
def SymplecticField (g : FiberwiseKahlerMetric P) (s : S)
    (Z : (x : {y : X // P.f y = s}) → P.T10 x.val) : Prop :=
  ∀ (p : E → X) (z : E) (α : E → E → ℝ),
    (∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,B × E) ∞ p y ∧
      ∃ hy : P.f (p y) = s, ∀ a, ∃ v : verticalSpace B E P.f (p y),
        v.val = Global.D E (B × E) p y a ∧
        α a y = g.omegaRel.form (p y) (realRepresentative _ (Z ⟨p y,hy⟩)) v) →
    ∀ a b, fderiv ℝ (α a) z b = fderiv ℝ (α b) z a

/-- Only the real components of the given field need be symplectic. -/
def SymplecticGenerators (g : FiberwiseKahlerMetric P)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x) : Prop :=
  ∀ s b, SymplecticField g s (fun x => Graphs.Hamiltonian.intrinsic θ θbar x.val b)

section Cartan

omit [FiniteDimensional ℝ E] in
private theorem symplectic_killing {X : E → E} {W : E → TwoForm E} {g : E → E → E → ℝ}
    (hh : DifferentiableAt ℂ X 0)
    (hw : ContDiffAt ℝ 1 W 0)
    (hc : ∀ x y z, extDeriv W 0 ![x,y,z] = 0)
    (hm : ∀ᶠ z in 𝓝 (0:E), ∀ a b, g z a b = W z ![a,Complex.I • b])
    (hd : ∀ v w, fderiv ℝ (pairing W X (fun _ => v)) 0 w =
      fderiv ℝ (pairing W X (fun _ => w)) 0 v)
    (a b : E) : metricLie g X 0 a b = 0 := by
  let V (v : E) (_ : E) := v
  let K (v : E) := lieBracket ℝ X (V v) 0
  have dv (v : E) : DifferentiableAt ℝ (V v) 0 := differentiableAt_const _
  have hk (v : E) : K v = -fderiv ℂ X 0 v := by
    unfold K V lieBracket
    rw [fderiv_fun_const, hh.fderiv_restrictScalars ℝ]
    simp
  have hj : K (Complex.I • b) = Complex.I • K b := by rw [hk,hk,map_smul,smul_neg]
  have eq := cartan_two (hw.differentiableAt one_ne_zero) (hh.restrictScalars ℝ)
    (dv a) (dv (Complex.I • b))
  have he : pairing W (V a) (V (Complex.I • b)) =ᶠ[𝓝 (0:E)] fun z => g z a b :=
    hm.mono fun z hz => (hz a b).symm
  have hv : lieBracket ℝ (V a) (V (Complex.I • b)) 0 = 0 := by simp [lieBracket,V]
  have h0 : W 0 ![0,X 0] = 0 := (W 0).map_coord_zero 0 rfl
  rw [hc, he.fderiv_eq,hv,h0] at eq
  change 0 = fderiv ℝ (fun z => g z a b) 0 (X 0) -
    fderiv ℝ (pairing W X (V (Complex.I • b))) 0 a +
    fderiv ℝ (pairing W X (V a)) 0 (Complex.I • b) -
    W 0 ![K a,Complex.I • b] + W 0 ![K (Complex.I • b),a] - 0 at eq
  rw [hd (Complex.I • b) a,sub_add_cancel,hj,swap_two (W 0) (Complex.I • K b) a,
    ← hm.self_of_nhds,← hm.self_of_nhds,sub_zero,← sub_eq_add_neg] at eq
  exact eq.symm

end Cartan

namespace Centered

variable {u : SmoothSection B E P.f} (C : Centered P u)
    (g : FiberwiseKahlerMetric P) (A : AlmostConnection P) (D : QuotientDbar P)
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {t : B}

local notation "O" => kahlerOperators g A D θ θbar

theorem real_part_frame {z : E} (hz : (t,z) ∈ C.total.target) (v : B) :
    (C.data O).realPart t v z = C.product.frame (C.total.map_target hz)
      (Graphs.Hamiltonian.intrinsic θ θbar (C.slice t z) (C.direction t v)) := by
  let r := C.product.frame (C.total.map_target hz)
  change (2:ℂ)⁻¹ • ((C.data O).T v (t,z) - (C.data O).U v (t,z)) = _
  rw [C.theta_eq O hz,C.thetaBar_eq O hz]
  change (2:ℂ)⁻¹ • (r (θ.field _ _) - r (θbar _ _)) = r _
  rw [← map_sub,← map_smul]
  rfl

theorem real_part_hol (hθ : GeneratorSections P θ θbar)
    (ht : t ∈ C.base.target) (v : B) :
    DifferentiableAt ℂ ((C.data O).realPart t v) 0 := by
  let s := C.base.symm t
  let x := u.map s
  let b := axisCoord s (C.direction t v)
  have hx : P.f x = s := u.right s
  have hs : s ∈ C.base.source := C.base.map_target ht
  have e : C.product.c x = (t,0) :=
    (C.section_coord hs).trans (congrArg (fun y => (y,(0:E))) (C.base.right_inv ht))
  obtain ⟨L,hL,hbr,U,hU,hxU,he⟩ := hθ s b x (by rw [hx]; exact mem_chart_source _ _)
  have d := C.product.relative_of_bracket (C.source s hs)
    ((C.product.components_smooth L (C.source s hs) hL).differentiableAt (by simp))
    (L := fun y => (L y).val) (by
      filter_upwards [C.total.open_source.eventually_mem (C.source s hs)] with y hy
      exact (C.product.components_frame L hy).symm) hbr
  change RelativeAt _ (C.product.c x) at d
  rw [e] at d
  apply d.fiber.congr_of_eventuallyEq
  have hz : (t,(0:E)) ∈ C.total.target := e ▸ C.total.map_source (C.source s hs)
  have hx' : C.total.symm (t,0) ∈ U := by
    rw [show C.total.symm (t,0) = x by rw [← e]; exact C.total.left_inv (C.source s hs)]
    exact hxU
  have i : ContinuousAt (fun z : E => (t,z)) 0 := continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [i.eventually (C.total.open_target.eventually_mem hz),
    ((C.total.symm.continuousAt hz).comp i).eventually (hU.eventually_mem hx')] with z hy hU'
  have hy' : P.f (C.total.symm (t,z)) = s := C.product.projection hy
  have ee := he (C.total.symm (t,z)) hU' (by rw [hy']; exact mem_chart_source _ _)
  change Graphs.Hamiltonian.intrinsic θ θbar (C.total.symm (t,z))
    (baseAxis s b (P.f (C.total.symm (t,z)))) = _ at ee
  rw [hy',show baseAxis s b s = C.direction t v from center_axis s _] at ee
  rw [C.real_part_frame g A D hy]
  exact congrArg (C.product.frame (C.total.map_target hy)) ee

/-- Symplecticity of the real generators implies the infinitesimal
metric equation without choosing potentials. -/
theorem killing_of_symplectic (H : RealConnection B E P.f) (hp : PreservesFiberForm g H)
    (hs : SymplecticGenerators g θ θbar) (hθ : GeneratorSections P θ θbar)
    (ht : t ∈ C.base.target) :
    (C.data O).KillingAt t := by
  have hy : (t,(0:E)) ∈ C.total.target := by
    have h := C.target (C.base.map_target ht)
    rwa [C.base.right_inv ht] at h
  let V := (fun z : E => (t,z)) ⁻¹' C.total.target
  have hV : IsOpen V := C.total.open_target.preimage (continuous_const.prodMk continuous_id)
  have h₀ : (0:E) ∈ V := hy
  have hq : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,B × E) ∞ (C.slice t) V :=
    fun _ h => (C.slice_smooth h).contMDiffWithinAt
  have hi := connectionTwo_induces g H
  have hw : Subfibrations.SmoothTwo (connectionTwo g H) := connectionTwo_smooth g H
  have hd := (regularity_plot hw hV hq).1.contDiffAt (hV.mem_nhds h₀)
  let W := plot (connectionTwo g H) (C.slice t)
  have d (a : E) : Global.D E B (P.f ∘ C.slice t) 0 a = 0 := by
    have e : P.f ∘ C.slice t =ᶠ[𝓝 (0:E)] fun _ => C.base.symm t :=
      (hV.eventually_mem h₀).mono fun _ hz => C.product.projection hz
    rw [Global.D,e.mfderiv_eq, mfderiv_const]
    rfl
  have hc (a b c : E) : extDeriv W 0 ![a,b,c] = 0 :=
    hp.mixed_closed hi hw (C.slice t) V hV hq 0 h₀ a b c (d b) (d c)
  intro v
  have hh := C.real_part_hol g A D hθ ht v
  refine ⟨hh,symplectic_killing hh (hd.of_le (by simp)) hc ?_ ?_⟩
  · exact (hV.eventually_mem h₀).mono fun _ hz => C.metric_slice A D hi hz
  · apply hs (C.base.symm t) (C.direction t v) (C.slice t)
    filter_upwards [hV.eventually_mem h₀] with z hz
    refine ⟨C.slice_smooth hz,C.product.projection hz,fun a =>
      ⟨MetricChart.back C.product hz a,(C.slice_back hz a).symm,?_⟩⟩
    change plot (connectionTwo g H) (C.slice t) z ![(C.data O).realPart t v z,a] = _
    rw [plot_eval, C.slice_back hz, C.slice_back hz]
    erw [C.real_part_frame g A D hz v,MetricChart.back_frame]
    exact hi.restricts _ _ _

end Centered
end NonlinearBKNMorphism.HarmonicMetric
