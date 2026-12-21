import NonlinearBKNMorphism.Geometry.HarmonicMetric.FanoSection

/-!
# The vertical moment equation in section coordinates

The base extension used in the comoment condition may differ from
point to point. On a fixed fiber it does not contribute to the derivative.
The resulting potential is for the actual real part of the Higgs field
in the section-centered frame.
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



open Coupling Coupling.Global Graphs.Hamiltonian
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Bochner

local instance momentDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

namespace Centered

variable (C : Centered P u)
  {g : FiberwiseKahlerMetric P} {H : RealConnection B E P.f}
  (A : AlmostConnection P) {D : QuotientDbar P}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
  [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
  {R κ : X → Type*} [∀ x, AddCommGroup (R x)] [∀ x, Module ℂ (R x)]
  (c : (x : X) → Presentation g H θ θbar x F (L x) (R x) (κ x))
  {Ω : Subfibrations.TwoForm (B × E) X}
  (ind : Induces g H (fun x => bilinear (val Ω x))) {t : B} {z : E}

local notation "O" => kahlerOperators g A D θ θbar
local notation "IE" => 𝓘(ℝ,E)
local notation "IX" => 𝓘(ℝ,B × E)


/-- The original fiber, parametrized by a section-centered chart. -/
def slice (t : B) (z : E) : X := C.total.symm (t,z)

theorem slice_smooth (hz : (t,z) ∈ C.total.target) :
    ContMDiffAt IE IX ∞ (C.slice t) z := by
  have hs : ContMDiffAt IE IX ∞ (fun a : E => (t,a)) z :=
    contMDiffAt_const.prodMk_space contMDiffAt_id
  exact (C.product.invAt hz).comp z hs

theorem slice_back (hz : (t,z) ∈ C.total.target) (a : E) :
    Coupling.Global.D E (B × E) (C.slice t) z a = (MetricChart.back C.product hz a).val := by
  let r := fun a : E => (t,a)
  have d : MDifferentiableAt IE IX r z :=
    mdifferentiableAt_const.prodMk_space mdifferentiableAt_id
  have he := mfderiv_comp z ((C.product.invAt hz).mdifferentiableAt (by simp)) d
  have dr := (hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id z)
  change HasFDerivAt r _ z at dr
  rw [mfderiv_eq_fderiv,dr.fderiv] at he
  exact DFunLike.congr_fun he a

variable (D)

theorem real_part (hz : (t,z) ∈ C.total.target) (v : B) :
    let p := C.slice t z
    let b := C.direction t v
    (C.data O).realPart t v z =
      C.product.frame (C.total.map_target hz) ((c p).ev ((c p).U b).val) := by
  let p := C.slice t z
  let b := C.direction t v
  let r : P.T10 p ≃ₗ[ℂ] E := C.product.frame (C.total.map_target hz)
  change (2:ℂ)⁻¹ • ((C.data O).T v (t,z) - (C.data O).U v (t,z)) = _
  rw [C.theta_eq O hz,C.thetaBar_eq O hz]
  change (2:ℂ)⁻¹ • (r (θ.field p b) - r (θbar p (baseBar b))) = r _
  rw [(c p).field,(c p).conjugate_field,← map_sub,← map_sub,(c p).adapted,(c p).conjugate]
  have eq (a d : L p) : a + d - (-a + d) = a + a := by abel
  rw [eq,map_add,map_add,← two_smul ℂ, inv_smul_smul₀ two_ne_zero]

include ind in
theorem metric_slice (hz : (t,z) ∈ C.total.target) (a b : E) :
    (C.data O).g t z a b = plot Ω (C.slice t) z ![a,Complex.I • b] := by
  rw [C.metric_plot H g A D θ θbar ind hz,plot_eval,plot_eval,
    C.slice_back hz,C.slice_back hz]
  rfl

/-- A comoment along the given fiber, evaluated in a fixed base direction. -/
def moment (t : B) (v : B) (z : E) := obs c (C.slice t z) (C.direction t v)

include ind in
theorem moment_derivative (par : ∀ x, LocalParallel c x)
    (hz : (t,z) ∈ C.total.target) (v : B) :
    DifferentiableAt ℝ (C.moment c t v) z ∧ ∀ a,
      fderiv ℝ (C.moment c t v) z a =
        plot Ω (C.slice t) z ![a,(C.data O).realPart t v z] := by
  let p := C.slice t z
  let b := C.direction t v
  obtain ⟨e,he,ce,ci,h⟩ := par p
  let m := baseObs c e (P.f p)
  have hm : MDifferentiableAt IX 𝓘(ℝ,B →L[ℝ] ℝ) m p :=
    h.regular.mdifferentiableAt one_ne_zero
  have hs := (C.slice_smooth hz).mdifferentiableAt (by simp)
  let ev : (B →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ b
  have hd : DifferentiableAt ℝ (m ∘ C.slice t) z :=
    mdifferentiableAt_iff_differentiableAt.mp (hm.comp z hs)
  have heq : C.moment c t v =ᶠ[𝓝 z] ev ∘ m ∘ C.slice t := by
    have d : ContinuousAt (fun w : E => (t,w)) z :=
      continuousAt_const.prodMk_nhds continuousAt_id
    filter_upwards [d.eventually (C.total.open_target.eventually_mem hz)] with w hw
    have hπ : P.f (C.slice t w) = P.f p :=
      (C.product.projection (y := (t,w)) hw).trans (C.product.projection hz).symm
    change _ = obs c (C.slice t w) (anchor e (P.f p) (P.f (C.slice t w)) b)
    rw [hπ, anchor_at e (P.f p) he ce ci]
    rfl
  refine ⟨(ev.differentiableAt.comp z hd).congr_of_eventuallyEq heq,?_⟩
  intro a
  rw [heq.fderiv_eq,fderiv_comp z ev.differentiableAt hd,ev.fderiv]
  have deriv := mfderiv_comp z hm hs
  rw [mfderiv_eq_fderiv] at deriv
  have he' : fderiv ℝ (m ∘ C.slice t) z a =
      mvfderiv IX m p (MetricChart.back C.product hz a).val := by
    have e₁ := DFunLike.congr_fun deriv a
    exact e₁.trans (congrArg (mvfderiv IX m p) (C.slice_back hz a))
  rw [ContinuousLinearMap.comp_apply,he',plot_eval,C.slice_back hz,C.slice_back hz]
  refine (h.vertical (MetricChart.back C.product hz a) b).trans ?_
  have eU := C.real_part A D c hz v
  dsimp only at eU
  erw [eU,MetricChart.back_frame]
  have rep (r : P.T10 p) : Graphs.realVertical P p r = realRepresentative p r := by
    apply Subtype.ext
    exact congrArg (fun q : P.T10 p => vr q.val) (graph10_representative p r).symm
  rw [rep]
  exact (ind.restricts p (MetricChart.back C.product hz a)
    (realRepresentative p ((c p).ev ((c p).U b).val))).symm

end Centered
end NonlinearBKNMorphism.HarmonicMetric
