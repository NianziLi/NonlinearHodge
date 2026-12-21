import NonlinearBKNMorphism.Geometry.HarmonicMetric.MomentVolume
import NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalGenerator

/-!
# Determinant density along Higgs generators

On a fiber of an adapted chart the extension of a tangent vector on the
base is constant along the slice. Differentiating its comoment produces
a Hamiltonian for the real generator, with the factor of two determined
by the difference of the Higgs and conjugate Higgs fields.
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

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {D : QuotientDbar P}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner

namespace VerticalDet

variable (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)
  (i : X)

local notation "IM" => 𝓘(ℂ,B × E)
local notation "IR" => 𝓘(ℝ,B × E)

open Coupling Coupling.Global Graphs.Hamiltonian MetricChart

local instance densityDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

variable {g : FiberwiseKahlerMetric P} {H : RealConnection B E P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
  [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
  {R κ : X → Type*} [∀ x, AddCommGroup (R x)] [∀ x, Module ℂ (R x)]
  (c : (x : X) → Presentation g H θ θbar x F (L x) (R x) (κ x))
  (par : ∀ x, LocalParallel c x)
  {Ω : Subfibrations.TwoForm (B × E) X}
  (ind : Induces g H (fun x => bilinear (val Ω x)))
  (sm : Subfibrations.SmoothTwo Ω) (cl : Subfibrations.ClosedTwo Ω)

local notation "Q" => C.product hC i

omit [FiniteDimensional ℂ E] in
theorem intrinsic_ev (x : X) (b : B) :
    Graphs.Hamiltonian.intrinsic θ θbar x b = (c x).ev ((c x).U b).val := by
  rw [Graphs.Hamiltonian.intrinsic,(c x).field,(c x).conjugate_field,← map_sub,
    (c x).adapted,(c x).conjugate]
  have eq (a d : L x) : a + d - (-a + d) = a + a := by abel
  rw [eq,map_add,← two_smul ℂ,inv_smul_smul₀ two_ne_zero]

def generatorMoment (v t : B) (z : E) :=
  2 * obs c (slice Q t z) (Linearization.baseD (Q).d.symm t v)

omit [FiniteDimensional ℂ E] in
include par in
theorem generator_moment {t : B} {z : E} (hz : (t,z) ∈ (C.atPoint i).e.target) (v : B) :
    DifferentiableAt ℝ (generatorMoment C hC i c v t) z ∧ ∀ a,
      fderiv ℝ (generatorMoment C hC i c v t) z a =
        omega Q g (t,z) a (generatorCoeff C hC i θ θbar v (t,z)) := by
  let p := slice Q t z
  let b := Linearization.baseD (Q).d.symm t v
  obtain ⟨e,he,ce,ci,h⟩ := par p
  let m := baseObs c e (P.f p)
  have hm : MDifferentiableAt IR 𝓘(ℝ,B →L[ℝ] ℝ) m p :=
    h.regular.mdifferentiableAt one_ne_zero
  have hs := (slice_smooth Q hz).mdifferentiableAt (by simp)
  let ev : (B →L[ℝ] ℝ) →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.apply ℝ ℝ b
  have hd : DifferentiableAt ℝ (m ∘ slice Q t) z :=
    mdifferentiableAt_iff_differentiableAt.mp (hm.comp z hs)
  have heq : generatorMoment C hC i c v t =ᶠ[𝓝 z] ev ∘ m ∘ slice Q t := by
    have d : ContinuousAt (fun w : E => (t,w)) z :=
      continuousAt_const.prodMk_nhds continuousAt_id
    filter_upwards [d.eventually ((C.atPoint i).e.open_target.eventually_mem hz)] with w hw
    have hπ : P.f (slice Q t w) = P.f p :=
      ((Q).projection (y := (t,w)) hw).trans ((Q).projection (y := (t,z)) hz).symm
    change _ = 2 * obs c (slice Q t w) (anchor e (P.f p) (P.f (slice Q t w)) b)
    rw [hπ, anchor_at e (P.f p) he ce ci]
    rfl
  refine ⟨(ev.differentiableAt.comp z hd).congr_of_eventuallyEq heq,?_⟩
  intro a
  rw [heq.fderiv_eq,fderiv_comp z ev.differentiableAt hd,ev.fderiv]
  have deriv := mfderiv_comp z hm hs
  rw [mfderiv_eq_fderiv] at deriv
  have he' : fderiv ℝ (m ∘ slice Q t) z a =
      mvfderiv IR m p (back Q hz a).val := by
    have e₁ := DFunLike.congr_fun deriv a
    exact e₁.trans (congrArg (mvfderiv IR m p) (slice_back Q hz a))
  rw [ContinuousLinearMap.comp_apply,he',generatorCoeff_eq C hC i θ θbar hz,
    intrinsic_ev c,map_smul,smul_eq_mul,omega_eq Q g hz]
  erw [back_frame]
  change 2 * mvfderiv IR m p (back Q hz a).val b = 2 * _
  refine congrArg (fun r : ℝ => 2 * r) ((h.vertical (back Q hz a) b).trans ?_)
  have rep (r : P.T10 p) : Graphs.realVertical P p r = realRepresentative p r := by
    apply Subtype.ext
    exact congrArg (fun q : P.T10 p => vr q.val) (graph10_representative p r).symm
  exact congrArg (g.omegaRel.form p (back Q hz a)) (rep _)

include par ind sm cl in
theorem generator_volume (hb : SmoothConjugateField P θbar)
    (hθ : (Graphs.realHiggs P θ).Integrable C.toCover)
    (hU : PreservesAnti P (fun x v => (P.T01 x).mkQ (θbar x (baseBar v)).val))
    {y : B × E} (hy : y ∈ (C.atPoint i).e.target) (v : B) :
    PreservesVolume (logGram g Q) (generatorCoeff C hC i θ θbar v) y := by
  have reg := fun {z : B × E} (hz : z ∈ (C.atPoint i).e.target) =>
    generatorCoeff_regular_of_integrable C hC i θ θbar hb hθ hU hz v
  refine ⟨(reg hy).1,?_,?_⟩
  · exact ((C.atPoint i).e.open_target.eventually_mem hy).mono fun z hz => (reg hz).2
  filter_upwards [(C.atPoint i).e.open_target.eventually_mem hy] with z hz
  exact moment_rate Q g ind sm cl _ (generatorMoment C hC i c v) z hz
    (reg hz).1 (reg hz).2 (fun t ht => generator_moment C hC i c par ht v)

end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
