import NonlinearBKNMorphism.Geometry.HarmonicMetric.FiberMoment
import NonlinearBKNMorphism.Geometry.HarmonicMetric.MomentKilling

/-!
# Killing fields from the original comoment and relative holomorphicity

The anti-Higgs field is tested by the bracket criterion on the quotient
bundle. The Hamiltonian identity is obtained by restricting the comoment
equation to an actual fiber. Closedness is used only on this fiber to
turn that identity into preservation of the associated metric.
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

local instance killingDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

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


variable (D)

local instance killingBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S

/-- The bracket test on the conjugate field implies holomorphicity
of its coefficients in every centered chart. -/
theorem conjugate_hol (hb : SmoothConjugateField P θbar)
    (hU : PreservesAnti P (fun x v => (P.T01 x).mkQ (θbar x (baseBar v)).val))
    (ht : t ∈ C.base.target) (v : B) :
    DifferentiableAt ℂ (fiber ((C.data O).U v) t) 0 := by
  let s := C.base.symm t
  have hs : s ∈ C.base.source := C.base.map_target ht
  let a := fun z => Linearization.baseD C.base.symm (C.base z) v
  let L := fun y => (θbar y (baseBar (C.argument v y))).val
  have hL : SmoothComplexAt B E L (u.map s) :=
    hb _ _ (C.argument_smooth hs v)
  have hbr := hU (u.map s) a L hL (Eventually.of_forall fun _ => rfl)
  have d := ((C.smooth_fields hs O hb v).2).differentiableAt (by simp)
  have e : C.product.c (u.map s) = (t,0) :=
    (C.section_coord hs).trans (congrArg (fun b => (b,(0:E))) (C.base.right_inv ht))
  have ed : DifferentiableAt ℝ ((C.data O).U v) (C.product.c (u.map s)) := by
    erw [C.section_coord hs]
    exact d
  have rel := C.product.relative_of_bracket (x := u.map s) (C.source s hs) ed
    (L := L) (by
      filter_upwards [C.total.open_source.eventually_mem (C.source s hs)] with y hy
      erw [C.thetaBar_eq O (C.total.map_source hy), C.argument_eq v (C.total.map_source hy),
        C.total.left_inv hy]
      rfl) hbr
  rw [e] at rel
  exact rel.fiber

/-- Regularity and holomorphicity at the center suffice for the moment
argument. No flow or infinitesimal metric equation is assumed. -/
theorem real_part_regular (hb : SmoothConjugateField P θbar)
    (ht : t ∈ C.base.target) (v : B) :
    ContDiffAt ℝ 1 ((C.data O).realPart t v) 0 := by
  have h := C.smooth_fields (C.base.map_target ht) O hb v
  rw [C.base.right_inv ht] at h
  have d : ContDiffAt ℝ ∞ (fun z : E => (t,z)) 0 := contDiffAt_const.prodMk contDiffAt_id
  exact (((h.1.comp 0 d).sub (h.2.comp 0 d)).const_smul ((2:ℂ)⁻¹)).of_le (by simp)

include ind in
theorem killing_of_moment (par : ∀ x, LocalParallel c x)
    (smooth : Subfibrations.SmoothTwo Ω) (closed : Subfibrations.ClosedTwo Ω)
    (hb : SmoothConjugateField P θbar)
    (hU : PreservesAnti P (fun x v => (P.T01 x).mkQ (θbar x (baseBar v)).val))
    (ht : t ∈ C.base.target)
    (hT : ∀ v, DifferentiableAt ℂ (fiber ((C.data O).T v) t) 0) :
    (C.data O).KillingAt t := by
  have hy : (t,(0:E)) ∈ C.total.target := by
    have h := C.target (C.base.map_target ht)
    rwa [C.base.right_inv ht] at h
  let V := (fun z : E => (t,z)) ⁻¹' C.total.target
  have hV : IsOpen V := C.total.open_target.preimage (continuous_const.prodMk continuous_id)
  have hp : ContMDiffOn IE IX ∞ (C.slice t) V :=
    fun _ h => (C.slice_smooth h).contMDiffWithinAt
  obtain ⟨hw,hc⟩ := regularity_plot smooth hV hp
  have hw' := (hw.contDiffAt (hV.mem_nhds (show (0:E) ∈ V from hy))).of_le
    (show (1 : ℕ∞ω) ≤ ∞ by simp)
  intro v
  have hh : DifferentiableAt ℂ ((C.data O).realPart t v) 0 :=
    ((hT v).sub (C.conjugate_hol A D hb hU ht v)).const_smul ((2:ℂ)⁻¹)
  refine ⟨hh,moment_killing (C.real_part_regular A D hb ht v) hh hw' (hc closed _ hy)
    ?_ (μ := C.moment c t v) ?_⟩
  · filter_upwards [hV.eventually_mem (show (0:E) ∈ V from hy)] with z hz
    exact C.metric_slice A D ind hz
  · filter_upwards [hV.eventually_mem (show (0:E) ∈ V from hy)] with z hz
    exact C.moment_derivative A D c ind par hz v

end Centered
end NonlinearBKNMorphism.HarmonicMetric
