import NonlinearBKNMorphism.Geometry.HarmonicMetric.DensityChern
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernHorizontal

/-!
# Horizontal curvature for an invariant metric on the relative determinant

The correction to the density is constant on horizontal lifts. Thus the
holomorphic divergence formula still holds in the horizontal directions.
Its vertical derivative gives the mixed curvature, and antisymmetrizing
its horizontal derivatives computes the horizontal block.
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
  (hD : RealizesDbar P D)

local notation "IM" => 𝓘(ℂ,B × E)
local notation "IR" => 𝓘(ℝ,B × E)

open Graphs.Hamiltonian Subfibrations Coupling Coupling.Global

variable (g : FiberwiseKahlerMetric P) (H : RealConnection B E P.f)
  (A : AlmostConnection P) (ha : InducesPartial P H A) (hd : InducesDbar P H D)
  (hA : RelativeLift A) (hp : PreservesFiberForm g H)


variable (u : X → ℝ) (hu : ContMDiff 𝓘(ℝ,B × E) 𝓘(ℝ,ℝ) ∞ u)
  (par : ∀ x v, realD (B × E) ℝ u x (H.lift x v) = 0)

include hu in
theorem adjusted_deriv (i : X) {y : B × E} (hy : y ∈ (C.atPoint i).e.target)
    (a : B × E)
    (ha : realD (B × E) ℝ u ((C.atPoint i).e.symm y)
      (realD (B × E) (B × E) (C.atPoint i).e.symm y a) = 0) :
    fderiv ℝ (adjustedLog C hC i g u) y a =
      fderiv ℝ (logGram g (C.product hC i)) y a := by
  let f := (C.atPoint i).e.symm
  have hf : MDifferentiableAt IR IR f y :=
    ((C.product hC i).invAt hy).mdifferentiableAt (by simp)
  have hd := (hu (f y)).mdifferentiableAt (by simp)
  have h₁ : DifferentiableAt ℝ (u ∘ f) y :=
    mdifferentiableAt_iff_differentiableAt.mp (hd.comp y hf)
  have h₂ := realD_comp y hd hf
  rw [realD_model] at h₂
  change fderiv ℝ (logGram g (C.product hC i) + (u ∘ f)) y a = _
  rw [fderiv_add ((logGram_smooth g (C.product hC i) hy).differentiableAt (by simp)) h₁,
    add_apply,h₂,ContinuousLinearMap.comp_apply]
  exact add_eq_left.mpr ha

include ha hd hA hp hu par in
private theorem adjusted_rates (i : X) (v : B) (y : B × E)
    (hy : y ∈ (C.atPoint i).e.target) :
    let F := horizontal C hC i A v
    let K := fderiv ℂ (fun z => F (y.1,z)) y.2
    (fderiv ℝ (adjustedLog C hC i g u) y (v,F y) = -2 * (DetMetric.detD E K).re) ∧
    (fderiv ℝ (adjustedLog C hC i g u) y (Complex.I • (v,F y)) = 2 * (DetMetric.detD E K).im) := by
  let F := horizontal C hC i A
  let c := C.product hC i
  have hreg := horizontal_regular C hC i A hA hy v
  have hr (b : B) : fderiv ℝ (adjustedLog C hC i g u) y (b,F b y) =
      -2 * (DetMetric.detD E (fderiv ℂ (fun z => F b (y.1,z)) y.2)).re := by
    refine (adjusted_deriv C hC g u hu i hy _ ?_).trans
      (log_deriv c g (y := y) hy _ _ (horizontal_isometric C hC g H A ha hd hA hp i y hy b))
    obtain ⟨z,hz⟩ := horizontal_pull C hC i A H ha hd hy b
    rw [hz,par]
  refine ⟨hr v,?_⟩
  have h := hr (Complex.I • v)
  have hi : (fun z => F (Complex.I • v) (y.1,z)) =ᶠ[𝓝 y.2]
      fun z => Complex.I • F v (y.1,z) := by
    have ht : ContinuousAt (fun z => (y.1,z)) y.2 := continuousAt_const.prodMk continuousAt_id
    exact (ht.eventually ((C.atPoint i).e.open_target.eventually_mem hy)).mono
      fun _ hz => horizontal_I C hC i A hz v
  have he := hreg.2.hasFDerivAt.const_smul Complex.I
  have hj : fderiv ℂ (fun z => F (Complex.I • v) (y.1,z)) y.2 =
      Complex.I • fderiv ℂ (fun z => F v (y.1,z)) y.2 :=
    hi.fderiv_eq.trans he.fderiv

  have e : F (Complex.I • v) y = Complex.I • F v y := horizontal_I C hC i A hy v
  rw [hj,e,map_smul (DetMetric.detD E),smul_eq_mul] at h
  refine h.trans ?_
  simp [F]

/-- The real Chern form in the atlas adapted to the operator. -/
def adjustedRicci : Subfibrations.TwoForm (B × E) X := fun x =>
  -(4 * Real.pi)⁻¹ • (levi (adjustedLog C hC x g u) ((C.atPoint x).e x)).compContinuousLinearMap
    (realD (B × E) (B × E) (C.atPoint x).e x)

theorem adjustedRicci_apply (x : X) (v w : B × E) :
    adjustedRicci C hC g u x ![v,w] = -(4 * Real.pi)⁻¹ *
      levi (adjustedLog C hC x g u) ((C.atPoint x).e x)
        ![realD (B × E) (B × E) (C.atPoint x).e x v,
          realD (B × E) (B × E) (C.atPoint x).e x w] := by
  change -(4 * Real.pi)⁻¹ * levi (adjustedLog C hC x g u) ((C.atPoint x).e x)
    (fun r => realD (B × E) (B × E) (C.atPoint x).e x (![v,w] r)) = _
  congr 2
  funext r
  fin_cases r <;> rfl

include hu in
theorem adjustedRicci_vertical {l : ℝ} (h : PositiveDensity C hC g u l)
    (x : X) (a b : verticalSpace B E P.f x) :
    adjustedRicci C hC g u x ![a.val,b.val] = l * g.omegaRel.form x a b := by
  have hx := C.mem x
  have hv (w : verticalSpace B E P.f x) :=
    total_vertical C hC x hx (graph10 P x w)
  simp_rw [realRepresentative_graph10] at hv
  refine (adjustedRicci_apply C hC g u x a.val b.val).trans ?_
  rw [hv a,hv b]
  rw [adjustedLog_vertical C hC x g u hu h ((C.atPoint x).e.map_source hx)]
  have eq := omega_frame g (C.product hC x) hx (graph10 P x a) (graph10 P x b)
  rw [realRepresentative_graph10,realRepresentative_graph10] at eq
  exact congrArg (l * ·) eq



include ha hd hA hp hu par in
theorem adjusted_orthogonal (x : X) (v : B) (b : verticalSpace B E P.f x) :
    adjustedRicci C hC g u x ![H.lift x v,b.val] = 0 := by
  let c := C.product hC x
  have hx := C.mem x
  have hy := (C.atPoint x).e.map_source hx
  let y := (C.atPoint x).e x
  let a := direction (P := P) x v
  let F := horizontal C hC x A
  have h₂ := total_vertical C hC x hx (graph10 P x b)
  rw [realRepresentative_graph10] at h₂
  refine (adjustedRicci_apply C hC g u x (H.lift x v) b.val).trans ?_
  rw [lift_direction C hC H A ha hd,h₂]
  refine mul_eq_zero_of_right _ ?_
  let _ := FiniteDimensional.completeSpace ℂ E
  let U := {z : E | (y.1,z) ∈ c.c.target}
  have ho : IsOpen U := c.c.open_target.preimage (continuous_const.prodMk continuous_id)
  have hy' : y.2 ∈ U := hy
  let f := fun z => F a (y.1,z)
  let K := fderiv ℂ f
  let q := fun z => (-2 : ℂ) * DetMetric.detD E (K z)
  have hF : DifferentiableOn ℂ f U :=
    fun z hz => (horizontal_regular C hC x A hA (y := (y.1,z)) hz a).2.differentiableWithinAt
  have hK := ((MultiComplexRegularity.differentiableOn_contDiffOn_complex ho hF).contDiffAt
    (ho.mem_nhds hy')).fderiv_right (m := ∞) (by simp)
  have hq : DifferentiableAt ℂ q y.2 := (differentiableAt_const _).mul
    ((DetMetric.detD E).differentiableAt.comp _ (hK.differentiableAt (by simp)))
  have dx : DifferentiableAt ℂ (fun z => (a,f z)) y.2 :=
    (differentiableAt_const _).prodMk (horizontal_regular C hC x A hA hy a).2
  refine mixed_levi_zero (adjustedLog_smooth C hC x g u hu hy) dx hq ?_ ?_ _
  · filter_upwards [ho.mem_nhds hy'] with z hz
    have h := (adjusted_rates C hC g H A ha hd hA hp u hu par x a (y.1,z) hz).1
    exact h.trans (by simp [q,K,f,F])
  · filter_upwards [ho.mem_nhds hy'] with z hz
    have h := (adjusted_rates C hC g H A ha hd hA hp u hu par x a (y.1,z) hz).2
    exact h.trans (by simp [q,K,f,F])

def adjustedAction (x : X) (v w : B) : ℝ :=
  determinantAction (adjustedLog C hC x g u)
    (curvature (horizontal C hC x A) (direction (P := P) x v) (direction (P := P) x w))
    ((C.atPoint x).e x)

include ha hd hA hp hu par in
theorem adjusted_horizontal (x : X) (v w : B) :
    adjustedRicci C hC g u x ![H.lift x v,H.lift x w] =
      -(4 * Real.pi)⁻¹ * adjustedAction C hC g A u x v w := by
  have hx := C.mem x
  have hy := (C.atPoint x).e.map_source hx
  have hr := horizontal_regular C hC x A hA hy
  refine (adjustedRicci_apply C hC g u x (H.lift x v) (H.lift x w)).trans ?_
  rw [lift_direction C hC H A ha hd,lift_direction C hC H A ha hd]
  refine congrArg ((-(4 * Real.pi)⁻¹ : ℝ) * ·)
    (levi_curvature (H := horizontal C hC x A) (adjustedLog_smooth C hC x g u hu hy)
      (fun b => (hr b).1) (fun b => (hr b).2) ?_
      (direction (P := P) x v) (direction (P := P) x w))
  intro b
  filter_upwards [(C.atPoint x).e.open_target.eventually_mem hy] with y h
  have reg := horizontal_regular C hC x A hA h b
  rw [divergence_read (reg.1.differentiableAt (by simp)) reg.2]
  exact (adjusted_rates C hC g H A ha hd hA hp u hu par x b y h).2

include ha hd hA hp hu par in
theorem adjustedRicci_induces {l : ℝ} (hl : 0 < l) (h : PositiveDensity C hC g u l) :
    Induces g H (fun x => bilinear (val (l⁻¹ • adjustedRicci C hC g u) x)) where
  alternating x a := (val (l⁻¹ • adjustedRicci C hC g u) x).map_eq_zero_of_eq ![a,a]
    (i := 0) (j := 1) rfl (by decide)
  restricts x a b := by
    change l⁻¹ * adjustedRicci C hC g u x ![a.val,b.val] = _
    rw [adjustedRicci_vertical C hC g u hu h,inv_mul_cancel_left₀ hl.ne']
  orthogonal x v b := by
    change l⁻¹ * adjustedRicci C hC g u x ![H.lift x v,b.val] = 0
    rw [adjusted_orthogonal C hC g H A ha hd hA hp u hu par,mul_zero]

variable [IsManifold 𝓘(ℂ,B × E) 1 X]

/-- In an atlas already adapted to the complex structure on the total
space, the coordinate formula agrees with the genuine Chern form. -/
theorem adjustedRicci_eq :
    adjustedRicci C hC g u = (adjustedAtlas C hC hD g u hu).c₁ := by
  funext x
  apply Coupling.Global.two_ext (A := B × E)
  intro a b
  exact (adjustedRicci_apply C hC g u x a b).trans
    (adjusted_chart C hC hD x g u hu (C.mem x) a b).symm

end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
