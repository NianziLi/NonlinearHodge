import NonlinearBKNMorphism.Geometry.HarmonicMetric.SectionDeterminant
import Batteries.Tactic.OpenPrivate

/-!
# The relative determinant on a section in adapted charts

The total space keeps its original smooth atlas.  The adapted atlas for
the chosen Dolbeault operator is used only for the vertical frames.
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

local notation "IB" => 𝓘(ℝ,B)

open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Bochner Graphs.Hamiltonian
open NonlinearBKNMorphism.Vanishing Coupling Coupling.Global MeasureTheory

open VerticalDet

local instance chartDetRealBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
local instance chartDetRealDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
local instance chartDetComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

namespace VerticalDet

open Graphs Graphs.ComplexCoordinates Subfibrations
open private smooth_det transition_smooth from
  NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalJacobian

variable {D : QuotientDbar P} {θ : AlmostHiggsField P}
    (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)
    (k : FiberwiseKahlerMetric P)
    (u : SmoothSection B E P.f) (hu : IsHiggsSection P u D θ)

omit [FiniteDimensional ℂ E] in
include hu in
/-- A Higgs section is holomorphic into each adapted chart for its operator. -/
theorem section_in_chart (i : X) {s : S} (hi : u.map s ∈ (C.atPoint i).e.source) :
    MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B × E) ((C.atPoint i).e ∘ u.map) s := by
  let b : ComplexCoordinates.Chart (fun _ : S => (ContinuousLinearMap.lsmul ℝ ℂ (E := B) Complex.I).toLinearMap) B :=
    { e := chartAt B s
      forward := fun _ hz => contMDiffOn_chart.contMDiffAt
        ((chartAt B s).open_source.mem_nhds hz)
      inverse := fun _ hz => contMDiffOn_chart_symm.contMDiffAt
        ((chartAt B s).open_target.mem_nhds hz)
      cr := fun _ hz v => complexJ_mfderiv
        ((mdifferentiable_chart (I := 𝓘(ℂ,B)) s).mdifferentiableAt hz)
        ((mdifferentiable_chart (I := IB) s).mdifferentiableAt hz) v }
  have hs : s ∈ b.e.source := mem_chart_source _ _
  have hi' : u.map (b.e.symm (b.e s)) ∈ (C.atPoint i).e.source := by
    rw [b.e.left_inv hs]
    exact hi
  have dc := (dbar_zero_iff_commutes P u D).mp ((isHiggsSection_iff P u D θ).mp hu).1
  have hc := b.holomorphic (C.atPoint i) (f := u.map) (b.e.map_source hs) hi'
    ((u.smooth _).mdifferentiableAt (by simp)) (dc _)
  exact ⟨(((C.atPoint i).e.continuousAt hi).comp (u.smooth s).continuousAt).continuousWithinAt,
    hc.differentiableWithinAt⟩

include hu in
private theorem section_jacobian (i j : X) {s : S}
    (hi : u.map s ∈ (C.atPoint i).e.source) (hj : u.map s ∈ (C.atPoint j).e.source) :
    MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,ℂ) (jacobian C i j ∘ u.map) s := by
  let y := (C.atPoint j).e (u.map s)
  have hx : (C.atPoint j).e.symm y ∈ (C.atPoint i).e.source := by
    unfold y
    rw [(C.atPoint j).e.left_inv hj]
    exact hi
  have hf := transition_smooth C i j ((C.atPoint j).e.map_source hj) hx
  have hh : ContDiffAt ℂ ∞ (fun p => LinearMap.det (change C i j p).toLinearMap) y := by
    apply smooth_det
    intro b
    exact ((hf.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := ((0:B),b)))).snd
  have h := (mdifferentiableAt_iff_differentiableAt.mpr
      (hh.differentiableAt (by simp))).comp s (section_in_chart C u hu j hj)
  exact h

include hu in
private theorem section_regular (i j : X) {s : S}
    (hi : u.map s ∈ (C.atPoint i).e.source) (hj : u.map s ∈ (C.atPoint j).e.source) :
    Bochner.Line.Regular (B := B) (jacobian C i j ∘ u.map) s := by
  have dc := section_jacobian C u hu i j hi hj
  have ho := ((C.atPoint i).e.open_source.inter (C.atPoint j).e.open_source).preimage
    u.smooth.continuous
  have hs := holomorphic_smoothOn ho (g := jacobian C i j ∘ u.map)
    (fun _ hp => (section_jacobian C u hu i j hp.1 hp.2).mdifferentiableWithinAt)
  have hr := smoothAt_of_complex (hs.contMDiffAt (ho.mem_nhds (x := s) ⟨hi,hj⟩))
  exact ⟨hr,fun v => complexJ_mfderiv dc (hr.mdifferentiableAt (by simp)) v⟩

/-- The determinant of the vertical tangent along a Higgs section. -/
def adaptedDet : Bochner.Line.Atlas B S where
  U s := u.map ⁻¹' (C.atPoint (u.map s)).e.source
  opened s := (C.atPoint (u.map s)).e.open_source.preimage u.smooth.continuous
  center _ := C.mem _
  g s t := jacobian C (u.map s) (u.map t) ∘ u.map
  reg _ _ _ := section_regular C u hu _ _
  diag _ _ := diagonal C hC _
  cocycle _ _ _ _ := cocycle C hC _ _ _
  h s := density C hC (u.map s) k ∘ u.map
  pos _ _ := density_pos C hC _ k
  smooth _ p hp := (density_smooth C hC _ k hp).comp p (u.smooth p)
  metric _ _ _ := density_change C hC _ _ k

local notation "L" => adaptedDet C hC k u hu

theorem adapted_transition (s t p : S)
    (hs : u.map p ∈ (C.atPoint (u.map s)).e.source)
    (ht : u.map p ∈ (C.atPoint (u.map t)).e.source) :
    (L).g s t p = LinearMap.det
      ((((C.product hC (u.map t)).frame ht).symm.trans
        ((C.product hC (u.map s)).frame hs)).toLinearMap) := by
  change jacobian C (u.map s) (u.map t) (u.map p) = _
  rw [jacobian,change_eq C hC _ _ hs ht]

/-- The real Chern form in the atlas adapted to the operator. -/
def chartRicci : Subfibrations.TwoForm (B × E) X := fun x =>
  -(4 * Real.pi)⁻¹ • (levi (logGram k (C.product hC x)) ((C.atPoint x).e x)).compContinuousLinearMap
    (realD (B × E) (B × E) (C.atPoint x).e x)

theorem chartRicci_apply (x : X) (v w : B × E) :
    chartRicci C hC k x ![v,w] = -(4 * Real.pi)⁻¹ *
      levi (logGram k (C.product hC x)) ((C.atPoint x).e x)
        ![realD (B × E) (B × E) (C.atPoint x).e x v,
          realD (B × E) (B × E) (C.atPoint x).e x w] := by
  change -(4 * Real.pi)⁻¹ * levi (logGram k (C.product hC x)) ((C.atPoint x).e x)
    (fun r => realD (B × E) (B × E) (C.atPoint x).e x (![v,w] r)) = _
  congr 2
  funext r
  fin_cases r <;> rfl

/-- The actual Chern form of the section determinant is obtained by pulling
back the adapted curvature, regardless of the original smooth charts on X. -/
theorem adapted_chern : (L).c₁ = pullTwo B u.map (chartRicci C hC k) := by
  let _ := complexAtlasSmooth B S
  funext s
  let i := u.map s
  let c := C.atPoint i
  have hi : i ∈ c.e.source := C.mem _
  have ho := c.e.open_source.preimage u.smooth.continuous
  have hc := holomorphic_smoothOn ho (g := c.e ∘ u.map)
    (fun _ hz => (section_in_chart C u hu i hz).mdifferentiableWithinAt)
  have hr := (hC i).contMDiffAt (c.e.open_source.mem_nhds hi)
  have he : (L).logWeight s =ᶠ[𝓝 s]
      logGram k (C.product hC i) ∘ (c.e ∘ u.map) := Filter.EventuallyEq.rfl
  have hk := logGram_smooth k (C.product hC i) (c.e.map_source hi)
  have h := ddc_local he hk (hc.contMDiffAt (ho.mem_nhds (x := s) hi)) (hr.comp s (u.smooth s))
  change val (L).c₁ s = val (pullTwo B u.map (chartRicci C hC k)) s
  apply two_ext
  intro v w
  rw [val_pull]
  refine ((L).c₁_eq_ddc ((L).center s) v w).trans ?_
  change -(4 * Real.pi)⁻¹ * (show B [⋀^Fin 2]→L[ℝ] ℝ from
    ddc B ((L).logWeight s) s) ![v,w] = _
  rw [h,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change -(4 * Real.pi)⁻¹ * levi (logGram k (C.product hC i)) (c.e (u.map s))
    (fun r => realD B (B × E) (c.e ∘ u.map) s (![v,w] r)) =
      chartRicci C hC k (u.map s) ![realD B (B × E) u.map s v,realD B (B × E) u.map s w]
  rw [chartRicci_apply,realD_comp s (hr.mdifferentiableAt (by simp))
    ((u.smooth s).mdifferentiableAt (by simp))]
  congr 2
  funext r
  fin_cases r <;> rfl

open private horizontal_rate from
  NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernHorizontal

variable (H : RealConnection B E P.f) (A : AlmostConnection P)
  (ha : InducesPartial P H A) (hd : InducesDbar P H D)
  (hA : RelativeLift A) (hp : PreservesFiberForm k H)

theorem chartRicci_vertical {l : ℝ} (h : Einstein C hC k l)
    (x : X) (a b : verticalSpace B E P.f x) :
    chartRicci C hC k x ![a.val,b.val] = l * k.omegaRel.form x a b := by
  have hx := C.mem x
  have hv (w : verticalSpace B E P.f x) :=
    total_vertical C hC x hx (graph10 P x w)
  simp_rw [realRepresentative_graph10] at hv
  refine (chartRicci_apply C hC k x a.val b.val).trans ?_
  rw [hv a,hv b]
  refine (ricci_slice k (C.product hC x) ((C.atPoint x).e.map_source hx) _ _).symm.trans ?_
  rw [h x _ ((C.atPoint x).e.map_source hx)]
  have eq := omega_frame k (C.product hC x) hx (graph10 P x a) (graph10 P x b)
  rw [realRepresentative_graph10,realRepresentative_graph10] at eq
  exact congrArg (l * ·) eq

include ha hd hA hp in
theorem chartRicci_mixed (x : X) (v : B) (b : verticalSpace B E P.f x) :
    chartRicci C hC k x ![H.lift x v,b.val] = 0 := by
  let c := C.product hC x
  have hx := C.mem x
  have hy := (C.atPoint x).e.map_source hx
  have hv := total_vertical C hC x hx (graph10 P x b)
  rw [realRepresentative_graph10] at hv
  have hm := log_orthogonal c k (horizontal C hC x A)
    (fun _ hz w => (horizontal_regular C hC x A hA hz w).2)
    (fun _ hz => horizontal_I C hC x A hz)
    (horizontal_isometric C hC k H A ha hd hA hp x) hy
    (direction (P := P) x v) (c.frame hx (graph10 P x b))
  refine (chartRicci_apply C hC k x (H.lift x v) b.val).trans ?_
  rw [lift_direction C hC H A ha hd,hv]
  exact mul_eq_zero_of_right _ hm

include ha hd hA hp in
theorem chartRicci_horizontal (x : X) (v w : B) :
    chartRicci C hC k x ![H.lift x v,H.lift x w] =
      -(4 * Real.pi)⁻¹ * curvatureAction C hC k A x v w := by
  have hy := (C.atPoint x).e.map_source (C.mem x)
  have hr := horizontal_regular C hC x A hA hy
  refine (chartRicci_apply C hC k x (H.lift x v) (H.lift x w)).trans ?_
  rw [lift_direction C hC H A ha hd,lift_direction C hC H A ha hd]
  exact congrArg ((-(4 * Real.pi)⁻¹ : ℝ) * ·)
    (levi_curvature (H := horizontal C hC x A) (logGram_smooth k (C.product hC x) hy)
      (fun b => (hr b).1) (fun b => (hr b).2)
      (fun b => ((C.atPoint x).e.open_target.eventually_mem hy).mono
        (horizontal_rate C hC k H A ha hd hA hp x b))
      (direction (P := P) x v) (direction (P := P) x w))

include ha hd hA hp in
theorem chartRicci_induces {l : ℝ} (hl : 0 < l) (h : Einstein C hC k l) :
    Induces k H (fun x => bilinear (val (l⁻¹ • chartRicci C hC k) x)) where
  alternating x a := (val (l⁻¹ • chartRicci C hC k) x).map_eq_zero_of_eq ![a,a]
    (i := 0) (j := 1) rfl (by decide)
  restricts x a b := by
    change l⁻¹ * chartRicci C hC k x ![a.val,b.val] = _
    rw [chartRicci_vertical C hC k h,inv_mul_cancel_left₀ hl.ne']
  orthogonal x v b := by
    change l⁻¹ * chartRicci C hC k x ![H.lift x v,b.val] = 0
    rw [chartRicci_mixed C hC k H A ha hd hA hp,mul_zero]

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

local notation "nB" => Module.finrank ℂ B
local notation "μ" => MetricTensor.volume (baseMetric Ω hΩ) (Module.finBasis ℝ B) nB

theorem adapted_degree (hn : 0 < nB)
    {fr : S → Module.Basis (Fin nB) ℂ B} (hf : Unitary Ω fr) :
    degree μ fr (sectionForm u (fun x => bilinear (val (chartRicci C hC k) x))) =
      twoDegree Ω hΩ (L).c₁ := by
  let ρ := chartRicci C hC k
  rw [adapted_chern, ← section_degree_eq_twoDegree (P := P) u ρ Ω hΩ,
    wedgeDegree_eq_degree hΩ hn]
  unfold degree
  apply integral_congr_ae
  filter_upwards with s
  let T := bilinear (val (pullTwo B u.map ρ) s)
  have ht : T.IsAlt := fun a =>
    (val (pullTwo B u.map ρ) s).map_eq_zero_of_eq ![a,a] (i := 0) (j := 1) rfl (by decide)
  have he : sectionForm u (fun x => bilinear (val ρ x)) s = fun a b => T a b := by
    funext a b
    exact (val_pull u.map ρ s a b).symm
  rw [he,unitary_contraction hΩ hf (unitaryFrame_spec Ω hΩ) s T ht]

end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
