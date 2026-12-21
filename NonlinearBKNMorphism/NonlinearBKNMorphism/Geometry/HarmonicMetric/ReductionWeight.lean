import NonlinearBKNMorphism.Geometry.HarmonicMetric.ReductionJacobian

/-!
# Weight formula on the reduced locus

In any principal chart the log density differs from the model log density
by the logarithmic Jacobian. This identity on the reduction alone controls
the vertical and mixed curvature.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Principal

open Filter Set Subfibrations NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open NzLean.RelativelyKahlerFibrations.Lemma426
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

open TopologicalSpace
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner Coupling.Global
open HarmonicMetric HarmonicMetric.VerticalDet MetricChart
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxSynthPendingDepth 12

variable {S H P : ComplexManifold.{0}} [Group H.carrier]
  {J K R W : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace R] [ChartedSpace W R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  {E X Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [MulAction H.carrier Y]
  [TopologicalSpace X] [ChartedSpace (S.model × E) X]
  [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℝ,S.model × E) ∞ X]
  [IsManifold 𝓘(ℂ,S.model × E) 1 X]
  [T2Space Y] [SecondCountableTopology Y] [IsManifold 𝓘(ℝ,E) ∞ Y] [IsManifold 𝓘(ℂ,E) 1 Y]
  (Q : AssociatedQuotient π E (S.model × E) Y X)
  (i : WeakReduction π J K W R)
  {F : ComplexFiberBundleOver S.model E X S.carrier Y}
  (base : Q.f = F.f) {d : QuotientDbar F}
  (C : BaseCover (dolbeaultJ F d)) (hC : C.toCover.Smooth) (hd : RealizesDbar F d)
  (g : FiberwiseKahlerMetric F)

local notation "B" => S.model
local notation "T" => P.model
local notation "G" => H.model
local notation "A" => S.model × E


variable {Ω : TwoForm E Y} (hΩ : Isometric Q i base g Ω)
  (hp : ∀ (y : Y) (v : E), v ≠ 0 → 0 < val Ω y ![v,Complex.I • v])
  (w : Y → ℝ) (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ,S.model × E) 𝓘(ℝ,ℝ) ∞ f)
  (he : ∀ (r : R) (y : Y), f (Q.q (i.inc r,y)) = w y)
  (j : X) (p : P.carrier) (y : Y)


/-- The model log weight of a metric on det TY, expressed relative to
the volume metric of the Kähler form. -/
def modelLog (Ω : TwoForm E Y) (z : E) : ℝ :=
  Real.log (DetMetric.weight (fun a b =>
    ⟨modelOmega y Ω z a (Complex.I • b),modelOmega y Ω z a b⟩)) +
    w ((chartAt E y).symm z)

omit [IsManifold 𝓘(ℂ,E) 1 Y] in
include hΩ he in
theorem weight_identity (u : P.model × E) (hu : u.1 ∈ reducedLocus i p)
    (hz : u.2 ∈ (chartAt E y).target)
    (hx : plot Q p y u ∈ (C.atPoint j).e.source)
    (hc : DifferentiableAt ℂ ((C.atPoint j).e ∘ plot Q p y) u)
    (hne : det Q C j p y u ≠ 0) :
    (adjustedAtlas C hC hd g f hf).logWeight j (plot Q p y u) =
      modelLog w y Ω u.2 - Real.log (‖det Q C j p y u‖ ^ 2) := by
  obtain ⟨r,hr⟩ := hu
  let m := matrix Q C j p y u
  have hi : Function.Injective m := LinearMap.ker_eq_bot.mp
    (Classical.byContradiction fun h => hne (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h))
  let c := C.product hC j
  let H := hermitian c g ((C.atPoint j).e.map_source hx)
  have h := RicciGenerator.log_weight H hi
  have e (a b : E) : H.form (m a) (m b) =
      ⟨modelOmega y Ω u.2 a (Complex.I • b),modelOmega y Ω u.2 a b⟩ := by
    have h₁ := matrix_omega Q i base C hC g j p y hz hc hΩ hr.symm hx
    refine Complex.ext ?_ (h₁ a b)
    change omega c g ((C.atPoint j).e (plot Q p y u)) (m a) (Complex.I • m b) = _
    rw [← map_smul]
    exact h₁ a (Complex.I • b)
  have hf' : f (plot Q p y u) = w ((chartAt E y).symm u.2) := by
    rw [plot,← hr,he]
  simp_rw [e] at h
  change Real.log (density C hC j g (plot Q p y u) * Real.exp (f (plot Q p y u))) = _
  rw [Real.log_mul (density_pos C hC j g hx).ne' (Real.exp_pos _).ne',Real.log_exp,hf',
    modelLog, h]
  change Real.log (density C hC j g (plot Q p y u)) + _ =
    Real.log (density C hC j g (plot Q p y u)) + Real.log (‖det Q C j p y u‖ ^ 2) + _ - _
  ring

include hp hΩ he in
theorem weight_germ (r : R) (hj : Q.q (i.inc r,y) ∈ (C.atPoint j).e.source) :
    ∀ᶠ u in 𝓝 (chartAt T (i.inc r) (i.inc r),chartAt E y y),
      u.1 ∈ reducedLocus i (i.inc r) →
        (adjustedAtlas C hC hd g f hf).logWeight j (plot Q (i.inc r) y u) =
          modelLog w y Ω u.2 - Real.log (‖det Q C j (i.inc r) y u‖ ^ 2) := by
  let p := i.inc r
  let t := (chartAt T p p,chartAt E y y)
  have hz : t.2 ∈ (chartAt E y).target := (chartAt E y).map_source (mem_chart_source E y)
  have hx : plot Q p y t ∈ (C.atPoint j).e.source := by
    rwa [show plot Q p y t = _ from plot_center Q p y]
  have hc := coordinates Q C hd j p y hj
  have hs := det_smooth Q C hd j p y hj
  have hn := det_nonzero Q i base C hC hd g j y hΩ hp r hj
  filter_upwards [(continuousAt_snd (p := t)).eventually
    ((chartAt E y).open_target.eventually_mem hz),
    (plot_smooth Q p y).continuousAt.eventually ((C.atPoint j).e.open_source.eventually_mem hx),
    (hc.of_le (m := 1) (by simp)).eventually (by simp),
    hs.continuousAt.eventually_ne hn] with u hz' hx' hc' hn'
  exact fun hu => weight_identity Q i base C hC hd g hΩ w f hf he j p y u hu hz' hx'
    (hc'.differentiableAt (by simp)) hn'

end NonlinearBKNMorphism.Polarized.Principal
