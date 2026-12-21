import NonlinearBKNMorphism.Geometry.Correspondence.RicciReturn
import NonlinearBKNMorphism.Geometry.Correspondence.EinsteinAction

/-!
# Positive metrics on the anticanonical bundle

A smooth real function records the logarithm of the quotient of the
new density by the volume of the Kähler metric. The equation below
identifies the curvature of the new density with the Kähler form up to
a positive constant. The case of zero correction is the Einstein equation.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover.RicciVolume

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open ProjectiveMonodromy RicciGenerator HarmonicMetric.DetMetric Coupling.Global Subfibrations
open Filter
open scoped Manifold ContDiff Topology
open private back_center from NonlinearBKNMorphism.Geometry.Correspondence.MomentChart

universe u
attribute [local instance] structureAction tensorAction realModel realTower realManifold
set_option maxHeartbeats 900000

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
  (g : SuspendedMetric.Tensor L.Y) (m : SuspendedMetric.Kahler L.Y g)
  (w : L.Y.carrier → ℝ)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (b : E ≃ₗ[ℂ] L.Y.model)

local notation "Y" => L.Y.carrier
local notation "V" => L.Y.model
local notation "J" => 𝓘(ℂ,V)
local notation "R" => 𝓘(ℝ,V)

def PositiveDensity (l : ℝ) : Prop :=
  ∀ (φ : V → Y) (z : V), (∀ᶠ r in 𝓝 z, MDifferentiableAt J J φ r) →
    Function.Injective (D V V φ z) →
    ∀ a c : V, -(4 * Real.pi)⁻¹ * levi
      (fun x => Real.log (weight (fun u v => g.eval (φ x,
        D V V φ x (b u),D V V φ x (b v)))) + w (φ x)) z ![a,c] =
          l * (g.eval (φ z,D V V φ z a,D V V φ z c)).im

@[simp] theorem zero_iff (l : ℝ) :
    PositiveDensity L g 0 b l ↔ EinsteinFrame L g b l := by
  simp only [PositiveDensity,EinsteinFrame,Pi.zero_apply,add_zero]

def density := logVolume L g b + w

variable (hw : ContMDiff 𝓘(ℝ,L.Y.model) 𝓘(ℝ,ℝ) ∞ w)

include m in
theorem density_chart (p : Y) {x : L.Y.model} (hx : x ∈ (chartAt L.Y.model p).target) :
    let e := chartAt V p
    localDensity L (density L g w b) p x =
      Real.log (weight (fun a c => g.eval (e.symm x,
        D V V e.symm x (b a),D V V e.symm x (b c)))) + w (e.symm x) := by
  have h := logVolume_chart L g m b p hx
  unfold density localDensity
  rw [Pi.add_apply,add_right_comm]
  exact congrArg (· + _) h

include m hw in
theorem density_smooth (p : Y) {x : L.Y.model} (hx : x ∈ (chartAt L.Y.model p).target) :
    ContDiffAt ℝ ∞ (localDensity L (density L g w b) p) x := by
  let e := chartAt V p
  have hc : ContMDiffAt R R ∞ e.symm x :=
    (contMDiffOn_chart_symm (I := R) (n := ∞) (x := p)).contMDiffAt (e.open_target.mem_nhds hx)
  have hw' : ContDiffAt ℝ ∞ (w ∘ e.symm) x :=
    contMDiffAt_iff_contDiffAt.mp ((hw _).comp x hc)
  apply ((localDensity_smooth L g m b p hx).add hw').congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun z =>
    add_right_comm (logVolume L g b (e.symm z)) (w (e.symm z)) (logJac (frame L p z))

variable (v : L.G.Lie)
    (hr : ∀ (t : ℝ) (y : L.Y.carrier), ratio L v (density L g w b) (t : ℂ) y = 0)
local notation "U" => potential L v (density L g w b)

include m hw hr

theorem potential_smooth : ContMDiff R 𝓘(ℝ,ℝ) ∞ U := by
  intro y
  let e := chartAt V y
  have hy : y ∈ e.source := mem_chart_source V y
  have hs : ContDiffAt ℝ ∞ (U ∘ e.symm) (e y) :=
    (potential_chart L v (density L g w b) y (e.map_source hy)
      (fun _ hx => density_smooth L g m w b hw y hx) hr).1
  have ht : ContMDiffAt R 𝓘(ℝ,ℝ) ∞ (U ∘ e.symm) (e y) := contMDiffAt_iff_contDiffAt.mpr hs
  have hc : ContMDiffAt R R ∞ e y :=
    (contMDiffOn_chart (I := R) (n := ∞) (x := y)).contMDiffAt (e.open_source.mem_nhds hy)
  apply (ht.comp y hc).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hy] with p hp using congrArg U (e.left_inv hp).symm

theorem potential_density_equation {l : ℝ} (ke : PositiveDensity L g w b l) (y : Y) (u : V) :
    -(4 * Real.pi)⁻¹ * D V ℝ U y u =
      l * (g.eval (y,field L v y (chartAt V y y),u)).im := by
  let e := chartAt V y
  have hy : y ∈ e.source := mem_chart_source V y
  have hx := e.map_source hy
  have he (a : V) : D V V e.symm (e y) a = a := back_center L y a
  have hc := (mdifferentiable_chart (I := R) y).symm.mdifferentiableAt hx
  have hd := mfderiv_comp (e y) ((potential_smooth L g m w b hw v hr).mdifferentiable (by simp) _) hc
  rw [mfderiv_eq_fderiv] at hd
  have de : fderiv ℝ (U ∘ e.symm) (e y) u = D V ℝ U y u := by
    refine (DFunLike.congr_fun hd u).trans ?_
    change D V ℝ U (e.symm (e y)) (D V V e.symm (e y) u) = _
    rw [he,e.left_inv hy]
  have hm : ∀ᶠ z in 𝓝 (e y), MDifferentiableAt J J e.symm z := by
    filter_upwards [e.open_target.mem_nhds hx] with z hz
      using (mdifferentiable_chart (I := J) y).symm.mdifferentiableAt hz
  have hi : Function.Injective (D V V e.symm (e y)) := by
    intro a c h
    rwa [he,he] at h
  have hq := ke e.symm (e y) hm hi (field L v y (e y)) u
  rw [he,he,e.left_inv hy] at hq
  have hgerm : localDensity L (density L g w b) y =ᶠ[𝓝 (e y)] fun x =>
      Real.log (weight (fun a c => g.eval (e.symm x,
        D V V e.symm x (b a),D V V e.symm x (b c)))) + w (e.symm x) := by
    filter_upwards [e.open_target.mem_nhds hx] with z hz using density_chart L g m w b y hz
  have ht := (potential_chart L v (density L g w b) y hx
    (fun _ hz => density_smooth L g m w b hw y hz) hr).2 u
  rw [← de,ht,levi_congr hgerm]
  exact hq

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.RicciVolume
