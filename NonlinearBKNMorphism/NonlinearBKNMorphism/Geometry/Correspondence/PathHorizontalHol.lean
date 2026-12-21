import NonlinearBKNMorphism.Geometry.Correspondence.PathEquivariant
import NonlinearBKNMorphism.Geometry.Correspondence.PathParallel
import NonlinearBKNMorphism.Geometry.Correspondence.ParameterHolomorphic
import NonlinearBKNMorphism.Geometry.Correspondence.PathSplitting
import NonlinearBKNMorphism.Geometry.Correspondence.PathComoment

/-!
# Vertical holomorphicity of the lifted fields

Every point of an axis slice uses the same reduced frame. A field
in the comoment domain therefore has holomorphic coefficients
throughout the slice. The displacement formula then supplies this
property for the reduced connection as well.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u z
attribute [local instance] structureAction tensorAction realModel realTower realManifold

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
    (form : SuspendedMetric.Tensor L.Y)
    (H : PathCover K → L.G.Points ⧸ stabilizer L form)

local notation "G" => ReductiveGroup.Points (ReductiveOfKahlerType.G L)
local notation "K₀" => stabilizer L form
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "S" => ComplexManifold.carrier (KahlerBase.S K)
local notation "X" => CoverAtlas.Space (atlas K) L
local notation "A" => B × V
local notation "bundleP" => CoverAtlas.bundle (atlas K) L (surjective K)
local notation "dev" => development K L

@[instance_reducible] private def holQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance holMomentAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  holQuotient _

set_option maxHeartbeats 1200000

open Filter Global Hamiltonian GeometricData Sections

variable [Nonempty L.Y.carrier]

open ConnectionFields

namespace Axes

omit [Nonempty L.Y.carrier]

def slicePath (x : X) (b : B) : PathCover K :=
  (atlas K).branch (path L x) ((baseChart L x).symm (origin L x + b))

def sliceFiber (i : Y) (z : V) : Y :=
  (chartAt V i).symm (chartAt V i i + radius L i • z)

theorem param_slice (x : X) (i : Y) (b : B) (z : V) :
    param L x i (b,z) = (atlas K).point L (slicePath L x b) (sliceFiber L i z) := rfl

theorem slice_holomorphic (x : X) (i : Y) {t : A} (ht : t ∈ domain L x) :
    MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,V) (sliceFiber L i) t.2 := by
  have h : chartAt V i i + radius L i • t.2 ∈ (chartAt V i).target :=
    (in_domain L x i ht).2.1.2
  have g : DifferentiableAt ℂ (fun z => chartAt V i i + radius L i • z) t.2 :=
    (differentiableAt_id.const_smul _).const_add _
  exact ((mdifferentiable_chart (I := 𝓘(ℂ,V)) i).symm.mdifferentiableAt h).comp t.2
    g.mdifferentiableAt

theorem inverse_holomorphic (x : X) (i : Y) {z : X} (hz : z ∈ (param L x i).target) :
    MDifferentiableAt 𝓘(ℂ,A) 𝓘(ℂ,A) (param L x i).symm z := by
  have hn : ContMDiffAt 𝓘(ℂ,A) 𝓘(ℂ,A) ∞ (natural L x i) z :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      ((atlas K).localChart_mem L _ _ _)) hz.1
  have ha : ContMDiffAt 𝓘(ℂ,A) 𝓘(ℂ,A) ∞ (translation L x i).symm (natural L x i z) :=
    (backward _ _ _ (radius_ne L i)).contMDiff.contMDiffAt
  exact (ha.comp z hn).mdifferentiableAt (by simp)

def sliceFrame (x : X) (b : B) : FrameAt L form H (endpoint (slicePath L x b)) :=
  let h := MulAction.ofQuotientStabilizer_mem_orbit G form (H (slicePath L x b))
  ⟨slicePath L x b,rfl,h.choose,h.choose_spec⟩

theorem eval_slice (x : X) (i : Y) (b : B) (z : V) :
    (sliceFrame L form H x b).eval ((sliceFrame L form H x b).g⁻¹ • sliceFiber L i z) =
      param L x i (b,z) := by
  rw [FrameAt.eval,smul_inv_smul]
  rfl

end Axes

namespace ReductionData

variable {L form H} {eqv : ∀ γ : K.PiOne, ∀ p : PathCover K, H (γ • p) = L.ρ γ • H p}
    {Z : Type z} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace (stabilizer L form)] [ChartedSpace Z (stabilizer L form)]
    [IsTopologicalGroup (stabilizer L form)] [CompactSpace (stabilizer L form)]
    [MeasurableSpace (stabilizer L form)] [BorelSpace (stabilizer L form)]
    [ContinuousSMul (stabilizer L form) L.Y.carrier] [FiniteDimensional ℝ Z]
    (R : ReductionData L form H eqv (Z := Z))

variable (h : SuspendedMetric.Kahler L.Y form)

    [LieGroup 𝓘(ℝ,Z) ∞ (stabilizer L form)]
    [ContMDiffSMul 𝓘(ℝ,Z) 𝓘(ℝ,L.Y.model) ∞ (stabilizer L form) L.Y.carrier]

open Axes
set_option maxHeartbeats 1200000

include h in
theorem coefficients_holomorphic (x : X) (i : Y) {t : A} (ht : t ∈ domain L x)
    (W : (x : X) → TangentSpace 𝓘(ℝ,A) x)
    (hw : FiberComoment.along (bundleP).f W (endpoint (slicePath L x t.1)) ∈
      R.moment.space (endpoint (slicePath L x t.1))) :
    DifferentiableAt ℂ (fun z => D A A (param L x i).symm (param L x i (t.1,z))
      (W (param L x i (t.1,z)))) t.2 := by
  let fr := sliceFrame L form H x t.1
  let e := param L x i
  let u : V → Y := fun z => fr.g⁻¹ • sliceFiber L i z
  let g : Y → A := e.symm ∘ fr.eval
  obtain ⟨a,ha⟩ := (R.along_iff h fr W).mp hw
  have hx (z : V) : fr.eval (u z) = e (t.1,z) := eval_slice L form H x i t.1 z
  have hy : fr.eval (u t.2) ∈ e.target := by
    rw [hx]
    exact e.map_source (in_domain L x i ht)
  have hu : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,V) u t.2 :=
    (actionHol L fr.g⁻¹ _).comp _ (slice_holomorphic L x i ht)
  have hs : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,A) ∞ g (u t.2) :=
    ((smooth_inv L x i).contMDiffAt (e.open_target.mem_nhds hy)).comp _ (fr.smooth _)
  have hg : ∀ᶠ y in 𝓝 (u t.2), MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,A) g y := by
    filter_upwards [(fr.smooth _).continuousAt.eventually (e.open_target.eventually_mem hy)] with y hy'
    exact (inverse_holomorphic L x i hy').comp y (fr.holomorphic y)
  have hh := fundamental_holomorphic (K := K₀) (E := V)
    (fun k => actionHol L k.val) hs hg a
  apply (mdifferentiableAt_iff_differentiableAt.mp (hh.comp t.2 hu)).congr_of_eventuallyEq
  have hc : ContinuousAt (fun z => (t.1,z)) t.2 := continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [hc.eventually ((domain L x).isOpen.eventually_mem ht)] with z hz
  have ht' : fr.eval (u z) ∈ e.target := by
    rw [hx]
    exact e.map_source (in_domain L x i hz)
  have hd := mfderiv_comp (u z) (f := fr.eval)
    (((smooth_inv L x i).contMDiffAt (e.open_target.mem_nhds ht')).mdifferentiableAt (by simp))
    ((fr.smooth (u z)).mdifferentiableAt (by simp))
  change D A A e.symm (e (t.1,z)) (W (e (t.1,z))) =
    D V A g (u z) (fundamental K₀ Z V (u z) a)
  rw [← hx]
  exact (congrArg (D A A e.symm (fr.eval (u z))) ((ha (u z)).trans (fr.deriv_val _ _))).trans
    (DFunLike.congr_fun hd.symm _)

variable (A₀ : Sections.RealConnection K.S.model L.Y.model (monodromyBundle L).f)

include h in
theorem horizontal_holomorphic
    (ha : RotatedDomain (bundleP) A₀ (realConnection L) R.moment)
    (x : X) :
    (family L x).RelativeHol (lifts (P := bundleP) A₀ ((bundleP).f x)) := by
  intro a i t ht
  let q := coordinates L A₀ x
  let φ := theta (bundleP) A₀ (realConnection L)
  let ψ := thetaBar (bundleP) A₀ (realConnection L)
  let W := generators φ ψ ((bundleP).f x) (Complex.I • a)
  let u := param L x i t
  have hu : (bundleP).f u ∈ (chartAt B ((bundleP).f x)).source :=
    q.region _ (q.charts.covers i ht)
  have hw := (ha.generators.admissible A₀ (smooth_bar _ _ _) ((bundleP).f x)
    (axisCoord ((bundleP).f x) (Complex.I • a)) u hu).2
  have hg := (R.coefficients_holomorphic h x i ht W hw).snd
  have hv := hg.const_smul ((2 : ℂ) * Complex.I)
  apply hv.congr_of_eventuallyEq
  have hc : ContinuousAt (fun z => (t.1,z)) t.2 := continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [hc.eventually ((domain L x).isOpen.eventually_mem ht)] with z hz
  change q.horizontalPart i (t.1,z) a =
    ((2 : ℂ) * Complex.I) • q.generatorPart φ ψ i (t.1,z) (Complex.I • a)
  have he : (2 : ℝ) • q.generatorPart φ ψ i (t.1,z) (Complex.I • a) =
      Complex.I • q.horizontalPart i (t.1,z) (Complex.I • Complex.I • a) :=
    q.flat_displacement (Axes.flat L A₀ x) (recover _ _ _) i _ hz (Complex.I • a)
  rw [mul_comm,mul_smul,← Complex.ofReal_ofNat,Complex.coe_smul,he,
    smul_smul Complex.I,Complex.I_mul_I,neg_one_smul,smul_smul Complex.I,
    Complex.I_mul_I,neg_one_smul,map_neg,neg_neg]

end ReductionData

namespace ReductionData

variable {L form H} {eqv : ∀ γ : K.PiOne, ∀ p : PathCover K, H (γ • p) = L.ρ γ • H p}
    {Z : Type z} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace (stabilizer L form)] [ChartedSpace Z (stabilizer L form)]
    [IsTopologicalGroup (stabilizer L form)] [CompactSpace (stabilizer L form)]
    [MeasurableSpace (stabilizer L form)] [BorelSpace (stabilizer L form)]
    [ContinuousSMul (stabilizer L form) L.Y.carrier] [FiniteDimensional ℝ Z]
    (R : ReductionData L form H eqv (Z := Z))
    (h : SuspendedMetric.Kahler L.Y form)
    [LieGroup 𝓘(ℝ,Z) ∞ (stabilizer L form)]
    [ContMDiffSMul 𝓘(ℝ,Z) 𝓘(ℝ,L.Y.model) ∞ (stabilizer L form) L.Y.carrier]
    (c : Chart.Cover R.associated)

/-- Construct the whole splitting from the reduced connection, its
compact local frames, its Cartan displacement, and the three remaining
operator equations. No comoment or operator regularity is an input. -/
def splittingOfReduction (hp : R.PrincipalCharts h c)
    (ha : RotatedDomain (bundleP) (R.connection h c) (realConnection L) R.moment)
    (hd : ∀ x, (Axes.coordinates L (R.connection h c) x).FlatEquations) :
    Splitting.{u,u} L :=
  R.splitting h c R.moment (R.horizontal_holomorphic h (R.connection h c) ha) ha
    (R.parallel h c hp) (R.equivariant h c) (R.relative_law h c (hp.smooth _ _ _)) hd

end ReductionData

end NonlinearBKNMorphism.Graphs.Suspension.PathCover
