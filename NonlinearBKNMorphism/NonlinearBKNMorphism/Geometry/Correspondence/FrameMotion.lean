import NonlinearBKNMorphism.Geometry.Correspondence.PrincipalFlatGauge

/-!
# Derivative of a compact frame along a local sheet

The relative position of two compact frames is a map to the compact
group. In centered coordinates its inverse has vertical derivative
equal to a fundamental field. Subtracting this derivative from the
principal lift leaves a compact fundamental field.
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

@[instance_reducible] private def frameMotionQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance frameMotionAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  frameMotionQuotient _

set_option maxHeartbeats 1200000


open Filter Global Hamiltonian FiberFrame Sections

variable [Nonempty L.Y.carrier]



open GeometricData Axes
open NzLean.DifferentialGeometry.Lemma232

namespace FrameAt

variable {L form H} {Z : Type z} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace (stabilizer L form)] [ChartedSpace Z (stabilizer L form)]
    [LieGroup 𝓘(ℝ,Z) ∞ (stabilizer L form)]
    [ContMDiffSMul 𝓘(ℝ,Z) 𝓘(ℝ,L.Y.model) ∞ (stabilizer L form) L.Y.carrier]

omit [Nonempty L.Y.carrier] in
theorem motion_derivative (y : Y) (o t : B) (k : B → K₀)
    (hk : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,Z) k t) (h₀ : k t = 1) :
    HasFDerivAt (fun u => (o + u, chartAt V y ((k u)⁻¹ • y)))
      ((ContinuousLinearMap.id ℝ B).prod
        ((fundamental K₀ Z V y).comp (D B Z k t))) t := by
  let n : K₀ → Y := fun r => r⁻¹ • y
  let p := chartAt V y
  have hn := (smooth_inverse_orbit (K := K₀) (L := Z) (E := V) y).mdifferentiable (by simp)
  have he : n (k t) = y := by simp [n,h₀]
  have hp : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) p (n (k t)) := by
    rw [he]
    exact (mdifferentiable_chart _).mdifferentiableAt (mem_chart_source _ _)
  have hd : DifferentiableAt ℝ (p ∘ n ∘ k) t :=
    mdifferentiableAt_iff_differentiableAt.mp (hp.comp t ((hn _).comp t hk))
  have hf : fderiv ℝ (p ∘ n ∘ k) t = (fundamental K₀ Z V y).comp (D B Z k t) := by
    have h := mfderiv_comp t (g := p) (f := n ∘ k) hp ((hn _).comp t hk)
    rw [mfderiv_eq_fderiv,mfderiv_comp t (g := n) (f := k) (hn _) hk] at h
    ext a
    refine (DFunLike.congr_fun h a).trans ?_
    change D V V p (n (k t)) (D Z V n (k t) (D B Z k t a)) = _
    rw [he,h₀]
    exact chart_self _ _
  have h := hd.hasFDerivAt
  rw [hf] at h
  exact ((hasFDerivAt_id t (𝕜 := ℝ)).const_add o).prodMk h

omit [Nonempty L.Y.carrier] in
theorem endpoint_slice (x : X) {t : B} (ht : (t,(0 : V)) ∈ domain L x) :
    endpoint (slicePath L x t) = (baseChart L x).symm (Axes.origin L x + t) :=
  (interior_subset (s := {r | (atlas K).π ((atlas K).branch (Axes.path L x) r) = r ∧
    ContinuousAt ((atlas K).branch (Axes.path L x)) r}) ht.1.2).1

omit [Nonempty L.Y.carrier] in
theorem slice_center (x : X) {t : B} (ht : (t,(0 : V)) ∈ domain L x) :
    baseChart L x (endpoint (slicePath L x t)) = Axes.origin L x + t := by
  rw [endpoint_slice x ht]
  exact (baseChart L x).right_inv ht.1.1

theorem motion_lift (e : ∀ r : S, FrameAt L form H r) (x : X) (t a : B)
    (ht : (t,(0 : V)) ∈ domain L x) (y : Y)
    (H₁ : Sections.RealConnection B V (bundleP).f) (k : B → K₀) (b : Z)
    (hk : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,Z) k t) (h₀ : k t = 1)
    (q : B → X) (hq : ∀ᶠ u in 𝓝 t,
      q u = (e (endpoint (slicePath L x u))).eval ((k u)⁻¹ • y))
    (hf : ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ (coords e ((bundleP).f x) y)
      (Axes.origin L x + t,chartAt V y y))
    (hh : D A A (coords e ((bundleP).f x) y) (Axes.origin L x + t,chartAt V y y)
      (a,fundamental K₀ Z V y b) = (show A from lifts (P := bundleP) H₁ ((bundleP).f x) a (q t))) :
    (show A from lifts (P := bundleP) H₁ ((bundleP).f x) a (q t)) = D B A q t a +
      (show A from ((e (endpoint (slicePath L x t))).deriv y
        (fundamental K₀ Z V y (b - D B Z k t a))).val) := by
  let r := (bundleP).f x
  let j := fun u => (Axes.origin L x + u,chartAt V y ((k u)⁻¹ • y))
  let z := (Axes.origin L x + t,chartAt V y y)
  let f := coords e r y
  let U := D A A f z
  have hj := motion_derivative y (Axes.origin L x) t k hk h₀
  have h₁ : j t = z := by simp [j,z,h₀]
  have h₂ : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,A) f (j t) := by
    rw [h₁]
    exact hf.mdifferentiableAt (by simp)
  have h₃ := mfderiv_comp t (f := j) (g := f) h₂ hj.differentiableAt.mdifferentiableAt
  have ho : Continuous (fun u : B => (u,(0 : V))) := continuous_id.prodMk continuous_const
  have hy : ((k t)⁻¹ • y) ∈ (chartAt V y).source := by
    simpa only [h₀,inv_one,one_smul] using mem_chart_source V y
  have hn := (smooth_inverse_orbit (K := K₀) (L := Z) (E := V) y).mdifferentiable (by simp)
  have he : q =ᶠ[𝓝 t] f ∘ j := by
    filter_upwards [hq,ho.continuousAt.eventually ((domain L x).isOpen.eventually_mem ht),
      ((hn _).comp t hk).continuousAt.eventually ((chartAt V y).open_source.eventually_mem hy)]
      with u hu htu hyu
    rw [hu,endpoint_slice x htu]
    exact congrArg (e _).eval ((chartAt V y).left_inv hyu).symm
  have h₄ := he.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,A))
  rw [h₃,h₁,mfderiv_eq_fderiv,show fderiv ℝ j t = _ from hj.fderiv] at h₄
  have hv : D B A q t a = U (a,fundamental K₀ Z V y (D B Z k t a)) :=
    DFunLike.congr_fun h₄ a
  let d := b - D B Z k t a
  have hw := coord_vertical e (r := r) (y := y) (z := z)
    ((chartAt V y).map_source (mem_chart_source _ _)) hf d
  have hw' : U (0,fundamental K₀ Z V y d) =
      (show A from ((e (endpoint (slicePath L x t))).deriv y (fundamental K₀ Z V y d)).val) := by
    rw [endpoint_slice x ht]
    have hz : (chartAt V y).symm z.2 = y := (chartAt V y).left_inv (mem_chart_source _ _)
    rw [hz] at hw
    rw [show chartField K₀ Z (chartAt V y) z.2 d = _ from MovingAction.at_center K₀ y d] at hw
    exact hw
  change _ = _ + (show A from ((e (endpoint (slicePath L x t))).deriv y
    (fundamental K₀ Z V y d)).val)
  rw [← hh,hv,← hw',← map_add]
  simp only [Prod.mk_add_mk,add_zero,d,map_sub,add_sub_cancel]
  rfl

end FrameAt
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
