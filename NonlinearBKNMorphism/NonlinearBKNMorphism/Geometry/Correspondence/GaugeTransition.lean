import NonlinearBKNMorphism.Geometry.Correspondence.CompactActionLift
import NonlinearBKNMorphism.Geometry.Correspondence.SmoothGauge

/-!
# Transition from a smooth local representative to a principal frame

The relative motion of two representatives of the same reduction
takes values in the compact stabilizer. The action detects its
differentiability even though a frame only comes with smoothness
of its evaluation and its inverse on the associated bundle.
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

@[instance_reducible] private def frameTransitionQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance frameTransitionAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  frameTransitionQuotient _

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


variable [CompactSpace (stabilizer L form)] [FiniteDimensional ℝ Z]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace L.G.Points] [ChartedSpace E L.G.Points]
    [ContMDiffSMul 𝓘(ℝ,E) 𝓘(ℝ,L.Y.model) ∞ L.G.Points L.Y.carrier]

omit [Nonempty L.Y.carrier] [TopologicalSpace L.G.Points]
    [ContMDiffSMul 𝓘(ℝ,E) 𝓘(ℝ,L.Y.model) ∞ L.G.Points L.Y.carrier] in
theorem slice_mdiff (x : X) {t : B} (ht : (t,(0 : V)) ∈ domain L x) {f : B → Y}
    (hf : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,V) f t) :
    MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,A) (fun u => (atlas K).point L (slicePath L x u) (f u)) t := by
  let i := f t
  let e := fiberChart L i
  let d := e ∘ f
  have hi : f t ∈ e.source := ⟨mem_chart_source _ _,Set.mem_univ _⟩
  have hd : DifferentiableAt ℝ d t := mdifferentiableAt_iff_differentiableAt.mp
    ((((fiberChart_smooth L i).contMDiffAt
      (e.open_source.mem_nhds hi)).mdifferentiableAt (by simp)).comp t hf)
  have h₀ : d t = 0 := by
    change (radius L i)⁻¹ • (chartAt V i i - chartAt V i i) = (0 : V)
    rw [sub_self,smul_zero]
  have hu : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,A) (param L x i) (t,d t) := by
    rw [h₀]
    exact ((family L x).forward ht i).mdifferentiableAt (by simp)
  apply (hu.comp t (differentiableAt_id.prodMk hd).mdifferentiableAt).congr_of_eventuallyEq
  exact (hf.continuousAt.eventually (e.open_source.eventually_mem hi)).mono fun u h =>
    congrArg ((atlas K).point L (slicePath L x u)) (e.left_inv h).symm

theorem relative_position
    (eqv : ∀ γ : K.PiOne, ∀ p : PathCover K, H (γ • p) = L.ρ γ • H p)
    (x : X) (e : ∀ s : S, FrameAt L form H s) (g : B → G)
    (t : B) (ht : (t,(0 : V)) ∈ domain L x)
    (he : SmoothAt e (endpoint (slicePath L x t)))
    (hg : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,E) g t)
    (hr : ∀ᶠ u in 𝓝 t, g u • form = HarmonicReduction.family form H (slicePath L x u)) :
    ∃ (k : B → K₀) (l : K₀), k t = 1 ∧ MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,Z) k t ∧
      (∀ᶠ u in 𝓝 t, ∀ y : Y, (atlas K).point L (slicePath L x u) (g u • y) =
        (e (endpoint (slicePath L x u))).eval ((k u)⁻¹ • (l • y))) ∧
      (∀ (y : Y) (v : V),
        (show A from ((dev).vf (slicePath L x t) (g t • y)
          (D V V (fun z : Y => g t • z) y v)).val) =
        ((e (endpoint (slicePath L x t))).deriv (l • y) (D V V (fun z : Y => l • z) y v)).val) := by
  classical
  let p := slicePath L x
  let r (u : B) := endpoint (p u)
  let q (u : B) (y : Y) := (atlas K).point L (p u) (g u • y)
  let P (u : B) := g u • form = HarmonicReduction.family form H (p u)
  have hex (u : B) : ∃ l : K₀, P u →
      (∀ y : Y, q u y = (e (r u)).eval (l • y)) ∧
      (∀ (y : Y) (v : V), (show A from ((dev).vf (p u) (g u • y)
        (D V V (fun z : Y => g u • z) y v)).val) =
        ((e (r u)).deriv (l • y) (D V V (fun z : Y => l • z) y v)).val) := by
    by_cases h : P u
    · let fr : FrameAt L form H (r u) := ⟨p u,rfl,g u,h⟩
      obtain ⟨l,hl⟩ := (e (r u)).change fr eqv
      exact ⟨l,fun _ => hl⟩
    · exact ⟨1,fun hp => False.elim (h hp)⟩
  choose β hβ using hex
  let k := fun u => β t * (β u)⁻¹
  refine ⟨k,β t,mul_inv_cancel _,?_,?_,(hβ t hr.self_of_nhds).2⟩
  · have hf : ∀ l m : K₀, (∀ y : Y, l • y = m • y) → l = m := by
      intro l m hm
      exact Subtype.ext (faithful_action L l.val m.val hm)
    apply mdifferentiableAt_of_inverse_orbits (E := Z) («V» := V) hf
    intro y
    let z := (β t)⁻¹ • y
    have hq : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,A) (fun u => q u z) t := by
      have hy : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ (fun _ : G => z) := contMDiff_const
      have ho : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ (fun l : G => l • z) := contMDiff_id.smul hy
      exact slice_mdiff x ht ((ho.mdifferentiable (by simp) _).comp t hg)
    have hd : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,V) (read e) (q t z) := by
      rw [(hβ t hr.self_of_nhds).1 z]
      exact (he.inverse.self_of_nhds _).mdifferentiableAt (by simp)
    apply (hd.comp t hq).congr_of_eventuallyEq
    filter_upwards [hr] with u hu
    change (k u)⁻¹ • y = read e (q u z)
    rw [(hβ u hu).1 z,read_eval]
    simp only [k,z,mul_inv_rev,inv_inv,mul_smul]
  · filter_upwards [hr] with u hu
    intro y
    simpa only [k,mul_inv_rev,inv_inv,mul_smul,inv_smul_smul] using (hβ u hu).1 y

end FrameAt
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
