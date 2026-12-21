import NonlinearBKNMorphism.Geometry.Correspondence.PathParallel
import NonlinearBKNMorphism.Geometry.Correspondence.PathSplitting

/-!
# Cartan decomposition in compact frames

The connection of the compact reduction is the compact part of the
flat connection in a moving frame. Its displacement is multiplication
by i of the infinitesimal action of the remaining component. This
identifies the rotated difference with a field in the moment domain.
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

@[instance_reducible] private def cartanQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance cartanAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  cartanQuotient _

set_option maxHeartbeats 1200000

open Filter Global Hamiltonian FiberFrame Sections

variable [Nonempty L.Y.carrier]

namespace ReductionData

variable {L form H} {eqv : ∀ γ : K.PiOne, ∀ p : PathCover K, H (γ • p) = L.ρ γ • H p}
    {Z : Type z} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace (stabilizer L form)] [ChartedSpace Z (stabilizer L form)]
    [IsTopologicalGroup (stabilizer L form)] [CompactSpace (stabilizer L form)]
    [MeasurableSpace (stabilizer L form)] [BorelSpace (stabilizer L form)]
    [ContinuousSMul (stabilizer L form) L.Y.carrier] [FiniteDimensional ℝ Z]
    (R : ReductionData L form H eqv (Z := Z))

variable (h : SuspendedMetric.Kahler L.Y form)

variable (c : Chart.Cover R.associated)

local notation "H₀" => R.connection h c

local notation "D₀" => realConnection L

/-- Local Cartan coefficients for the reduced and flat connections.
The two Lie algebra coefficients are the same on every slice point. -/
def CartanCharts : Prop :=
  ∀ (r : S) (a : B) (s : S), s ∈ (chartAt B r).source →
    ∃ (e : ∀ t : S, FrameAt L form H t) (α ψ : B → Z),
      FrameAt.SmoothAt e s ∧ ContDiffAt ℝ ∞ α (chartAt B r s) ∧
      ContDiffAt ℝ ∞ ψ (chartAt B r s) ∧
      ∀ y : Y, ∀ᶠ z in 𝓝 (chartAt B r s,chartAt V y y),
        let f := FrameAt.coords e r y
        let U := MovingAction.field K₀ y a α z
        let W := chartField K₀ Z (chartAt V y) z.2 (ψ z.1)
        ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ f z ∧
        D A A f z U = horizontalAxis H₀ r a (f z) ∧
        D A A f z (U + (0,Complex.I • W)) = horizontalAxis D₀ r a (f z)

theorem CartanCharts.principal (hc : R.CartanCharts h c) : R.PrincipalCharts h c := by
  intro r a s hs
  obtain ⟨e,α,_,he,ha,_,hu⟩ := hc r a s hs
  exact ⟨e,α,he,ha,fun y => (hu y).mono fun _ hz => ⟨hz.1,hz.2.1⟩⟩

omit [TopologicalSpace (stabilizer L form)] [IsTopologicalGroup (stabilizer L form)]
    [CompactSpace (stabilizer L form)] [MeasurableSpace (stabilizer L form)]
    [BorelSpace (stabilizer L form)] [ContinuousSMul (stabilizer L form) L.Y.carrier] in
private theorem center_vertical {s : S} {e : ∀ r, FrameAt L form H r} {y : Y}
    (hf : ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ (FrameAt.coords e s y)
      (chartAt B s s,chartAt V y y)) (v : V) :
    D A A (FrameAt.coords e s y) (chartAt B s s,chartAt V y y) (0,v) =
      (((e s).deriv y v).val : A) := by
  let i : Y → A := fun t => (chartAt B s s,chartAt V y t)
  let j : V → A := fun z => (chartAt B s s,z)
  have hu : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) (chartAt V y) y :=
    (mdifferentiable_chart _).mdifferentiableAt (mem_chart_source _ _)
  have hj := (hasFDerivAt_const (chartAt B s s) (chartAt V y y) (𝕜 := ℝ)).prodMk
    (hasFDerivAt_id (chartAt V y y))
  have hd : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,A) j (chartAt V y y) := hj.differentiableAt.mdifferentiableAt
  have h₁ : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,A) i y := hd.comp y hu
  have h₂ : D V A i y v = (0,v) := by
    have he := mfderiv_comp y (g := j) hd hu
    rw [mfderiv_eq_fderiv] at he
    have hf : fderiv ℝ j (chartAt V y y) = _ := hj.fderiv
    rw [hf] at he
    exact (DFunLike.congr_fun he v).trans (Prod.ext rfl (chart_self _ _))
  have hh : FrameAt.coords e s y ∘ i =ᶠ[𝓝 y] (e s).eval := by
    filter_upwards [(chartAt V y).open_source.eventually_mem (mem_chart_source _ _)] with z hz
    change (e ((chartAt B s).symm (chartAt B s s))).eval
      ((chartAt V y).symm (chartAt V y z)) = (e s).eval z
    rw [(chartAt V y).left_inv hz]
    exact congrArg (fun r => (e r).eval z) ((chartAt B s).left_inv (mem_chart_source _ _))
  have hd := mfderiv_comp y (f := i) (g := FrameAt.coords e s y)
    (hf.mdifferentiableAt (by simp)) h₁
  rw [hh.mfderiv_eq (I := 𝓘(ℝ,V)) (I' := 𝓘(ℝ,A))] at hd
  rw [← h₂]
  exact (DFunLike.congr_fun hd.symm v).trans ((e s).deriv_val _ _).symm

theorem CartanCharts.rotated (hc : R.CartanCharts h c) :
    RotatedDomain (bundleP) H₀ D₀ R.moment := by
  intro s a
  obtain ⟨e,α,ψ,_,_,_,hf⟩ := hc s a s (mem_chart_source _ _)
  let b := ψ (chartAt B s s)
  apply (R.along_iff h (e s) _).mpr
  refine ⟨b,?_⟩
  intro y
  let x := (e s).eval y
  let t := (chartAt B s s,chartAt V y y)
  let v := fundamental K₀ Z V y b
  let f := FrameAt.coords e s y
  let U := MovingAction.field K₀ y a α t
  have he : f t = x := FrameAt.center e (mem_chart_source _ _) y
  have ha : baseAxis s a ((bundleP).f x) = a := by
    have hz : (bundleP).f x = s := (e s).projects y
    rw [hz]
    simpa only [Axes.axis_id] using (GeometricData.center_axis s a)
  have hup (P₁ : Sections.RealConnection B V (bundleP).f) :
      (horizontalAxis P₁ s a (f t) : A) = P₁.lift x a := by
    rw [he]
    change P₁.lift x (baseAxis s a ((bundleP).f x)) = _
    rw [ha]
  obtain ⟨hs,h₁,h₂⟩ := (hf y).self_of_nhds
  have hl : D A A f t (U + (0,Complex.I • v)) = (D₀).lift x a := by
    have hv : chartField K₀ Z (chartAt V y) t.2 b = v :=
      MovingAction.at_center K₀ y b
    rw [← hv]
    exact h₂.trans (hup D₀)
  have hv : D A A f t (0,Complex.I • v) =
      ((inducedJ (bundleP) H₀).J x ((e s).deriv y v).val : A) := by
    refine (center_vertical hs (Complex.I • v)).trans ?_
    rw [(e s).deriv_complex]
    exact ((inducedJ (bundleP) H₀).vertical x _).symm
  have hh : D A A f t U = (H₀).lift x a := h₁.trans (hup H₀)
  rw [map_add,hh,hv] at hl
  have hle : (H₀).lift x a + (inducedJ (bundleP) H₀).J x ((e s).deriv y v).val =
      (D₀).lift x a := hl
  change (inducedJ (bundleP) H₀).J x ((H₀).lift x a - (D₀).lift x a) = _
  rw [← hle,add_comm,sub_add_cancel_right,map_neg,(inducedJ (bundleP) H₀).square,neg_neg]

end ReductionData
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
