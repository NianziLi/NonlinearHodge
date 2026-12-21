import NonlinearBKNMorphism.Geometry.Subbundles.GaugeFiberVelocity
import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveSource

/-!
# Holomorphic coordinates on the projectivization

In a local holomorphic vector frame the base coordinates and the
normalized homogeneous ratios satisfy the Cauchy–Riemann equations.
Their derivative at the center is invertible. The real inverse function
theorem gives charts compatible with the induced complex structure.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace
open Filter Set
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData

open Subbundles.Projective537.Affine
open Subfibrations.ImmersedFamily.Projective
open Subfibrations Subbundles.Projective537
open Graphs.ComplexCoordinates Sections

variable {B E : Type} {S ι : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ} (D : ProjectiveData B S E ι m)

local instance projectiveChartBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance projectiveChartRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

local notation "X₀" => B × Model m
local notation "W₀" => Model m
local notation "δ" => Coupling.Global.D
local notation "Fr" => Ambient m ≃ₗᵢ[ℂ] E

set_option maxHeartbeats 850000



open private pair_realD from NonlinearBKNMorphism.Geometry.Subfibrations.JointCover

local notation "EndE" => E →L[ℂ] E
variable {a x : D.Space} {g : S → E →L[ℂ] E}

def gaugeChart (a : D.Space) (g : S → EndE) (x : D.Space) : X₀ :=
  (chartAt B (D.proj a) (D.proj x),D.gaugeRatio a g x)

private theorem base_smooth (hx : x ∈ D.inFrame a) :
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (chartAt B (D.proj a)) (D.proj x) :=
  contMDiffOn_chart.contMDiffAt ((chartAt B (D.proj a)).open_source.mem_nhds hx.2.1)

theorem gaugeChart_smooth (hx : x ∈ D.inFrame a)
    (hg : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,EndE) ∞ g (D.proj x))
    (hn : index (D.preferred a) (D.gaugeVector a g x) ≠ 0) :
    ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,X₀) ∞ (D.gaugeChart a g) x :=
  ((D.base_smooth hx).comp x (D.smooth_proj x)).prodMk_space (D.gaugeRatio_smooth hx hg hn)

theorem gaugeChart_deriv (hx : x ∈ D.inFrame a)
    (hg : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,EndE) ∞ g (D.proj x))
    (hn : index (D.preferred a) (D.gaugeVector a g x) ≠ 0) (v : X₀) :
    realD X₀ X₀ (D.gaugeChart a g) x v =
      (realD B B (chartAt B (D.proj a)) (D.proj x) v.1, realD X₀ W₀ (D.gaugeRatio a g) x v) := by
  have hc := D.base_smooth hx
  have he := pair_realD (hc.comp x (D.smooth_proj x)) (D.gaugeRatio_smooth hx hg hn) v
  rw [realD_comp x (hc.mdifferentiableAt (by simp))
    ((D.smooth_proj x).mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply,D.base_deriv] at he
  exact he

theorem gaugeChart_bijective (hg : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,EndE) ∞ g (D.proj a))
    (h₀ : g (D.proj a) = ContinuousLinearMap.id ℂ E) :
    Function.Bijective (realD X₀ X₀ (D.gaugeChart a g) a) := by
  have ha : a ∈ D.inFrame a := mem_chart_source _ _
  have hn : index (D.preferred a) (D.gaugeVector a g a) ≠ 0 := by
    rw [gaugeVector,h₀,ContinuousLinearMap.id_apply,D.frame_index_one];exact one_ne_zero
  have hc : realD B B (chartAt B (D.proj a)) (D.proj a) = ContinuousLinearMap.id ℝ B :=
    mfderiv_extChartAt_self (I := 𝓘(ℝ,B)) (x := D.proj a)
  have hi : Function.Injective (realD X₀ X₀ (D.gaugeChart a g) a).toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    change realD X₀ X₀ (D.gaugeChart a g) a v = 0 at hv
    rw [D.gaugeChart_deriv ha hg hn,hc,ContinuousLinearMap.id_apply] at hv
    have hf : v.1 = 0 := congrArg Prod.fst hv
    rw [D.gaugeRatio_center hg h₀ v hf] at hv
    exact hv
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

variable [T2Space S] [SecondCountableTopology S] (L : D.frames.Connection)
local instance projectiveChartT2 : T2Space (ℙ ℂ E) := Subbundles.Projective537.projective_t2
local instance projectiveChartSC : SecondCountableTopology (ℙ ℂ E) := ProjectiveModel.secondCountable

open Graphs
open NzLean.DifferentialGeometry.Definition216

def intrinsicJ : D.Space → X₀ →ₗ[ℝ] X₀ := by
  letI := ProjectiveModel.charts D.rank
  letI := ProjectiveModel.manifold D.rank
  exact (inducedJ D.bundle (D.hLift L)).endomorphism

theorem gaugeChart_complex (hx : x ∈ D.inFrame a)
    (hg : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,EndE) ∞ g (D.proj x))
    (hn : index (D.preferred a) (D.gaugeVector a g x) ≠ 0)
    (hc : D.GaugeComplex L (D.frameIndex a) g (D.proj x)) (v : X₀) :
    realD X₀ X₀ (D.gaugeChart a g) x (D.intrinsicJ L x v) =
      Complex.I • realD X₀ X₀ (D.gaugeChart a g) x v := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  let H := D.hLift L
  let w : verticalSpace B W₀ D.proj x := verticalPart D.bundle H x v
  let b := bundleD (B := B) (V := W₀) D.proj x v
  have h₁ : (D.intrinsicJ L x v).1 = Complex.I • v.1 :=
    ((D.base_deriv x _).symm.trans ((inducedJ D.bundle H).base x v)).trans
      (congrArg (Complex.I • ·) (D.base_deriv x v))
  have h₂ : D.intrinsicJ L x v =
      (show X₀ from (D.verticalJ x w).val) + (show X₀ from H.lift x (Complex.I • b)) := rfl
  have h₃ : v = (show X₀ from w.val) + (show X₀ from H.lift x b) := (sub_add_cancel _ _).symm
  rw [D.gaugeChart_deriv hx hg hn,D.gaugeChart_deriv hx hg hn,h₁]
  refine Prod.ext (Bochner.FiberBlocks.chartAt_deriv_I (D.proj a) (D.proj x) hx.2.1 v.1) ?_
  change realD X₀ W₀ (D.gaugeRatio a g) x (D.intrinsicJ L x v) =
    Complex.I • realD X₀ W₀ (D.gaugeRatio a g) x v
  conv_rhs => rw [h₃]
  rw [h₂,map_add,map_add,D.gaugeRatio_vertical hx hg hn,
    D.gaugeRatio_horizontal L hx hg hn hc,smul_add]

theorem complexCover (h : D.HolomorphicFrames L) :
    ∃ C : Cover (D.intrinsicJ L) X₀, C.Smooth := by
  have hm (a : D.Space) : ∃ c : Graphs.ComplexCoordinates.Chart (D.intrinsicJ L) X₀,
      a ∈ c.e.source ∧ ContMDiffOn 𝓘(ℝ,X₀) 𝓘(ℝ,X₀) ∞ c.e c.e.source := by
    obtain ⟨g,hg,ht⟩ := h (D.proj a)
    have ha : a ∈ D.inFrame a := mem_chart_source _ _
    have hn : index (D.preferred a) (D.gaugeVector a g a) ≠ 0 := by
      rw [gaugeVector,hg,ContinuousLinearMap.id_apply,D.frame_index_one];exact one_ne_zero
    have hu := D.gaugeVector_smooth ha ht.self_of_nhds.1
    have hh : ∀ᶠ x in 𝓝 a, ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,X₀) ∞ (D.gaugeChart a g) x ∧
        ∀ v, realD X₀ X₀ (D.gaugeChart a g) x (D.intrinsicJ L x v) =
          Complex.I • realD X₀ X₀ (D.gaugeChart a g) x v := by
      filter_upwards [(chartAt X₀ a).open_source.eventually_mem ha,
        D.continuous_proj.continuousAt.eventually ht,
        ((index_smooth (D.preferred a)).continuous.continuousAt.comp hu.continuousAt).eventually_ne hn]
        with x hx htx hnx
      exact ⟨D.gaugeChart_smooth hx htx.1 hnx,D.gaugeChart_complex L hx htx.1 hnx htx.2⟩
    obtain ⟨c,hc,he⟩ := local_chart (J := D.intrinsicJ L)
      (s := {x | ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,X₀) ∞ (D.gaugeChart a g) x})
      (hh.mono fun _ hy => hy.1) (hh.self_of_nhds.1.of_le (by simp))
      (D.gaugeChart_bijective ht.self_of_nhds.1 hg) (hh.mono fun _ hy => hy.2)
    refine ⟨c,hc,ContMDiffOn.congr ?_ fun y hy => (he y hy).2⟩
    exact fun y hy => ContMDiffAt.contMDiffWithinAt (he y hy).1
  choose c hc hs using hm
  exact ⟨⟨c,hc⟩,hs⟩

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
