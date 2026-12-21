import NonlinearBKNMorphism.Geometry.Subbundles.HolomorphicGauge
import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveParallel

/-!
# Complex linearity of projective coordinates in a holomorphic frame

In a normalized representative the horizontal derivative is the
negative connection matrix modulo a radial vector. The derivative of
the ratio kills this vector. Consequently the (0,1) frame equation is
exactly the Cauchy–Riemann condition along the horizontal lifts.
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

local instance gaugeFiberBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance gaugeFiberRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

local notation "X₀" => B × Model m
local notation "W₀" => Model m
local notation "δ" => Coupling.Global.D
local notation "Fr" => Ambient m ≃ₗᵢ[ℂ] E

set_option maxHeartbeats 850000



local notation "EndE" => E →L[ℂ] E

variable {a x : D.Space} {g : S → E →L[ℂ] E}

theorem gaugeRatio_center (hg : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,EndE) ∞ g (D.proj a))
    (h₀ : g (D.proj a) = ContinuousLinearMap.id ℂ E) (v : X₀) (hv : v.1 = 0) :
    realD X₀ W₀ (D.gaugeRatio a g) a v = v.2 := by
  have ha : a ∈ D.inFrame a := mem_chart_source _ _
  have h₁ : D.gaugeVector a g a = D.lineFrame a a := by
    rw [gaugeVector,h₀];rfl
  have hn : index (D.preferred a) (D.gaugeVector a g a) ≠ 0 := by
    rw [h₁,D.frame_index_one]; exact one_ne_zero
  have he : ratioCoord (D.preferred a) ∘ D.lineFrame a =ᶠ[𝓝 a]
      D.coordinate (D.frameIndex a) (D.preferred a) := by
    filter_upwards [(chartAt X₀ a).open_source.eventually_mem ha] with y hy
    unfold coordinate
    rw [D.frame_reads hy,chart_read];rfl
  have hr := ((ratio_smooth _ _ (show index (D.preferred a) (D.lineFrame a a) ≠ 0 by
    rw [D.frame_index_one]; exact one_ne_zero)).restrict_scalars ℝ).differentiableAt (by simp)
  have hm := realD_congr (D := X₀) (A := W₀) he
  rw [realD_comp a hr.mdifferentiableAt ((D.frame_smooth ha).mdifferentiableAt (by simp)),
    realD_model] at hm
  rw [D.gaugeRatio_deriv ha hg hn,D.gaugeVector_deriv ha hg,hv,map_zero,
    zero_apply,add_zero,h₀,h₁]
  exact (DFunLike.congr_fun hm v).trans (D.coord_preferred a v)

theorem gaugeRatio_vertical (hx : x ∈ D.inFrame a)
    (hg : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,EndE) ∞ g (D.proj x))
    (hn : index (D.preferred a) (D.gaugeVector a g x) ≠ 0)
    (v : verticalSpace B W₀ D.proj x) :
    realD X₀ W₀ (D.gaugeRatio a g) x (D.verticalJ x v).val =
      Complex.I • realD X₀ W₀ (D.gaugeRatio a g) x v.val := by
  have h (w : verticalSpace B W₀ D.proj x) :
      δ X₀ E (D.gaugeVector a g) x w.val =
        g (D.proj x) (realD X₀ E (D.lineFrame a) x w.val) := by
    erw [D.gaugeVector_deriv hx hg,← D.base_deriv x w.val,show realD X₀ B D.proj x w.val = 0
      from w.property,map_zero,zero_apply,add_zero]
    rfl
  have hi (z : W₀) : direction (Complex.I • z) = Complex.I • direction z := by
    apply WithLp.ofLp_injective
    change ((0 : ℂ),Complex.I • z) = (Complex.I • (0 : ℂ),Complex.I • z)
    rw [smul_zero]
  erw [D.gaugeRatio_deriv hx hg hn,D.gaugeRatio_deriv hx hg hn,h,h,
    D.lineFrame_deriv hx,D.lineFrame_deriv hx,D.coord_vertical (D.frame_mem hx) _ (D.frame_ray hx),
    hi,map_smul,map_smul,ratio_linear _ _ hn]

variable (L : D.frames.Connection)

theorem frame_horizontal {a x : D.Space} (hx : x ∈ D.inFrame a) (v : B) :
    ∃ c : ℂ, δ X₀ E (D.lineFrame a) x ((D.hLift L).lift x v) =
      -(L.form (D.frameIndex a) (D.proj x) v (D.lineFrame a x)) + c • D.lineFrame a x := by
  let e := D.preferred a
  let r := D.lineFrame a x
  let b := -(L.form (D.frameIndex a) (D.proj x) v r)
  have hr : index e r = 1 := D.frame_index_one _ _
  obtain ⟨P,hP⟩ := ratio_deriv e r (hr ▸ one_ne_zero)
  have h : realD X₀ W₀ (D.coordinate (D.frameIndex a) e) x ((D.hLift L).lift x v) =
      fderiv ℝ (ratioCoord e) r b := D.hLift_coord L hx v
  refine ⟨P b,?_⟩
  change realD X₀ E (D.lineFrame a) x _ = b + _ • r
  erw [D.lineFrame_deriv hx,h,hP,hr,inv_one,one_smul]

theorem gaugeRatio_horizontal (hx : x ∈ D.inFrame a)
    (hg : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,EndE) ∞ g (D.proj x))
    (hn : index (D.preferred a) (D.gaugeVector a g x) ≠ 0)
    (hc : D.GaugeComplex L (D.frameIndex a) g (D.proj x)) (v : B) :
    realD X₀ W₀ (D.gaugeRatio a g) x ((D.hLift L).lift x (Complex.I • v)) =
      Complex.I • realD X₀ W₀ (D.gaugeRatio a g) x ((D.hLift L).lift x v) := by
  let s := D.proj x
  let r := D.lineFrame a x
  let w := D.gaugeVector a g x
  let R := fderiv ℝ (ratioCoord (D.preferred a)) w
  have hh (u : B) :
      realD X₀ W₀ (D.gaugeRatio a g) x ((D.hLift L).lift x u) =
        R (δ B EndE g s u r - g s (L.form (D.frameIndex a) s u r)) := by
    obtain ⟨c,he⟩ := D.frame_horizontal L hx u
    have h₀ : R (c • w) = 0 := by
      have hm := ratio_velocity (D.preferred a) (w := w) hn 0 (c • w)
        ⟨c,by rw [zero_apply,add_zero]⟩
      simpa only [zero_apply,neg_zero,map_zero] using hm
    have h₁ : (show X₀ from (D.hLift L).lift x u).1 = u := rfl
    erw [D.gaugeRatio_deriv hx hg hn,D.gaugeVector_deriv hx hg,he,h₁,map_add (g (D.proj x)),map_neg,map_smul]
    change R (-(g s (L.form (D.frameIndex a) s u r)) + c • w + δ B EndE g s u r) = _
    rw [map_add,map_add,h₀,add_zero,map_neg,map_sub]
    abel
  rw [hh,hh,hc v r]
  exact ratio_linear _ _ hn _

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
