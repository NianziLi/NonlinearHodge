import NonlinearBKNMorphism.Geometry.Correspondence.OrbitTrivialization
import NonlinearBKNMorphism.Geometry.Correspondence.CollinearKernel
import NonlinearBKNMorphism.Geometry.Correspondence.ProjectiveIdentity

/-!
# Holomorphic matrix constraints for the entire projective image

Each individual minor has a holomorphic expression near any parameter,
up to multiplication by a nowhere-zero function. Thus the simultaneous
constraints propagate on a common ball, even for infinitely many points.
-/

noncomputable section
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles
open LinearSlice Filter Set
open scoped Manifold Topology

namespace NonlinearBKNMorphism.ProjectiveMonodromy.OrbitChart

universe u
variable {I : Type} [Fintype I] {K : KahlerBase.{u}}
    (L : ReductiveOfKahlerType K) (c : Coordinates L.Y I)

local notation "T" => L.G.Lie
local notation "E" => (I → ℂ)
local notation "W" => ((I → ℂ) →L[ℂ] (I → ℂ))
local notation "D" => (L.Y.carrier × I × I)

def test (x z : T) (i : D) : W →L[ℂ] ℂ := crossTest (fun y => (c.lift y).ofLp) (lift L c x z) i

private def minor (i : D) : E →ₗ[ℂ] (W →L[ℂ] ℂ) where
  toFun u := crossTest (fun y => (c.lift y).ofLp) (fun _ => u) i
  map_add' := by
    intro a b
    ext M
    simp only [crossTest_apply,add_apply,Pi.add_apply]
    ring
  map_smul' := by
    intro a b
    ext M
    simp only [crossTest_apply,smul_apply,Pi.smul_apply,
      RingHom.id_apply,smul_eq_mul]
    ring

private theorem lin_comp {A B C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C] {f : A → B} {z : A}
    (hf : DifferentiableAt ℂ f z) (p : B →ₗ[ℂ] C) :
    DifferentiableAt ℂ (fun t => p (f t)) z :=
  p.toContinuousLinearMap.differentiableAt.comp z hf

theorem test_near (x : T) (i : D) :
    ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ (fun u => test L c x u i) z := by
  filter_upwards [lift_near L c x i.1] with z hz
  exact lin_comp (B := E) (C := W →L[ℂ] ℂ) hz (minor L c i)

theorem test_zero (i : D) : test L c 0 0 i (1 : W) = 0 := by
  rw [test,lift_zero,crossTest_apply]
  exact sub_eq_zero.mpr (mul_comm _ _)

theorem test_rank (z : T) (hr : Realizes L c (L.G.param 1 z)) :
    Module.finrank ℂ (⨅ i, LinearMap.ker (test L c 0 z i).toLinearMap : Submodule ℂ W) =
      Module.finrank ℂ (⨅ i, LinearMap.ker (test L c 0 0 i).toLinearMap : Submodule ℂ W) := by
  obtain ⟨R,hR⟩ := lift_realizes L c 0 z hr
  change Module.finrank ℂ (crossKernel (fun y => (c.lift y).ofLp) (lift L c 0 z)) =
    Module.finrank ℂ (crossKernel (fun y => (c.lift y).ofLp) (lift L c 0 0))
  rw [lift_zero]
  exact cross_finrank _ _ R hR

private theorem test_iff (x z : T) (i : D) (M : W) :
    test L c x z i M = 0 ↔
      crossTest (fun y => (c.lift y).ofLp) (fun y => (c.lift (point L z y)).ofLp) i M = 0 := by
  simp only [test,crossTest_apply,lift,Pi.smul_apply,smul_eq_mul]
  rw [mul_left_comm _ (factor L c x z i.1),mul_left_comm _ (factor L c x z i.1),
    ← mul_sub,mul_eq_zero]
  exact or_iff_right (factor_ne _ _ _ _ _)

theorem propagate {U : Set T} (ho : IsOpen U) (hc : IsPreconnected U) (h₀ : 0 ∈ U)
    (f : T → W) (hd : DifferentiableOn ℂ f U)
    (hz : ∀ i, ∀ᶠ z in 𝓝 0, test L c 0 z i (f z) = 0)
    (z : T) (h : z ∈ U) (hi : Function.Bijective (f z)) :
    Realizes L c (L.G.param 1 z) := by
  have hh (i : D) : test L c 0 z i (f z) = 0 := by
    apply cross_identity ho hc h₀ (fun t => test L c 0 t i (f t)) _ (hz i) z h
    intro x hx
    refine ⟨fun t => test L c x t i (f t),?_,?_⟩
    · filter_upwards [test_near L c x i,ho.eventually_mem hx] with t ht hu
      exact ht.clm_apply (hd.differentiableAt (ho.mem_nhds hu))
    · exact Eventually.of_forall fun t =>
        (test_iff L c x t i (f t)).trans (test_iff L c 0 t i (f t)).symm
  have hv (y : L.Y.carrier) : (c.lift y).ofLp ≠ 0 := by
    intro he
    exact c.nonzero y (by ext j; exact congrFun he j)
  exact ⟨LinearEquiv.ofBijective (f z).toLinearMap hi,
    matrix_of_cross (fun y => (c.lift y).ofLp) (fun y => (c.lift (point L z y)).ofLp) (f z) hv
      (fun _ => hv _) hi (fun i => (test_iff L c 0 z i _).mp (hh i))⟩

end NonlinearBKNMorphism.ProjectiveMonodromy.OrbitChart
