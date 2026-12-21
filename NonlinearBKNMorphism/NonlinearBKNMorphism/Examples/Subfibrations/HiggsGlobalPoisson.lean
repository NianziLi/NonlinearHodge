import NonlinearBKNMorphism.Examples.Subfibrations.HiggsPoissonPair

/-!
# Scalar Poisson solvability and the integral obstruction

A line of nonzero degree supplies a density with nonzero integral. Its
pairing with an arbitrary source in the disk replacement construction
makes the integral obstruction explicit. No elliptic solvability result
on the compact surface is taken as an input.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle.Centers

open Complex InnerProductSpace Laplacian Bochner MetricTensor Coupling.Global MeasureTheory Arrow
open scoped Topology Manifold ContDiff

variable {S ι : Type*} [TopologicalSpace S] {E : Bundle S ι}
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [T2Space S] [CompactSpace S] (c : E.Centers)
    (Ω : Subfibrations.TwoForm ℂ S) (hΩ : Subfibrations.Hermitian (baseComplex ℂ S) Ω)
    (h : E.Split) {a : ι → ℂ → ℂ} {k : Fin 2} (ha : LineMetric E k a)
    {F : ι → ℂ → ℝ}

local notation "vol" => wedgeVolume Ω hΩ
local notation "K" => c.curvatureCoefficient h ha Ω hΩ
local notation "d" => c.degree h ha Ω hΩ

include ha h hΩ in
theorem integral_laplacian {f : S → ℝ} (he : ∀ x, E.SolvesAt F f x) :
    Continuous (c.normalize Ω F) ∧ (∫ x, c.normalize Ω F x ∂vol) = 0 := by
  obtain ⟨hf,hf'⟩ := solved_everywhere he
  have hh := ha.rescale hf
  have e : c.normalize Ω F = fun x => 2 * (K x - c.curvatureCoefficient h hh Ω hΩ x) := by
    funext x
    have hz : chartAt ℂ x x ∈ (E.e (c.idx x)).target := by
      rw [← c.eq_chart]
      exact (chartAt ℂ x).map_source (mem_chart_source _ _)
    rw [normalize,normalized_curvature,normalized_curvature]
    change _ = 2 * (curv a _ _ / _ - curv (E.rescale a f) _ _ / _)
    rw [ha.curv_rescale hf hz,hf' _ _ hz]
    ring
  rw [e]
  refine ⟨continuous_const.mul ((c.continuous_curvature h ha Ω hΩ).sub
    (c.continuous_curvature h hh Ω hΩ)),?_⟩
  rw [integral_const_mul,integral_sub (c.integrable_curvature h ha Ω hΩ)
    (c.integrable_curvature h hh Ω hΩ),curvature_integral,curvature_integral,
    c.degree_independent h ha Ω hΩ hh,sub_self,mul_zero]

variable [ConnectedSpace S]

theorem adjusted_source (hd : d ≠ 0) (hF : E.Density F) :
    ∃ (r : ℝ) (f : S → ℝ), ∀ x, E.SolvesAt (F + r • curv a) f x := by
  obtain ⟨D,hD⟩ := c.obstruction hF (ha.density_curv h)
  have hn : D (0,1) ≠ 0 := by
    intro he
    obtain ⟨p,hp⟩ := hD _ he
    simp only [zero_smul,one_smul,zero_add] at hp
    have eq := (c.integral_laplacian Ω hΩ h ha hp).2
    have et : c.normalize Ω (curv a) = K :=
      funext fun s => (c.normalized_curvature h ha Ω hΩ s).symm
    rw [et,curvature_integral] at eq
    exact (mul_ne_zero Real.pi_pos.ne' hd) eq
  let r := -D (1,0) / D (0,1)
  have he : D ((1,0) + r • (0,1)) = 0 := by
    rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn,add_neg_cancel]
  obtain ⟨p,hp⟩ := hD _ he
  simp only [Prod.fst_add,Prod.smul_fst,mul_zero,add_zero,one_smul,Prod.snd_add,Prod.smul_snd,
    smul_eq_mul,mul_one,zero_add] at hp
  exact ⟨r,p,hp⟩

theorem continuous_density (hd : d ≠ 0) (hF : E.Density F) : Continuous (c.normalize Ω F) := by
  obtain ⟨r,p,hp⟩ := c.adjusted_source Ω hΩ h ha hd hF
  have h₁ := (c.integral_laplacian Ω hΩ h ha hp).1
  have e : c.normalize Ω F = fun x => c.normalize Ω (F + r • curv a) x - r * K x := by
    funext x
    rw [normalize,normalize,normalized_curvature]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,curv]
    ring
  rw [e]
  exact h₁.sub (continuous_const.mul (c.continuous_curvature h ha Ω hΩ))

theorem poisson (hd : d ≠ 0) : c.Poisson Ω hΩ := by
  intro F hF hi hz
  obtain ⟨r,p,hp⟩ := c.adjusted_source Ω hΩ h ha hd hF
  have eq := (c.integral_laplacian Ω hΩ h ha hp).2
  have e : c.normalize Ω (F + r • curv a) = fun x => c.normalize Ω F x + r * K x := by
    funext x
    rw [normalize,normalize,normalized_curvature]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,curv]
    ring
  rw [e,integral_add hi ((c.integrable_curvature h ha Ω hΩ).const_mul r),hz,zero_add,
    integral_const_mul,curvature_integral] at eq
  have hr := (mul_eq_zero.mp eq).resolve_right (mul_ne_zero Real.pi_pos.ne' hd)
  rw [hr,zero_smul,add_zero] at hp
  exact ⟨p,solved_everywhere hp⟩

end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle.Centers
