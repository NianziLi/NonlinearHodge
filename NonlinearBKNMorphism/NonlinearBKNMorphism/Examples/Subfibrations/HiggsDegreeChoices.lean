import NonlinearBKNMorphism.Examples.Subfibrations.HiggsGlobalPoisson
import NonlinearBKNMorphism.Cohomology.Sections.PowerClass

/-!
# Independence of the geometric degree on a curve

We may change the line metric, the area form, and the index used for a
chosen coordinate chart. The zeroth powers of the two area forms agree.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle.Centers

open Filter Complex Bochner Coupling.Global Arrow
open scoped Topology Manifold ContDiff

variable {S ι : Type*} [TopologicalSpace S] {E : Bundle S ι}
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S]
    (c c' : E.Centers) (h : E.Split) {a b : ι → ℂ → ℂ} {k : Fin 2}
    (ha : LineMetric E k a) (hb : LineMetric E k b)
    (Ω Ψ : Subfibrations.TwoForm ℂ S)
    (hΩ : Subfibrations.Hermitian (baseComplex ℂ S) Ω)
    (hΨ : Subfibrations.Hermitian (baseComplex ℂ S) Ψ)

omit [IsManifold 𝓘(ℂ,ℂ) 1 S] in
theorem normalize_centers {F : ι → ℂ → ℝ} (hf : E.Density F) :
    c.normalize Ω F = c'.normalize Ω F := by
  funext x
  have hi := c.mem x
  have hj := c'.mem x
  have he : E.e (c'.idx x) = E.e (c.idx x) := (c'.eq_chart x).symm.trans (c.eq_chart x)
  have hD : E.jac (c.idx x) (c'.idx x) x = 1 := by
    have ht : E.e (c.idx x) ∘ (E.e (c.idx x)).symm =ᶠ[𝓝 (E.e (c.idx x) x)] id :=
      ((E.e (c.idx x)).open_target.eventually_mem ((E.e (c.idx x)).map_source hi)).mono
        fun _ hz => (E.e (c.idx x)).right_inv hz
    rw [jac,he,ht.deriv_eq,deriv_id]
  have e := hf.change _ _ x hi hj
  rw [hD,map_one,one_mul,← c.eq_chart,← c'.eq_chart] at e
  rw [normalize,normalize,e]

variable [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] [T2Space S] [CompactSpace S]

theorem degree_choices : c.degree h ha Ω hΩ = c'.degree h hb Ψ hΨ := by
  have hcent : c.curvatureCoefficient h ha Ω hΩ = c'.curvatureCoefficient h ha Ω hΩ := by
    have e := c.normalize_centers c' Ω (ha.density_curv h)
    funext x
    rw [normalized_curvature,normalized_curvature]
    exact congrFun e x
  have hd : c.degree h ha Ω hΩ = c'.degree h ha Ω hΩ := by
    apply (mul_right_injective₀ Real.pi_pos.ne')
    dsimp only
    rw [← curvature_integral,← curvature_integral,hcent]
  rw [hd,c'.degree_independent h ha Ω hΩ hb]
  exact twoDegree_eq_of_power_change hΩ hΨ (c'.line h hb).smooth_c₁ (c'.line h hb).closed_c₁
    (by simp) (by rw [Module.finrank_self]; exact True.intro)

end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle.Centers
