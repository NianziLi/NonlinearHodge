import NonlinearBKNMorphism.Examples.Subfibrations.HiggsMetricPotentials

/-!
# The geometric degree criterion for Example 4.22

Necessity follows from the harmonic metric. For sufficiency the remaining
analytic inputs are the scalar Poisson and Kazdan–Warner existence statements
for smooth real densities on the underlying compact curve.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle

open Complex InnerProductSpace Laplacian Bochner MetricTensor Coupling.Global MeasureTheory Arrow

open scoped Topology Manifold ContDiff ComplexConjugate

variable {S ι : Type*} [TopologicalSpace S] {E : Bundle S ι}
    {F G : ι → ℂ → ℝ}

theorem Density.add (hf : E.Density F) (hg : E.Density G) : E.Density (F + G) where
  smooth i z hz := (hf.smooth _ _ hz).add (hg.smooth _ _ hz)
  change i j x hi hj := by
    simp only [Pi.add_apply,hf.change i j x hi hj,hg.change i j x hi hj,mul_add]

theorem Density.sub (hf : E.Density F) (hg : E.Density G) : E.Density (F - G) where
  smooth i z hz := (hf.smooth _ _ hz).sub (hg.smooth _ _ hz)
  change i j x hi hj := by
    simp only [Pi.sub_apply,hf.change i j x hi hj,hg.change i j x hi hj,mul_sub]

namespace Centers

variable [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] (c : E.Centers)
    (Ω : Subfibrations.TwoForm ℂ S) (hΩ : Subfibrations.Hermitian (baseComplex ℂ S) Ω)

local notation "vol" => wedgeVolume Ω hΩ

/-- Ratio of a real density to the chosen area form. -/
def normalize (F : ι → ℂ → ℝ) (s : S) :=
  F (c.idx s) (chartAt ℂ s s) / val Ω s ![1,I]

/-- Scalar Poisson solvability on the underlying curve. -/
def Poisson : Prop :=
  ∀ F, E.Density F → Integrable (c.normalize Ω F) vol →
    (∫ x, c.normalize Ω F x ∂vol) = 0 →
    ∃ f, E.SmoothFunction f ∧ ∀ i z, z ∈ (E.e i).target →
      Δ (f ∘ (E.e i).symm) z = 2 * F i z

/-- Scalar Kazdan–Warner solvability with nonnegative coefficient. -/
def KazdanWarner : Prop :=
  ∀ F G, E.Density F → E.Density G → Integrable (c.normalize Ω F) vol →
    (∫ x, c.normalize Ω F x ∂vol) < 0 →
    (∀ i z, z ∈ (E.e i).target → 0 ≤ G i z) →
    (∃ i z, z ∈ (E.e i).target ∧ 0 < G i z) →
    ∃ f, E.SmoothFunction f ∧ ∀ i z, z ∈ (E.e i).target →
      Δ (f ∘ (E.e i).symm) z = 2 * F i z + 4 * G i z * Real.exp (2 * f ((E.e i).symm z))

variable [CompactSpace S] (h : E.Split) (u : E.Arrow)
    {a b : ι → ℂ → ℂ} (ha : LineMetric E 0 a) (hb : LineMetric E 1 b)
local notation "d₁" => c.degree h ha Ω hΩ
local notation "d₂" => c.degree h hb Ω hΩ
local notation "K₁" => c.curvatureCoefficient h ha Ω hΩ
local notation "K₂" => c.curvatureCoefficient h hb Ω hΩ

theorem scalar_of_degrees (hp : c.Poisson Ω hΩ) (hk : c.KazdanWarner Ω hΩ)
    (hu : u.Nonzero) (h₀ : d₁ + d₂ = 0) (hd : d₁ < d₂) :
    ∃ A B, u.ScalarSolution A B := by
  have ef : c.normalize Ω (curv a + curv b) = fun x => K₁ x + K₂ x := by
    funext x
    rw [normalize,Pi.add_apply,Pi.add_apply,add_div,normalized_curvature,normalized_curvature]
    rfl
  have eg : c.normalize Ω (curv a - curv b) = fun x => K₁ x - K₂ x := by
    funext x
    rw [normalize,Pi.sub_apply,Pi.sub_apply,sub_div,normalized_curvature,normalized_curvature]
    rfl
  have ia := c.integrable_curvature h ha Ω hΩ
  have ib := c.integrable_curvature h hb Ω hΩ
  have da := ha.density_curv h
  have db := hb.density_curv h
  have ht := (c.curvature_averages_iff h Ω hΩ ha hb).mpr ⟨h₀,hd⟩
  obtain ⟨f,hf,df⟩ := hp _ (da.add db) (by rw [ef]; exact ia.add ib) (by rw [ef];exact ht.1)
  have hq : ∀ i z, z ∈ (E.e i).target → 0 ≤ u.weight a b i z := fun _ _ hz =>
    div_nonneg (mul_nonneg (normSq_nonneg _) (ha.positive _ _ hz).le) (hb.positive _ _ hz).le
  have hn : ∃ i z, z ∈ (E.e i).target ∧ 0 < u.weight a b i z := by
    obtain ⟨i,x,hx,hn⟩ := hu
    have hz := (E.e i).map_source hx
    exact ⟨_,_,hz,div_pos (mul_pos (normSq_pos.mpr hn) (ha.positive _ _ hz)) (hb.positive _ _ hz)⟩
  obtain ⟨g,hg,dg⟩ := hk _ _ (da.sub db) (u.density_weight h ha hb)
    (by rw [eg];exact ia.sub ib) (by rw [eg];exact ht.2) hq hn
  exact ⟨_,_,u.scalar_of_potentials ha hb hf hg df dg⟩

variable [ConnectedSpace S]

theorem harmonic_iff_degrees [T2Space S] (hp : c.Poisson Ω hΩ) (hk : c.KazdanWarner Ω hΩ)
    (hu : u.Nonzero) :
    (∃ H, E.Harmonic u.θ H) ↔ d₁ + d₂ = 0 ∧ d₁ < d₂ := by
  constructor
  · rintro ⟨_,hh⟩
    exact c.necessary_degrees u h Ω hΩ hu ha hb hh
  · rintro ⟨h₀,hd⟩
    exact (u.harmonic_exists_iff_scalar h hu).mpr
      (c.scalar_of_degrees Ω hΩ h u ha hb hp hk hu h₀ hd)

theorem example_of_degrees (hp : c.Poisson Ω hΩ) (hk : c.KazdanWarner Ω hΩ)
    (hu : u.Nonzero) (h₀ : d₁ + d₂ = 0) (hd : d₁ < d₂) :
    E.Higgs u.θ ∧ E.Line E.first ∧ E.Invariant u.θ E.first ∧
    (∀ L, E.Line L → E.Invariant u.θ L → L = E.first ∧ 2 * d₁ < d₁ + d₂) ∧
    ∃ H A P, E.Metric H ∧ E.Equations u.θ H A P ∧
      (∀ K, E.Harmonic u.θ K → E.Proportional H K) ∧ Diagonal E H ∧
      u.ScalarSolution (summand H 0) (summand H 1) ∧
      ¬ E.Invariant P E.first ∧ ¬ E.Flat u.θ A P E.first := by
  obtain ⟨H,hh⟩ := (u.harmonic_exists_iff_scalar h hu).mpr
    (c.scalar_of_degrees Ω hΩ h u ha hb hp hk hu h₀ hd)
  have unique : ∀ K, E.Harmonic u.θ K → E.Proportional H K :=
    fun _ => u.proportional h hu hh
  have diag := u.diagonal_of_harmonic h hu hh
  have scalar := u.scalar_of_harmonic h hu hh
  obtain ⟨hm,A,P,he⟩ := hh
  exact ⟨u.higgs h,h.axis_line 1,u.first_invariant,
    c.invariant_slope h Ω hΩ ha hb u hu hd,H,A,P,hm,he,unique,diag,scalar,
    u.not_flat_of_positive hu A hm.positive he.adjoint⟩

end Centers
end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle
