import NonlinearBKNMorphism.Geometry.HarmonicMetric.SectionLinearization
import NonlinearBKNMorphism.Geometry.Correspondence.Fano

/-!
# The vertical tangent in the degree criterion

The moving frame used by the degree identity is supplied by the
section-centered atlas, using the same relative Kähler metric. On a
Higgs section of degree zero the resulting flat connection acts with
the minus sign of Theorem 1.5.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

universe u v w z r
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z} {ι : Type r}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {u : SmoothSection B E P.f}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)
open MeasureTheory
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Bochner NonlinearBKNMorphism.Coupling
local instance fanoComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
omit [FiniteDimensional ℂ B] [FiniteDimensional ℝ E] in
/-- The Higgs integrability equations are preserved by changing the
sign of the endomorphism-valued form. -/
theorem LinearHiggsAt.negate {A T : EndForm B E} {t : B}
    (h : LinearHiggsAt A T t) : LinearHiggsAt A (-T) t := by
  refine ⟨h.integrable,?_,?_⟩
  · intro v w e
    have d (b : B) : derivEnd ((-T) w) b t e = -derivEnd (T w) b t e := by
      change fderiv ℝ (-(fun y => T w y e)) t b = _
      rw [fderiv_neg,neg_apply]
      rfl
    have p : dbarEnd ((-T) w) v t e = -dbarEnd (T w) v t e := by
      rw [dbarEnd,d,d,dbarEnd,smul_neg,← neg_add,smul_neg]
    rw [p]
    simp only [Pi.neg_apply,neg_apply,map_neg]
    have h₀ := h.holomorphic v w e
    rw [eq_neg_of_add_eq_zero_left h₀]
    abel
  · intro v w e
    simp only [Pi.neg_apply,neg_apply,map_neg,neg_neg,h.commute v w e]

namespace Centered

variable (g : FiberwiseKahlerMetric P) (A : AlmostConnection P) (D : QuotientDbar P)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)

/-- Use the actual relative Kähler form to evaluate the real metric.
The real representatives agree with the norm convention of the BKN identity. -/
def kahlerOperators : Operators P where
  A := A
  D := D
  θ := θ
  θbar := θbar
  g x a b := g.omegaRel.form x (realRepresentative x a) (P.J x (realRepresentative x b))

end Centered

namespace CenteredCover

variable (F : CenteredCover P u ι)
    (g : FiberwiseKahlerMetric P) (A : AlmostConnection P) (D : QuotientDbar P)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)

variable (h : F.Conditions (Centered.kahlerOperators g A D θ θbar))

/-- The moving frame used by the realized vertical tangent atlas,
without making an independent choice in the degree identity. -/
def unitaryFrame (s : S) : P.T10 (u.map s) ≃ₗ[ℂ] E :=
  let i := (F.cover s).choose
  (F.chart i).product.frame ((F.chart i).source s (F.cover s).choose_spec)

theorem frame_identification (hA : RelativeLift A) (hD : Lifting D)
    (s : S) (v : P.T10 (u.map s)) :
    (show E from (F.realization h hA hD).pullbackEquiv s v) = F.unitaryFrame s v :=
  F.frame_agree h hA hD (i := (F.cover s).choose) (s := s) (F.cover s).choose_spec v

include h in
theorem norm_frame (s : S) (v : P.T10 (u.map s)) :
    ‖F.unitaryFrame s v‖ ^ 2 = verticalNormSq g (u.map s) v := by
  let i := (F.cover s).choose
  have hs : s ∈ (F.chart i).base.source := (F.cover s).choose_spec
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  change (inner ℂ (F.unitaryFrame s v) (F.unitaryFrame s v)).re = _
  rw [← h.unitary i _ ((F.chart i).base.map_source hs)]
  exact (F.chart i).metric_frame hs (Centered.kahlerOperators g A D θ θbar) v v

variable {n : ℕ} (H : RealConnection B E P.f)
    (ρ : (x : X) → RealT B E x →ₗ[ℝ] RealT B E x →ₗ[ℝ] ℝ)
    {L : S → Type*} [∀ s, LieRing (L s)] [∀ s, LieAlgebra ℂ (L s)] [∀ s, Module ℝ (L s)]
    (fr : S → Module.Basis (Fin n) ℂ B)
    (d : (s : S) → Fin n → Direction E (L s))

local notation "C₀" => sectionComponents P u A D θ θbar fr (E := fun _ => E) F.unitaryFrame

variable [MeasurableSpace S] [OpensMeasurableSpace S] [CompactSpace S]
    (μ : Measure S) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    (ν : Measure B) [Measure.IsAddHaarMeasure ν]

/-- The degree-zero implication in Theorem 1.5 on the same explicitly
realized bundle as in Theorem 4.28. The curvature assumptions concern
the nonlinear lifts. The other inputs are those of the degree identity
with no independent unitary frame or norm comparison. -/
theorem fano_linearization (hA : RelativeLift A) (hD : Lifting D)
    (l : ℝ) (hl : 0 < l) (K : RealConnection B E P.f)
    (hK : IsTotalConnection P A D θ θbar K)
    (ha : InducesPartial P H A) (hd : InducesDbar P H D) (hW : Induces g H (fun x => l⁻¹ • ρ x))
    (hn : 0 < n) (hc : Frame.Compatible C₀ d) (flat : ∀ s i, (d s i).curvature = 0)
    (coupling : ∀ s i, horizontalForm u H (fun x => l⁻¹ • ρ x) s (fr s i) (Complex.I • fr s i) =
      -(d s i).μ (diag ⁅(d s i).A, (d s i).B⁆))
    (hp : Continuous (Frame.prime C₀)) (hq : Continuous (Frame.doublePrime C₀))
    (hb : Continuous (Frame.conjugate C₀)) (he : Continuous (Frame.energy C₀))
    (hdiv : Continuous (Frame.divergence C₀ d))
    {atlas : VolumeAtlas μ ν} {balanced : Bochner.Balanced atlas n}
    (α : Primitive balanced) (hα : RealizesAlpha C₀ d α)
    (hF : ∀ i s, s ∈ (F.chart i).base.source → ∀ v w,
      ∀ᶠ z in 𝓝 (0:E), RealChart.curvature ((F.chart i).realCoefficient K)
        (fun _ => v) (fun _ => w) ((F.chart i).base s,z) = 0)
    (hG : ∀ i s, s ∈ (F.chart i).base.source →
      let O := Centered.kahlerOperators g A D θ θbar
      HiggsAt ((F.chart i).horizontal O false) ((F.chart i).data O).T ((F.chart i).base s))
    (hu : IsHiggsSection P u D θ) (hz : degree μ fr (sectionForm u ρ) = 0) :
    let M := F.atlas h hA hD
    let O := Centered.kahlerOperators g A D θ θbar
    IsFlat u K ∧ ContMDiffVectorBundle ∞ E M.realBundle.Fiber IB ∧ M.LinearHarmonic ∧
    ∀ i s, s ∈ (F.chart i).base.source →
      let t := (F.chart i).base s
      let Q := M.data i
      LinearHiggsAt (-lin ((F.chart i).horizontal O false)) (-Q.higgs) t ∧
      (∀ v w a, matrixCurvature (-lin Q.flatLift) v w t a = 0) ∧
      (∀ (v : B) (W : B → E) (G : B × E → E →L[ℝ] E →L[ℝ] E),
        RealChart.pullback ((F.chart i).realCoefficient K)
          ((F.chart i).product.localGraph u) G (fun _ => v) W t =
        fderiv ℝ W t v +
          (Q.chern v t - Q.higgs v t - ContinuousLinearMap.adjoint (Q.higgs v t)) (W t)) := by
  have hf := (fano_section_criterion (E := fun _ => E) g u H ρ A D θ θbar fr F.unitaryFrame d μ ν
    l hl K hK ha hd hW hn (F.norm_frame g A D θ θbar h) hc flat
    coupling hp hq hb he hdiv α hα).mpr ⟨hu,hz⟩
  have hm := F.harmonic_of_flat h hA hD hK hu hf hF hG
  refine ⟨hf,hm.1,hm.2,?_⟩
  intro i s hs
  have ha' := F.adapted h hA hD i _ ((F.chart i).base.map_source hs)
  let O := Centered.kahlerOperators g A D θ θbar
  have hg := (F.chart i).linear_higgs O hs hu
    ((F.chart i).hreg O hs hA hD false) ha'.treg (hG i s hs)
  exact ⟨hg.negate, (F.chart i).flat_matrix O hs hK hf ha'.flatLift_regular (hF i s hs),
    (F.chart i).signed_pullback O hs hK hf hu ha'⟩

end CenteredCover
end NonlinearBKNMorphism.HarmonicMetric
