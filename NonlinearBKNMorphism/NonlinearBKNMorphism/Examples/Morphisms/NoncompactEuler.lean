import NonlinearBKNMorphism.Geometry.Correspondence.FieldPresentation

/-!
# Scalar Euler coefficients in a one-dimensional fiber chart

On an open set in ℂ × ℂ, fields of the form (s,z) ↦ c z for constants c
commute and have no base derivative. These conditions propagate through
all the linear and conjugate-linear projections in a chart presentation.
-/

noncomputable section
namespace NonlinearBKNMorphism.GraphDegree.Noncompact

open Complex Filter TopologicalSpace Graphs Graphs.Hamiltonian Coupling LocalField
open Linearization NzLean.DifferentialGeometry.Lemma232
open scoped Topology Manifold ContDiff

variable {U : Opens (ℂ × ℂ)} {f g : ℂ × ℂ → ℂ} {t : ℂ × ℂ}

/-- A scalar multiple of the Euler field on the open chart. -/
def EulerOn (U : Opens (ℂ × ℂ)) (f : ℂ × ℂ → ℂ) :=
  ∃ c : ℂ, ∀ y ∈ U, f y = c * y.2

namespace EulerOn

theorem add (hf : EulerOn U f) (hg : EulerOn U g) : EulerOn U (f + g) := by
  obtain ⟨a,h⟩ := hf
  obtain ⟨b,k⟩ := hg
  exact ⟨a+b,fun y hy => by rw [Pi.add_apply,h y hy,k y hy,add_mul]⟩

theorem sub (hf : EulerOn U f) (hg : EulerOn U g) : EulerOn U (f - g) := by
  obtain ⟨a,h⟩ := hf
  obtain ⟨b,k⟩ := hg
  exact ⟨a-b,fun y hy => by rw [Pi.sub_apply,h y hy,k y hy,sub_mul]⟩

theorem neg (hf : EulerOn U f) : EulerOn U (-f) := by
  obtain ⟨a,h⟩ := hf
  exact ⟨-a,fun y hy => by rw [Pi.neg_apply,h y hy,neg_mul]⟩

theorem smul (hf : EulerOn U f) (b : ℂ) : EulerOn U (b • f) := by
  obtain ⟨a,h⟩ := hf
  exact ⟨b*a,fun y hy => by rw [Pi.smul_apply,h y hy,smul_eq_mul,mul_assoc]⟩

theorem rsmul (hf : EulerOn U f) (b : ℝ) : EulerOn U (b • f) := by
  rw [← Complex.coe_smul]
  exact hf.smul _

theorem delta_zero (hf : EulerOn U f) (ht : t ∈ U) (p : Bool) (a : ℂ) :
    delta p (fun s => f (s,t.2)) t.1 a = 0 := by
  obtain ⟨c,h⟩ := hf
  have he : (fun s => f (s,t.2)) =ᶠ[𝓝 t.1] fun _ => c * t.2 := by
    filter_upwards [(continuous_id.prodMk (continuous_const (y := t.2))).continuousAt.eventually
      (U.isOpen.eventually_mem ht)] with z hz
    exact h _ hz
  unfold delta
  rw [he.fderiv_eq]
  exact delta_const p _ _ _

theorem bracket_zero (hf : EulerOn U f) (hg : EulerOn U g) (ht : t ∈ U) :
    fieldBracket (fun z => f (t.1,z)) (fun z => g (t.1,z)) t.2 = 0 := by
  obtain ⟨a,h⟩ := hf
  obtain ⟨b,k⟩ := hg
  have hs : ∀ᶠ z in 𝓝 t.2, (t.1,z) ∈ U :=
    ((continuous_const (y := t.1)).prodMk continuous_id).continuousAt.eventually
      (U.isOpen.eventually_mem ht)
  have eh : (fun z => f (t.1,z)) =ᶠ[𝓝 t.2] fun z => a * z :=
    hs.mono fun z hz => h _ hz
  have ek : (fun z => g (t.1,z)) =ᶠ[𝓝 t.2] fun z => b * z :=
    hs.mono fun z hz => k _ hz
  rw [fieldBracket_congr eh ek,fieldBracket]
  have hd (c : ℂ) : fderiv ℂ (fun z => c * z) t.2 =
      c • ContinuousLinearMap.id ℂ ℂ := ((hasFDerivAt_id (𝕜 := ℂ) t.2).const_smul c).fderiv
  rw [hd,hd]
  simp [mul_left_comm]

theorem curvature_zero (hf : EulerOn U f) (hg : EulerOn U g) (ht : t ∈ U)
    (p q : Bool) (a b : ℂ) : chartCurvature p q f g t a b = 0 := by
  rw [chartCurvature, hg.delta_zero ht,hf.delta_zero ht,hf.bracket_zero hg ht]
  simp

theorem pseudo_zero (hf : EulerOn U f) (hg : EulerOn U g) (ht : t ∈ U) (b : ℂ) :
    mixedPseudo f g t b = 0 := by
  rw [mixedPseudo,hg.delta_zero ht,hf.bracket_zero hg ht]
  simp

end EulerOn

open Sections NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

section

variable {X S Y ι : Type*}
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℝ,ℂ × ℂ) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℝ,ℂ) ∞ Y]
    {P : ComplexFiberBundleOver ℂ ℂ X S Y}
    {m : FiberwiseKahlerMetric P} {H : RealConnection ℂ ℂ P.f}
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace ℂ →ₗ[ℂ] P.T10 x}
    {x : X}

/-- In a chart with Euler horizontal and rotation coefficients the total
curvature and all three pseudo-curvature components vanish. -/
theorem tensors_of_euler (d : CoefficientData m H θ θbar x U ι)
    (i : ι) (ht : t ∈ U)
    (hΓ : ∀ b, EulerOn U (d.Γ b i).val)
    (hR : ∀ b, EulerOn U (d.source b i).val)
    (v w : ℂ) : (d.coefficients i).tensors t.1 t.2 v w = 0 := by
  have hp (b : ℂ) : EulerOn U (plusPart d.Γ b i).val :=
    ((hΓ b).sub ((hΓ (I • b)).smul I)).rsmul (2 : ℝ)⁻¹
  have hm (b : ℂ) : EulerOn U (minusPart d.Γ b i).val :=
    ((hΓ b).add ((hΓ (I • b)).smul I)).rsmul (2 : ℝ)⁻¹
  have hl (b : ℂ) : EulerOn U (linearPart d.source b i).val :=
    (hR b).sub ((hR (I • b)).smul I)
  have ha (b : ℂ) : EulerOn U (antiPart d.source b i).val :=
    (hR b).add ((hR (I • b)).smul I)
  have he (p : Bool) (b : ℂ) : EulerOn U (fun y => (d.coefficients i).total p y b) := by
    cases p
    · exact (hm b).add (ha b).neg
    · exact (hp b).add (hl b)
  have hd (b : ℂ) : EulerOn U (fun y => (d.coefficients i).dbar y b) := hm b
  have hh (b : ℂ) : EulerOn U (fun y => (d.coefficients i).theta y b) := hl b
  exact Prod.ext (funext fun a => funext fun b =>
    (he a v).curvature_zero (he b w) ht a b v w)
    (Prod.ext ((hd v).curvature_zero (hd w) ht false false v w)
      (Prod.ext ((hd w).pseudo_zero (hh v) ht w) ((hh v).bracket_zero (hh w) ht)))

end

end NonlinearBKNMorphism.GraphDegree.Noncompact
