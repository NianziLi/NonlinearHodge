import ComplexFiberBundle.Geometry.HodgeVariation.GaugeCartan

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ConnectedSpace G] [T2Space G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {L : ComplexLieChart e} {K : Subgroup G}


open NzLean.Algebra.RealFormDifferentialExtension (differential)
namespace Cartan
variable (σ : Cartan L K)

include σ in
/-- The actual Lie-theoretic splitting supplies a real subspace of
velocities spanning the ambient Lie algebra over the complexes. -/
theorem real_space (hs : SemisimpleGroup G) :
    ∃ W : Submodule ℝ (Coord d), (∀ x ∈ W, real L K x) ∧
      ∀ v : Coord d, ∃ x ∈ W, ∃ y ∈ W, v = x + Complex.I • y := by
  let M := LieCharts.ofComplex e L
  let Y := M.manifold
  let := M.charts
  let := M.analytic
  let := M.countable
  have hG := M.reductive hs
  obtain ⟨X,a,b,hi,sp⟩ := compactForm_of_velocity Y K hG σ
  let := a
  let := b
  let T := differential X Y.model K.subtype
  refine ⟨LinearMap.range T.toLinearMap,?_,?_⟩
  · rintro _ ⟨w,rfl⟩
    exact CompactFormComparison.velocity Y K hi w
  · intro v
    obtain ⟨p,hp⟩ := sp.2 v
    exact ⟨_,⟨p.1,rfl⟩,_,⟨p.2,rfl⟩,hp.symm⟩

theorem adjoint_laws (hs : SemisimpleGroup G) :
    Function.Involutive σ.adjoint ∧
    (∀ u v, σ.adjoint (u + v) = σ.adjoint u + σ.adjoint v) ∧
    ∀ (a : ℂ) v, σ.adjoint (a • v) = conj a • σ.adjoint v := by
  obtain ⟨W,hw,hsp⟩ := σ.real_space hs
  have h (x) (hx : x ∈ W) (y) (hy : y ∈ W) :=
    σ.adjoint_apply (hw x hx) (hw y hy)
  refine ⟨?_,?_,?_⟩
  · intro v
    obtain ⟨x,hx,y,hy,rfl⟩ := hsp v
    rw [h _ hx _ hy,h _ (W.neg_mem hx) _ hy,neg_neg]
  · intro u v
    obtain ⟨x,hx,y,hy,rfl⟩ := hsp u
    obtain ⟨a,ha,b,hb,rfl⟩ := hsp v
    rw [h _ hx _ hy,h _ ha _ hb,add_add_add_comm,← smul_add,
      h _ (W.add_mem hx ha) _ (W.add_mem hy hb),neg_add,smul_add,add_add_add_comm]
  · intro a v
    obtain ⟨x,hx,y,hy,rfl⟩ := hsp v
    have hr := W.sub_mem (W.smul_mem a.re hx) (W.smul_mem a.im hy)
    have hi := W.add_mem (W.smul_mem a.re hy) (W.smul_mem a.im hx)
    have h₁ : a • (x + Complex.I • y) =
        (a.re • x - a.im • y) + Complex.I • (a.re • y + a.im • x) := by
      rw [← Complex.coe_smul,← Complex.coe_smul,← Complex.coe_smul,← Complex.coe_smul]
      calc
        _ = ((a.re : ℂ) + a.im * Complex.I) • (x + Complex.I • y) :=
          by rw [Complex.re_add_im]
        _ = _ := by
          simp only [add_smul,smul_add,mul_smul,smul_comm (a.im : ℂ) Complex.I,
            smul_comm (a.re : ℂ) Complex.I,← mul_smul Complex.I Complex.I,
            Complex.I_mul_I,neg_smul,smul_neg,one_smul]
          abel
    rw [h _ hx _ hy,h₁,h _ hr _ hi]
    rw [← Complex.coe_smul,← Complex.coe_smul,← Complex.coe_smul,← Complex.coe_smul]
    have hc : conj a = (a.re : ℂ) - a.im * Complex.I := by
      simpa only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,
        mul_neg,sub_eq_add_neg] using congrArg conj (Complex.re_add_im a).symm
    rw [hc]
    simp only [sub_smul,smul_neg,smul_add,mul_smul,smul_comm (a.im : ℂ) Complex.I,
      smul_comm (a.re : ℂ) Complex.I,← mul_smul Complex.I Complex.I,
      Complex.I_mul_I,neg_smul,one_smul]
    abel

end Cartan
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
end
