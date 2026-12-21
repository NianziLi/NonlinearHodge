import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AnalyticMatrixGroup
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.QuotientGram
import NonlinearBKNMorphism.Geometry.FlatBundles.MatrixSubgroupProjections

/-! Proposition 5.22. Polynomial representations of the ambient matrix
product restrict to holomorphic representations in both endpoint atlases. -/

noncomputable section
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles.AffineCoordinates
open NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Matrix.Norms.Frobenius

namespace ComplexFiberBundle.Geometry.HarmonicMetrics

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

local instance paTopology {r : ℕ} : TopologicalSpace (HMat r) := gramTopology
local instance paModule {r : ℕ} : Module ℝ (HMat r) := gramModule
local instance paCModule {r : ℕ} : Module ℂ (HMat r) := gramCModule
local instance paCharts {r : ℕ} : ChartedSpace (HMat r) (HMat r) := gramCharts

private theorem holomorphic_polynomial {I : Type} (X : ComplexManifold.{0})
    (u : X.carrier → I → ℂ)
    (hu : ∀ i, ContMDiff 𝓘(ℂ,X.model) 𝓘(ℂ,ℂ) ∞ (fun x => u x i))
    (P : MvPolynomial I ℂ) :
    ContMDiff 𝓘(ℂ,X.model) 𝓘(ℂ,ℂ) ∞ (fun x => MvPolynomial.eval (u x) P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C]
    exact contMDiff_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact ((ContinuousLinearMap.mul ℂ ℂ).contDiff.contMDiff.comp hp).clm_apply (hu i)

private theorem holomorphic_matrix {I U : Type} (a : U → I → ℂ)
    (X : ComplexManifold.{0}) (u : X.carrier → U)
    (hu : ∀ i, ContMDiff 𝓘(ℂ,X.model) 𝓘(ℂ,ℂ) ∞ (fun x => a (u x) i))
    {n : ℕ} (A : U → HMat n)
    (hA : ∀ i j, IsPoly a (fun x => A x i j)) :
    ContMDiff 𝓘(ℂ,X.model) 𝓘(ℂ,HMat n) ∞ (fun x => A (u x)) := by
  let L : (Fin n → Fin n → ℂ) →ₗ[ℂ] HMat n :=
    { toFun := fun v => Matrix.of v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h : ContMDiff 𝓘(ℂ,X.model) 𝓘(ℂ,Fin n → Fin n → ℂ) ∞
      (fun x i j => A (u x) i j) := by
    apply contMDiff_pi_module_iff.mpr
    intro i
    apply contMDiff_pi_module_iff.mpr
    intro j
    obtain ⟨P,hP⟩ := hA i j
    convert holomorphic_polynomial X (fun x => a (u x)) hu P using 1
    exact funext fun x => (hP (u x)).symm
  exact L.toContinuousLinearMap.contDiff.contMDiff.comp h

theorem polynomial_rep_holomorphic (R S : ReductiveGroup)
    (p : R.AnalyticPresentation) (q : S.AnalyticPresentation) {r : ℕ}
    (A : (LinearUnits R.n × LinearUnits S.n) →* HMat r)
    (hA : ∀ i j, IsPoly productEntries (fun g => A g i j)) :
    ContMDiff 𝓘(ℂ,p.G.model) 𝓘(ℂ,HMat r) ∞ (fun g => A ((p.e.symm g).val,1)) ∧
    ContMDiff 𝓘(ℂ,q.G.model) 𝓘(ℂ,HMat r) ∞ (fun g => A (1,(q.e.symm g).val)) := by
  constructor
  · refine holomorphic_matrix productEntries p.G (fun g => ((p.e.symm g).val,1)) ?_ A hA
    rintro (i|i)
    · exact contMDiff_pi_module_iff.mp (p.analytic.of_le le_top) i
    · change ContMDiff 𝓘(ℂ,p.G.model) 𝓘(ℂ,ℂ) ∞ (fun _ : p.G.carrier => entries (1 : LinearUnits S.n) i)
      exact contMDiff_const
  · refine holomorphic_matrix productEntries q.G (fun g => (1,(q.e.symm g).val)) ?_ A hA
    rintro (i|i)
    · change ContMDiff 𝓘(ℂ,q.G.model) 𝓘(ℂ,ℂ) ∞ (fun _ : q.G.carrier => entries (1 : LinearUnits R.n) i)
      exact contMDiff_const
    · exact contMDiff_pi_module_iff.mp (q.analytic.of_le le_top) i

end ComplexFiberBundle.Geometry.HarmonicMetrics
end
