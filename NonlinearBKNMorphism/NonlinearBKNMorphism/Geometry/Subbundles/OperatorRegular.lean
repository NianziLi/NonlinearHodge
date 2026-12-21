import NonlinearBKNMorphism.Geometry.Subbundles.OperatorMatrices
import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorConnection

/-!
# The smooth (1,0)-part of a vector bundle connection in matrix coordinates

Changing a holomorphic base chart commutes with taking the complex-linear
part. The two conventions for real local one-forms therefore give the same
matrix-valued (1,0) form, with no independent smoothness hypothesis.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace Matrix Matrix.Norms.Elementwise
open Filter Set Complex Matrix
namespace NonlinearBKNMorphism.ClassicalBundles.Vector

open Subbundles.Adapted

variable {E U Z : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype U] [Fintype Z] [DecidableEq U] [DecidableEq Z]
    (e : OrthonormalBasis (U ⊕ Z) ℂ E)


open Coupling.Global

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]

private def matrixJet : (B →L[ℝ] E →L[ℂ] E) →L[ℝ] B →L[ℝ] Mat U Z :=
  (show (B →L[ℝ] E →L[ℂ] E) →ₗ[ℝ] B →L[ℝ] Mat U Z from
    { toFun := fun A => (matrixPart e A).restrictScalars ℝ
      map_add' := by
        intro A T
        apply ContinuousLinearMap.ext
        intro v
        change matrixPart e (A + T) v = matrixPart e A v + matrixPart e T v
        simp only [matrixPart_apply,part,add_apply,map_add,smul_add]
        module
      map_smul' := by
        intro a A
        apply ContinuousLinearMap.ext
        intro v
        change matrixPart e (a • A) v = a • matrixPart e A v
        simp only [matrixPart_apply,part,smul_apply,
          show ∀ N, matrixOf e (a • N) = a • matrixOf e N from
            fun N => map_smul ((matrixOf e).restrictScalars ℝ) a N,smul_sub,smul_comm a] }).toContinuousLinearMap

variable {S ι : Type*} [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℝ,B) ∞ S]

omit [FiniteDimensional ℂ B] in
theorem base_change (s : S) {z : B} (hz : z ∈ (chartAt B s).target) :
    let c := chartAt B s
    let d := chartAt B (c.symm z)
    fderiv ℝ (d ∘ c.symm) z = D B B c.symm z ∧
      ∀ v, D B B c.symm z (I • v) = I • D B B c.symm z v := by
  let c := chartAt B s
  let d := chartAt B (c.symm z)
  have h := mem_chart_source B (c.symm z)
  have dℝ : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ d (c.symm z) :=
    contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds h)
  have cℝ : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c.symm z :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hz)
  have dℂ : ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,B) 1 d (c.symm z) :=
    contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds h)
  have cℂ : ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,B) 1 c.symm z :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hz)
  have de : D B B d (c.symm z) = ContinuousLinearMap.id ℝ B :=
    mfderiv_extChartAt_self (I := 𝓘(ℝ,B)) (x := c.symm z)
  have hd := mfderiv_comp z (dℝ.mdifferentiableAt (by simp)) (cℝ.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  have hp : fderiv ℝ (d ∘ c.symm) z = D B B c.symm z :=
    hd.trans ((congrArg (fun L : B →L[ℝ] B => L.comp (D B B c.symm z)) de).trans rfl)
  have hc := (dℂ.comp z cℂ).contDiffAt.differentiableAt one_ne_zero
  refine ⟨hp,fun v => ?_⟩
  rw [← hp,(hc.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact map_smul (fderiv ℂ (d ∘ c.symm) z) _ _

theorem matrix_centered (L : ι → S → B →L[ℝ] E →L[ℂ] E)
    (i : ι) (s : S) (h : ContDiffAt ℝ ∞ (Atlas.inBase L i s) (chartAt B s s)) :
    CenteredAt (fun x => (matrixPart e (L i x)).restrictScalars ℝ) s := by
  let c := chartAt B s
  have hc : c s ∈ c.target := c.map_source (mem_chart_source _ _)
  apply (((matrixJet e).contDiff.contDiffAt.comp (c s) h).of_le
    (show (1 : ℕ∞ω) ≤ ∞ by simp)).congr_of_eventuallyEq
  filter_upwards [c.open_target.eventually_mem hc] with z hz
  have he := base_change s hz
  apply ContinuousLinearMap.ext
  intro v
  change matrixPart e (L i (c.symm z)) (D B B c.symm z v) =
    matrixPart e (Atlas.inBase L i s z) v
  rw [matrixPart_apply,matrixPart_apply]
  dsimp only [Atlas.inBase]
  rw [he.1,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,he.2]

end NonlinearBKNMorphism.ClassicalBundles.Vector
