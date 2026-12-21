import NonlinearBKNMorphism.Geometry.Subbundles.DualPullback

/-!
# Regularity and closedness of the hyperplane curvature

On a real plot the curvature is locally the exterior derivative of the
imaginary part of the tautological scalar connection, divided by 2π.
This gives both smoothness and closedness for every vector connection.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace
open Filter Set
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData

open Subbundles.Projective537.Affine
open Subfibrations.ImmersedFamily.Projective
open Subfibrations
open Subbundles.Projective537

variable {B E : Type} {S ι : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ} (D : ProjectiveData B S E ι m)

local instance regularBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance regularRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance regularT2 : T2Space (ℙ ℂ E) := Subbundles.Projective537.projective_t2
local instance regularSC : SecondCountableTopology (ℙ ℂ E) := ProjectiveModel.secondCountable


local notation "X₀" => B × Model m
local notation "δ" => Coupling.Global.D

set_option maxHeartbeats 650000


open ContinuousAlternatingMap

section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private def normalize : (Y [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ] Y [⋀^Fin 1]→L[ℝ] ℝ :=
  let C := (2 * Real.pi)⁻¹ • Complex.imCLM
  (show (Y [⋀^Fin 1]→L[ℝ] ℂ) →ₗ[ℝ] Y [⋀^Fin 1]→L[ℝ] ℝ from
    { toFun := fun w => C.compContinuousAlternatingMap w
      map_add' := fun α η => ContinuousAlternatingMap.ext fun v => map_add C (α v) (η v)
      map_smul' := fun r α => ContinuousAlternatingMap.ext fun v => map_smul C r (α v) }).mkContinuous
      ‖C‖ fun α => ContinuousLinearMap.norm_compContinuousAlternatingMap_le C α

private theorem normalize_apply (A : Y [⋀^Fin 1]→L[ℝ] ℂ) (v : Fin 1 → Y) :
    normalize A v = (2 * Real.pi)⁻¹ * (A v).im := rfl

private theorem normalize_ext {A : Y → Y [⋀^Fin 1]→L[ℝ] ℂ} {x : Y}
    (h : DifferentiableAt ℝ A x) (v w : Y) :
    extDeriv (normalize ∘ A) x ![v,w] = -Subbundles.chernForm A x v w := by
  have hd : fderiv ℝ (normalize ∘ A) x = normalize.comp (fderiv ℝ A x) :=
    (normalize.hasFDerivAt.comp x h.hasFDerivAt).fderiv
  unfold Subbundles.chernForm extDeriv
  rw [hd,alternatizeUncurryFin_apply,alternatizeUncurryFin_apply,Fin.sum_univ_two,Fin.sum_univ_two]
  simp only [normalize_apply,Fin.val_zero,Fin.val_one,
    pow_zero,pow_one,one_smul,neg_smul,Complex.add_im,Complex.neg_im,
    ContinuousLinearMap.comp_apply]
  ring

private theorem smooth_ext {A : Y → Y [⋀^Fin 1]→L[ℝ] ℝ} {x : Y}
    (h : ContDiffAt ℝ ∞ A x) : ContDiffAt ℝ ∞ (extDeriv A) x := by
  have hd : ContDiff ℝ ∞ (alternatizeUncurryFinCLM (n := 1) ℝ Y ℝ) :=
    ContinuousLinearMap.contDiff _
  exact hd.contDiffAt.comp x (h.fderiv_right (m := ∞) (by simp))

end

variable (L : D.frames.Connection)

/-- A smooth real primitive near each parameter of an arbitrary plot. -/
theorem dualForm_primitive {n : ℕ} (p : (Fin n → ℝ) → D.Space) {U : Set (Fin n → ℝ)}
    (ho : IsOpen U) (hp : ContMDiffOn 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,X₀) ∞ p U)
    {x : Fin n → ℝ} (hx : x ∈ U) :
    ∃ A : (Fin n → ℝ) → (Fin n → ℝ) [⋀^Fin 1]→L[ℝ] ℝ,
      ContDiffAt ℝ ∞ A x ∧ onPlot (D.dualForm L) p =ᶠ[𝓝 x] extDeriv A := by
  have hd (y) (hy : y ∈ U) : ∀ᶠ t in 𝓝 y, ContMDiffAt 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,X₀) ∞ p t :=
    (ho.eventually_mem hy).mono fun _ h => hp.contMDiffAt (ho.mem_nhds h)
  let a := p x
  have ha : p x ∈ D.inFrame a := mem_chart_source _ _
  refine ⟨normalize ∘ D.tautologicalForm L a p,
    normalize.contDiff.contDiffAt.comp x (D.tautologicalForm_smooth L ha (hd x hx)),?_⟩
  filter_upwards [ho.eventually_mem hx,(hd x hx).self_of_nhds.continuousAt.eventually
    ((chartAt X₀ a).open_source.eventually_mem ha)] with y hy hay
  have hs := D.tautologicalForm_smooth L (a := a) (x := y) hay (hd y hy)
  apply ContinuousAlternatingMap.ext
  intro q
  have hq : q = ![q 0,q 1] := by funext i;fin_cases i <;> rfl
  rw [hq,normalize_ext (hs.differentiableAt (by simp))]
  change (show X₀ [⋀^Fin 2]→L[ℝ] ℝ from D.dualForm L (p y))
    (δ (Fin n → ℝ) X₀ p y ∘ ![q 0,q 1]) = _
  have he : δ (Fin n → ℝ) X₀ p y ∘ ![q 0,q 1] =
      ![δ (Fin n → ℝ) X₀ p y (q 0),δ (Fin n → ℝ) X₀ p y (q 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact D.dualForm_plot L hay (hd y hy) _ _

theorem dual_smooth : SmoothTwo (D.dualForm L) := by
  intro n p U ho hp x hx
  obtain ⟨A,hA,he⟩ := D.dualForm_primitive L p ho hp hx
  exact ((smooth_ext hA).congr_of_eventuallyEq he).contDiffWithinAt

theorem dual_closed : ClosedTwo (D.dualForm L) := by
  intro n p U ho hp x hx
  obtain ⟨A,hA,he⟩ := D.dualForm_primitive L p ho hp hx
  rw [he.extDeriv_eq]
  exact extDeriv_extDeriv_apply hA (by simp [minSmoothness]; infer_instance)

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
