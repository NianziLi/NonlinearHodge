import ComplexFiberBundle.Geometry.HodgeVariation.HiggsConfigurationHamiltonian
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsHilbertEvaluation

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {P E S G ι κ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {c : κ → OpenPartialHomeomorph S ℂ}
  {H : Charts G Z η} {e : η} {u v : FixedTensor ι E Z}
  {σ τ : ℂ → P} {z : ℂ} {a b : Z} {d : OpenPartialHomeomorph S ℂ}

variable {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
set_option maxHeartbeats 2400000

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open Metric
open scoped Classical

variable {j : CurveAtlas S κ} {k : κ} {i : ι}

variable [FiniteDimensional ℂ Z]

/-- The smooth model of the total space has finite dimension, using
the actual kernel of the projection and the infinitesimal action. -/
theorem total_finite (pr : Principal A D H) (hc : ComplexSemisimple H e)
    {p : P} (hi : p ∈ (A.c i).source) : FiniteDimensional ℝ E := by
  obtain ⟨l,hl⟩ := D.cover (A.π p)
  let L := (fderiv ℝ ((D.c l) ∘ A.π ∘ (A.c i).symm) (A.c i p)).toLinearMap
  let K := LinearMap.ker L
  let T := (infinitesimal A H e i p).toLinearMap
  have h : K ≤ LinearMap.range T := by
    intro w hw
    obtain ⟨v,hv⟩ := (vertical_iff_infinitesimal pr hc hi hl w).mp hw
    exact ⟨v,hv.symm⟩
  let : FiniteDimensional ℝ K :=
    FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)
  obtain ⟨B,hB⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  apply FiniteDimensional.of_injective (L.prod B)
  intro x y hxy
  have hw : x-y ∈ K := by
    change L (x-y) = 0
    rw [map_sub,sub_eq_zero]
    exact congrArg Prod.fst hxy
  have h' : B (x-y) = (⟨x-y,hw⟩ : K) := DFunLike.congr_fun hB ⟨x-y,hw⟩
  have hv : B x = B y := congrArg Prod.snd hxy
  rw [map_sub,hv,sub_self] at h'
  exact sub_eq_zero.mp (congrArg Subtype.val h'.symm)

omit [FiniteDimensional ℂ Z] in
theorem adapted_complete [FiniteDimensional ℝ E] {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℝ B]
    {K : ι → B × E → B →L[ℝ] E} {J : ι → B × E → E →L[ℝ] E}
    {Φ : ι → B × E → E →L[ℝ] Z} {x : B × E}
    (C : AdaptedChart F K J Φ i x) : CompleteSpace F := by
  have hd := (C.smooth.contDiffAt (C.chart.open_source.mem_nhds C.mem)).differentiableAt
    (by simp)
  have he := (C.inverseSmooth.contDiffAt (C.chart.open_target.mem_nhds
    (C.chart.map_source C.mem))).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ C.chart (C.chart.symm (C.chart x)) := by
    rw [C.chart.left_inv C.mem]
    exact hd
  have a := hd'.hasFDerivAt.comp (C.chart x) he.hasFDerivAt
  have b := a.unique ((hasFDerivAt_id (𝕜 := ℝ) (C.chart x)).congr_of_eventuallyEq (by
    filter_upwards [C.chart.open_target.mem_nhds (C.chart.map_source C.mem)] with q hq
    exact C.chart.right_inv hq))
  let : FiniteDimensional ℝ (B × F) := FiniteDimensional.of_surjective
    (fderiv ℝ C.chart (C.chart.symm (C.chart x))).toLinearMap
    (fun v => ⟨fderiv ℝ C.chart.symm (C.chart x) v, DFunLike.congr_fun b v⟩)
  let : FiniteDimensional ℝ F := FiniteDimensional.of_surjective
    (LinearMap.snd ℝ B F) (fun v => ⟨(0,v),rfl⟩)
  exact FiniteDimensional.completeSpace ℝ _

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
