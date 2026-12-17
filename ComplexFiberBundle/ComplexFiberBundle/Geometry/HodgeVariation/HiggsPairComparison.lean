import ComplexFiberBundle.Geometry.HodgeVariation.HiggsPrincipalComparison
import ComplexFiberBundle.Geometry.Energy.QuadraticInvariantFirstJet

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

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable {j : CurveAtlas S κ} [IsTopologicalGroup G] {Q : Parameter}

set_option maxHeartbeats 2400000

namespace FramedAtlas
open BundleTypes
open ComplexSemisimple
variable (U : FramedAtlas A j H u) (pr : Principal A D H)

open scoped Classical

def table (i : κ) (z : ℂ) := if z ∈ (j.e i).target then U.φ i z else 0

omit [Group G] [IsTopologicalGroup G] in
theorem table_eq {i : κ} {z : ℂ} (hz : z ∈ (j.e i).target) :
    U.table i z = U.φ i z := by simp [table,hz]

variable [FiniteDimensional ℂ Z] {n : ℕ}

omit [Group G] [IsTopologicalGroup G] in
theorem table_hol (i : κ) (z : ℂ) (hz : z ∈ (j.e i).target)
    (l : Z →ₗ[ℂ] ℂ) : DifferentiableAt ℂ (fun w => l (U.table i w)) z := by
  apply (l.toContinuousLinearMap.differentiableAt.comp z (U.hol i z hz)).congr_of_eventuallyEq
  filter_upwards [(j.e i).open_target.mem_nhds hz] with w hw
  exact congrArg l (U.table_eq hw)

omit [Group G] [IsTopologicalGroup G] in
theorem table_smooth (i : κ) (z : ℂ) (hz : z ∈ (j.e i).target)
    (l : Z →ₗ[ℂ] ℂ) : ContDiffAt ℝ ∞ (fun w => l (U.table i w)) z := by
  have h : AnalyticAt ℂ (fun w => l (U.table i w)) z := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [(j.e i).open_target.mem_nhds hz] with w hw
    exact U.table_hol i w hw l
  exact h.contDiffAt.restrict_scalars ℝ

omit [FiniteDimensional ℂ Z] in
theorem table_glue (hc : ComplexSemisimple H e) (hu : fixedPair A H e F u)
    (i k : κ) (x : S) (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    U.table i (j.e i x) = (j.jac i k x) •
      adjointAt H e (U.ratio pr i (U.sectionAt k x)) (U.table k (j.e k x)) := by
  let g := U.ratio pr i (U.sectionAt k x)
  have he : A.R g (U.σ i (j.e i x)) =
      (U.σ k ∘ j.e k ∘ (j.e i).symm) (j.e i x) := by
    have hk' := U.projects k x hk
    have hp : A.π (U.sectionAt k x) ∈ (j.e i).source := by rw [hk']; exact hi
    have hg := U.recover pr i (U.sectionAt k x) hp
    rw [hk'] at hg
    rw [Function.comp_apply,Function.comp_apply,(j.e i).left_inv hi]
    exact hg
  have hs := U.frame i _ ((j.e i).map_source hi)
  have ht := (U.frame k _ ((j.e k).map_source hk)).reparam (j := j) hi hk
  have heq := hs.adjoint pr hc hu ht he
  rw [U.table_eq ((j.e i).map_source hi),U.table_eq ((j.e k).map_source hk),
    ← map_smul,heq]
  symm
  simpa only [inv_inv] using hc.adjoint_inverse g⁻¹ (U.φ i (j.e i x))

def asPair (U : FramedAtlas A j H u) (pr : Principal A D H)
    (hc : ComplexSemisimple H e) (hu : fixedPair A H e F u) (B : Module.Basis (Fin n) ℂ Z) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    ComplexFiberBundle.Geometry.Energy.HiggsJets.FixedPair (U.asPrincipal pr hc B) := by
  letI := hc.chartRing
  letI := hc.chartAlgebra
  refine ⟨U.table,⟨fun i z hz => by simp [table,hz],?_⟩,?_⟩
  · intro x
    refine ⟨fun i hi l => U.table_smooth i _ ((j.e i).map_source hi) l,?_⟩
    intro i k hi hk
    change U.table i (j.e i x) = (j.jac i k x) •
      (hc.groupFrame B).Ad (U.ratio pr i (U.sectionAt k x)) (U.table k (j.e k x))
    rw [hc.groupFrame_adj]
    exact U.table_glue pr hc hu i k x hi hk
  · intro x i hi l
    exact U.table_hol i _ ((j.e i).map_source hi) l

end FramedAtlas
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
