import ComplexFiberBundle.Geometry.HodgeVariation.DolbeaultGroupCharts
import ComplexFiberBundle.Geometry.HodgeVariation.TangentSemisimple

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry MultiComplexRegularity
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts
open OrbitDefect
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open NzLean.Algebra.SemisimpleAdjointCovering
open ComplexFiberBundle.Algebra.LieGroups.CartanConjugation

variable {G : Type} [Group G] [TopologicalSpace G] (L : LieCharts G)
local notation "V" => Coord L.dim

/-- The chart formula for the adjoint map is the actual tangent map of
conjugation, since the latter fixes the identity. -/
theorem dolbeaultAdjoint (g : G) :
    letI := L.charts
    adjointAt L.dolbeaultCharts 1 g = chartD V V (conjBy g) 1 := by
  let := L.charts
  have := L.analytic
  have hc : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,V) ∞ (fun _ : G => g) 1 := contMDiffAt_const
  have hi : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,V) ∞ (id : G → G) 1 := contMDiffAt_id
  have h : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,V) (conjBy g) 1 :=
    (((hc.mul hi).mul hc.inv).mdifferentiableAt (by simp))
  have d := h.hasMFDerivAt.2
  change HasFDerivWithinAt
    (fun z => L.coord (g * 1 * g⁻¹) (g * (L.coord 1).symm z * g⁻¹))
    (chartD V V (conjBy g) 1) (Set.range (@id V)) (L.coord 1 1) at d
  rw [Set.range_id,hasFDerivWithinAt_univ,mul_one,mul_inv_cancel] at d
  exact d.fderiv

variable [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G]

/-- Differentiating the evaluated adjoint in the original identity chart
recovers the canonical group Lie bracket with no change of basis. -/
theorem dolbeaultSemisimpleBracket (ss : SemisimpleGroup G) :
    SemisimpleBracket (tangentBracket L.dolbeaultCharts 1) := by
  let := L.charts
  have := L.analytic
  have := L.countable
  let M := L.manifold
  let : Group M.carrier := inferInstanceAs (Group G)
  let : LieGroup 𝓘(ℂ,M.model) ⊤ M.carrier := L.analytic
  let : ConnectedSpace M.carrier := inferInstanceAs (ConnectedSpace G)
  have hss : SemisimpleAtIdentity M :=
    semisimpleIdentity M (show Semisimple V G from tangentSemisimple ss)
  obtain ⟨F,B,hF,hB,hF',hd,_⟩ := adjointCovering M hss
  have adj (g : G) : adjointAt L.dolbeaultCharts 1 g = F g := by
    rw [hF]
    exact L.dolbeaultAdjoint g
  have d : HasFDerivAt (fun z => F ((L.coord 1).symm z)) B (L.coord 1 1) := by
    have hF := (hF' 1).hasMFDerivAt
    rw [hd] at hF
    have h : HasFDerivWithinAt (fun z => F ((L.coord 1).symm z)) B
        (Set.range (@id V)) (L.coord 1 1) := hF.2
    rw [Set.range_id] at h
    exact hasFDerivWithinAt_univ.mp h
  let A := GroupLieAlgebra 𝓘(ℂ,M.model) M.carrier
  let i : V → A := fun u => u
  have eq : tangentBracket L.dolbeaultCharts 1 = fun x y => (⁅i x,i y⁆ : A) := by
    funext x y
    unfold tangentBracket
    simp_rw [adj]
    have dy := (ContinuousLinearMap.apply ℂ V y).hasFDerivAt.comp (L.coord 1 1) d
    exact (DFunLike.congr_fun dy.fderiv x).trans (hB (i x) (i y))
  rw [eq]
  exact ⟨fun x y z => add_lie (i x) (i y) (i z),
    fun x y z => lie_add (i x) (i y) (i z), fun x => lie_self (i x),
    fun x y z => leibniz_lie (i x) (i y) (i z),fun t x y => lie_smul t (i x) (i y),
    hss⟩

/-- The alternating-form and stability calculations use the same complex
semisimple group as the de Rham family, with its prescribed coordinates. -/
theorem complexSemisimple (ss : SemisimpleGroup G) :
    ComplexSemisimple L.dolbeaultCharts (1 : G) :=
  ⟨L.mem 1,L.dolbeaultChange,L.dolbeaultMul,L.dolbeaultInv,L.dolbeaultSemisimpleBracket ss⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts
