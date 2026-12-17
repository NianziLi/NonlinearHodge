import ComplexFiberBundle.Geometry.HodgeVariation.ReductionFrameCocycle
import ComplexFiberBundle.Geometry.HodgeVariation.HolLine

noncomputable section

open Filter Set Topology
open scoped ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable {P E X κ ι κ₀ : Type*} [TopologicalSpace P] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Atlas P E X G ι} {j : CurveAtlas X κ} {D : Charts X (Fin 2 → ℝ) κ₀}
  {J : ι → E → E →L[ℝ] E} {L : Subgroup G} {R : Set P}


open ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

namespace ReductionFrames

variable (V : ReductionFrames A j J L R)

/-- The transitions of the local sections are holomorphic in the ambient
group. This condition does not refer to the character or its degree. -/
def Holomorphic (H : Charts G Z η) : Prop :=
  ∀ i l x, x ∈ V.U i → x ∈ V.U l → ∀ k, x ∈ (j.e k).source →
    GroupAt H (fun z => (V.change i l ((j.e k).symm z) : G)) (j.e k x)

variable [FiniteDimensional ℂ Z]

theorem transition_analytic (hV : V.Holomorphic H) {χ : L →* Units ℂ}
    (hχ : ParabolicDeterminant H e L χ)
    (i l x : X) (hi : x ∈ V.U i) (hl : x ∈ V.U l)
    (k : κ) (hk : x ∈ (j.e k).source) (h : ComplexSemisimple H e) :
    AnalyticAt ℂ (fun z => (χ (V.change i l ((j.e k).symm z)) : ℂ)) (j.e k x) := by
  let f := fun z => (χ (V.change i l ((j.e k).symm z)) : ℂ)
  have hm := (j.e k).map_source hk
  have hv : (j.e k).symm (j.e k x) ∈ V.U i ∩ V.U l := by
    rw [(j.e k).left_inv hk]
    exact ⟨hi,hl⟩
  have hd : ∀ᶠ z in 𝓝 (j.e k x), DifferentiableAt ℂ f z := by
    filter_upwards [(j.e k).open_target.mem_nhds hm,
      (j.e k).continuousAt_symm hm (((V.op i).inter (V.op l)).mem_nhds hv)] with z hz hzl
    have hg := hV i l _ hzl.1 hzl.2 k ((j.e k).map_target hz)
    rw [(j.e k).right_inv hz] at hg
    exact hχ.hol h hg
  obtain ⟨W,hW,ho,hm⟩ := _root_.mem_nhds_iff.mp hd
  exact (show DifferentiableOn ℂ f W from fun z hz =>
    (show DifferentiableAt ℂ f z from hW hz).differentiableWithinAt).analyticAt (ho.mem_nhds hm)

variable [ChartedSpace ℂ X]

/-- The actual line bundle of the adjoint subgroup determinant. -/
def line (pr : Principal A D H) (h : ComplexSemisimple H e)
    (ca : ∀ x, ∃ k, chartAt ℂ x = j.e k) (hV : V.Holomorphic H) :
    HolLine X X where
  U := V.U
  op := V.op
  cover x := ⟨x,V.mem x⟩
  g i l x := h.determinantCharacter L (V.change i l x)
  nonzero _ _ _ _ _ := Units.ne_zero _
  cocycle i l m x hi hl hm := by
    exact congrArg Units.val ((map_mul _ _ _).symm.trans
      (congrArg (h.determinantCharacter L) (V.cocycle pr i l m x hi hl hm)))
  hol i l x hi hl := by
    obtain ⟨k,hk⟩ := ca x
    rw [hk]
    have hm : x ∈ (j.e k).source := by rw [← hk]; exact mem_chart_source _ _
    exact V.transition_analytic hV (h.determinantCharacter_spec L) i l x hi hl k hm h

end ReductionFrames

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
