import ComplexFiberBundle.Geometry.HodgeVariation.ReductionCoordinateGerms
import ComplexFiberBundle.Geometry.HodgeVariation.HolomorphicPrincipalDivision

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


variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace ReductionFrames

theorem holomorphic {u : FixedTensor ι E Z} (V : ReductionFrames A j u.J L R)
    (pr : Principal A D H) (hc : ComplexSemisimple H e) (hp : fixedPair A H e F u) :
    V.Holomorphic H := by
  intro i l x hi hl k h
  let z := j.e k x
  let s := V.σ i ∘ (j.e k).symm
  let r := V.σ l ∘ (j.e k).symm
  let g := fun w => (V.change i l ((j.e k).symm w) : G)
  let t := fun w => A.R (g w) (s w)
  have hz : z ∈ (j.e k).target := (j.e k).map_source h
  have hx : (j.e k).symm z = x := (j.e k).left_inv h
  have h₁ : (j.e k).symm z ∈ V.U i := hx.symm ▸ hi
  have h₂ : (j.e k).symm z ∈ V.U l := hx.symm ▸ hl
  have hg : RealGroupAt H g z := V.change_differentiable pr hc i l k hz h₁ h₂
  have he : t =ᶠ[𝓝 z] r := by
    filter_upwards [(j.e k).continuousAt_symm hz
      (((V.op i).inter (V.op l)).mem_nhds ⟨h₁,h₂⟩)] with w hw
    exact V.change_apply pr i l _ hw.1 hw.2
  apply hp.holomorphic_division pr hc s g hg (V.section_continuous i k hz h₁)
    ((V.sec i k).2.2.2 z ⟨hz,h₁⟩)
  intro t' a ha
  have hm : r z ∈ (A.c a).source := he.self_of_nhds ▸ (show t z ∈ (A.c a).source from ha)
  obtain ⟨hr,hd⟩ := (V.sec l k).2.2.2 z ⟨hz,h₂⟩ a hm
  have ef := he.fun_comp (A.c a)
  refine ⟨hr.congr_of_eventuallyEq ef,?_⟩
  intro v
  change fderiv ℝ (A.c a ∘ t) z (Complex.I * v) =
    u.J a (A.c a (t z)) (fderiv ℝ (A.c a ∘ t) z v)
  rw [ef.fderiv_eq,he.self_of_nhds]
  exact hd v

end ReductionFrames

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
