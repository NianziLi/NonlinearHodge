import ComplexFiberBundle.Geometry.HodgeVariation.ReductionCharacterLine
import ComplexFiberBundle.Geometry.HodgeVariation.SectionOrderChange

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

theorem read_chart_order (i k : κ) {z : ℂ} (hz : z ∈ (j.e i).target)
    (hk : (j.e i).symm z ∈ (j.e k).source) :
    AnalyticAt ℂ (j.e k ∘ (j.e i).symm) z := by
  let f := (j.e i).symm.trans (j.e k)
  have hd : DifferentiableOn ℂ f f.source := by
    intro w hw
    have h := j.compatible i k _ ((j.e i).map_target hw.1) hw.2
    rw [(j.e i).right_inv hw.1] at h
    exact h.differentiableWithinAt
  exact hd.analyticAt (f.open_source.mem_nhds ⟨hz,hk⟩)

namespace ReductionFrames

variable (V : ReductionFrames A j J L R)

/-- Scalar on the total space representing a meromorphic section of
the associated line. The values off the reduction play no role. -/
def sectionScalar (χ : L →* Units ℂ) (f : X → X → ℂ) (p : P) : ℂ :=
  (χ (V.ratio (A.π p) p) : ℂ)⁻¹ * f (A.π p) (A.π p)

omit [IsTopologicalGroup G] in
theorem sectionScalar_apply (pr : Principal A D H) (χ : L →* Units ℂ)
    (f : X → X → ℂ) (hf : ∀ i l x, x ∈ V.U i → x ∈ V.U l →
      f i x = (χ (V.change i l x) : ℂ) * f l x)
    (i x : X) (hi : x ∈ V.U i) (a : L) :
    V.sectionScalar χ f (A.R a.val (V.σ i x)) = (χ a : ℂ)⁻¹ * f i x := by
  have he : A.π (A.R a.val (V.σ i x)) = x :=
    ((A.fibers _ _).mpr ⟨a.val,rfl⟩).symm.trans (V.points pr i x hi).2
  have ha : A.R a.val (V.σ i x) = A.R (V.change x i x * a).val (V.σ x x) := by
    rw [Subgroup.coe_mul,← pr.act,V.change_apply pr x i x (V.mem x) hi]
  unfold sectionScalar
  rw [he,ha,V.ratio_apply pr x x (V.mem x),hf x i x (V.mem x) hi,map_mul,
    Units.val_mul,mul_inv_rev,mul_assoc,inv_mul_cancel_left₀ (Units.ne_zero _)]

omit [IsTopologicalGroup G] in
theorem sectionScalar_equivariant (pr : Principal A D H) (χ : L →* Units ℂ)
    (f : X → X → ℂ) (hf : ∀ i l x, x ∈ V.U i → x ∈ V.U l →
      f i x = (χ (V.change i l x) : ℂ) * f l x) (p : P) (hp : p ∈ R) (a : L) :
    V.sectionScalar χ f (A.R a.val p) = (χ a : ℂ)⁻¹ * V.sectionScalar χ f p := by
  obtain ⟨b,hb⟩ := (V.fibers _ _ (V.mem (A.π p)) p).mp ⟨hp,rfl⟩
  have hb' : A.R (b*a).val (V.σ (A.π p) (A.π p)) = A.R a.val p := by
    rw [Subgroup.coe_mul,← pr.act,hb]
  rw [← hb',V.sectionScalar_apply pr χ f hf _ _ (V.mem _),map_mul,Units.val_mul,
    mul_inv_rev,mul_assoc]
  exact congrArg ((χ a : ℂ)⁻¹ * ·) (by
    have h := V.sectionScalar_apply pr χ f hf _ _ (V.mem (A.π p)) b
    rw [hb] at h
    exact h.symm)

end ReductionFrames

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
