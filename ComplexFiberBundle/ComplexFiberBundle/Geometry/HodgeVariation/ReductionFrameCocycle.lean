import ComplexFiberBundle.Geometry.HodgeVariation.HolomorphicReductionFrames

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


namespace ReductionFrames

variable (V : ReductionFrames A j J L R)

omit [IsTopologicalGroup G] [TopologicalSpace G] in
theorem fibers (i x : X) (h : x ∈ V.U i) (p : P) :
    p ∈ R ∧ A.π p = x ↔ ∃ g : L, A.R (g : G) (V.σ i x) = p := by
  obtain ⟨k,hk⟩ := j.cover x
  have hm : j.e k x ∈ (j.e k).target ∩ (j.e k).symm ⁻¹' V.U i :=
    ⟨(j.e k).map_source hk,by simpa only [mem_preimage,(j.e k).left_inv hk] using h⟩
  simpa only [Function.comp_apply,(j.e k).left_inv hk] using (V.sec i k).2.2.1 _ hm p

def ratio (i : X) (p : P) : L := by
  classical
  exact if h : ∃ g : L, A.R (g : G) (V.σ i (A.π p)) = p then h.choose else 1

def change (i k x : X) : L := V.ratio i (V.σ k x)

variable (pr : Principal A D H)
include pr
omit [IsTopologicalGroup G] in
theorem points (i x : X) (h : x ∈ V.U i) : V.σ i x ∈ R ∧ A.π (V.σ i x) = x :=
  (V.fibers i x h _).mpr ⟨1,pr.unit _⟩

omit [IsTopologicalGroup G] in
theorem unique {p : P} {a b : L} (h : A.R a.val p = A.R b.val p) : a = b := by
  apply Subtype.ext
  exact mul_inv_eq_one.mp (pr.free _ _ (by
    rw [← pr.act,h,pr.act,mul_inv_cancel,pr.unit]))

omit [IsTopologicalGroup G] in
theorem ratio_apply (i x : X) (hx : x ∈ V.U i) (g : L) : V.ratio i (A.R g.val (V.σ i x)) = g := by
  have he : A.π (A.R g.val (V.σ i x)) = x := by
    exact ((A.fibers _ _).mpr ⟨g.val,rfl⟩).symm.trans (V.points pr i x hx).2
  unfold ratio
  have hh : ∃ b : L, A.R (b : G) (V.σ i (A.π (A.R g.val (V.σ i x)))) = A.R g.val (V.σ i x) :=
    ⟨g,by rw [he]⟩
  rw [dite_eq_left hh]
  exact unique pr (p := V.σ i (A.π (A.R g.val (V.σ i x)))) (hh.choose_spec.trans (by rw [he]))

omit [IsTopologicalGroup G] in
theorem change_apply (i k x : X) (hi : x ∈ V.U i) (hk : x ∈ V.U k) :
    A.R (V.change i k x).val (V.σ i x) = V.σ k x := by
  obtain ⟨a,ha⟩ := (V.fibers i x hi _).mp (V.points pr k x hk)
  rw [change,← ha,V.ratio_apply pr i x hi]

omit [IsTopologicalGroup G] in
theorem cocycle (i k l x : X) (hi : x ∈ V.U i) (hk : x ∈ V.U k) (hl : x ∈ V.U l) :
    V.change i k x * V.change k l x = V.change i l x := by
  apply unique pr (p := V.σ i x)
  rw [Subgroup.coe_mul,← pr.act,V.change_apply pr i k x hi hk,V.change_apply pr k l x hk hl,
    V.change_apply pr i l x hi hl]

end ReductionFrames

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
