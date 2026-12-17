import ComplexFiberBundle.Geometry.KahlerFibrations.LieFrameCore

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {𝕜 B E S X Y H F : Type} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace X] [TopologicalSpace Y]
  [Group F] [Group H] [TopologicalSpace H] [ChartedSpace E H]
  {ρ : F →* (Y ≃ₜ Y)} {f : X → S} {A : FrameAtlas ρ f}

namespace LieFrames
variable (D : LieFrames 𝕜 B E H A)
local notation "IB" => 𝓘(𝕜,B)
local notation "J" => 𝓘(𝕜,E)
local notation "M" => 𝓘(𝕜,B × E)
local notation "U" => ModelWithCorners.prod 𝓘(𝕜,B) (𝓘(𝕜,E))

variable [LieGroup 𝓘(𝕜,E) ∞ H]

omit [LieGroup 𝓘(𝕜,E) ∞ H] in
theorem move_base (p : D.Total) (u : H) : D.base (D.move p u) = D.base p := rfl

omit [LieGroup 𝓘(𝕜,E) ∞ H] in
theorem move_coord (i : S) (p : D.Total) (hp : D.base p ∈ A.U i) (u : H) :
    D.coord i (D.move p u) = D.coord i p * u := by
  change D.e.symm (A.fiberCoord i (A.act p.frame (D.e u))) = _
  rw [A.fiberCoord_act _ _ hp,map_mul,D.e.symm_apply_apply]
  rfl

omit [LieGroup 𝓘(𝕜,E) ∞ H] in
theorem extend_coord (i : S) (p : D.Total) (hp : D.base p ∈ A.U i) :
    (D.product i).symm (D.base p,D.coord i p) = p :=
  (D.product i).left_inv hp

theorem smooth_move :
    ContMDiff (ModelWithCorners.prod M J) M ∞ (fun w : D.Total × H => D.move w.1 w.2) := by
  intro z
  let i := D.base z.1
  have h : ContMDiffAt (ModelWithCorners.prod M J) U ∞
      (fun w : D.Total × H => (D.base w.1,D.coord i w.1 * w.2)) z := by
    have h := (D.smooth_product_center z.1).comp z
      (show ContMDiffAt (ModelWithCorners.prod M J) M ∞ Prod.fst z from contMDiffAt_fst)
    exact h.fst.prodMk (h.snd.mul contMDiffAt_snd)
  apply ((D.smooth_inverse i (D.base z.1,D.coord i z.1 * z.2)
    (A.hcover i)).comp z h).congr_of_eventuallyEq
  filter_upwards [((D.smooth_base.continuous.comp continuous_fst).tendsto z).eventually
    ((A.hU i).mem_nhds (A.hcover _))] with w hw
  change D.move w.1 w.2 = (D.product i).symm (D.base w.1,D.coord i w.1 * w.2)
  rw [← D.move_coord i w.1 hw]
  exact (D.extend_coord i (D.move w.1 w.2) hw).symm

def sectionAt (i s : S) := (D.product i).symm (s,1)

omit [LieGroup 𝓘(𝕜,E) ∞ H] in
theorem section_base (i s : S) (hs : s ∈ A.U i) : D.base (D.sectionAt i s) = s :=
  D.product_base i (s,1) hs

theorem section_reg (i s : S) (hs : s ∈ A.U i) :
    ContMDiffAt IB M ∞ (D.sectionAt i) s :=
  (D.smooth_inverse i (s,1) hs).comp s (contMDiffAt_id.prodMk contMDiffAt_const)

omit [LieGroup 𝓘(𝕜,E) ∞ H] in
theorem section_coord (i s : S) (hs : s ∈ A.U i) : D.coord i (D.sectionAt i s) = 1 :=
  congrArg Prod.snd ((D.product i).right_inv (x := (s,1)) ⟨hs,mem_univ _⟩)

omit [LieGroup 𝓘(𝕜,E) ∞ H] in
theorem section_ev (i s : S) (hs : s ∈ A.U i) (y : Y) :
    D.ev (D.sectionAt i s,y) = A.j i s y := by
  change D.ev ((D.product i).symm (s,1),y) = _
  rw [D.product_ev i (s,1) hs]
  simp

omit [LieGroup 𝓘(𝕜,E) ∞ H] in
theorem section_move (i : S) (p : D.Total) (hp : D.base p ∈ A.U i) :
    D.move (D.sectionAt i (D.base p)) (D.coord i p) = p := by
  have hn : D.base (D.sectionAt i (D.base p)) ∈ A.U i := by
    rw [D.section_base i _ hp]; exact hp
  refine (D.product i).injOn (show D.move (D.sectionAt i (D.base p)) (D.coord i p) ∈ (D.product i).source from hn) hp ?_
  exact Prod.ext (D.section_base i _ hp) (by
    change D.coord i (D.move _ _) = D.coord i p
    rw [D.move_coord i _ hn,D.section_coord i _ hp,one_mul])

/-- The regular principal atlas on the Lie manifold of frames. -/
def principal : PrincipalAtlas 𝕜 B E (B × E) S H D.Total := by
  refine ⟨D.base,fun z => D.move z.1 z.2,D.smooth_base,D.smooth_move,?_,?_,D.move_base,?_,?_⟩
  · intro p
    change Total.mk (A.act p.frame (D.e 1)) = p
    rw [map_one,A.act_one]
  · intro p g k
    change Total.mk (A.act (A.act p.frame (D.e g)) (D.e k)) =
      Total.mk (A.act p.frame (D.e (g*k)))
    rw [map_mul,A.act_mul]
  · intro p q hp
    obtain ⟨u,hu⟩ := A.transitive p.frame q.frame hp
    refine ⟨D.e.symm u,?_,?_⟩
    · change Total.mk (A.act p.frame (D.e (D.e.symm u))) = q
      rw [D.e.apply_symm_apply,hu]
    · intro w hw
      apply D.e.injective
      rw [D.e.apply_symm_apply]
      exact A.free p.frame ((congrArg Total.frame hw).trans hu.symm)
  · intro i
    refine ⟨A.U i,D.sectionAt i,D.coord i,A.hU i,A.hcover i,?_,?_⟩
    · intro s hs
      refine ⟨D.section_base i _ hs,D.section_reg i _ hs,fun u => ?_⟩
      have hb : D.base (D.sectionAt i s) ∈ A.U i := by
        rw [D.section_base i _ hs]; exact hs
      rw [D.move_coord _ _ hb,D.section_coord i _ hs,one_mul]
    · intro p hp
      exact ⟨D.section_move i p hp,(D.smooth_product i p hp).snd⟩

end LieFrames
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
