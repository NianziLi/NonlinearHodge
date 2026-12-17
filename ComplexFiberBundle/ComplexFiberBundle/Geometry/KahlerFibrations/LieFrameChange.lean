import ComplexFiberBundle.Geometry.KahlerFibrations.LieFrameEvaluation

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

namespace LieFrames
variable {S X Y H J B E K F W : Type}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group H] [TopologicalSpace H] [ChartedSpace E H]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [Group F] [Group W] {ρ : F →* (Y ≃ₜ Y)} {τ : W →* (Y ≃ₜ Y)}
  {f : X → S} {A : FrameAtlas ρ f} {V : FrameAtlas τ f}
  (D : LieFrames ℂ B E H A) (R : LieFrames ℝ B K J V)

/-- The right factor in the change of principal frame along a reduction. -/
structure Change (D : LieFrames ℂ B E H A) (R : LieFrames ℝ B K J V) where
  hom : J →* H
  smooth : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,E) ∞ (fun k => hom k)
  action : ∀ k y, ρ (D.e (hom k)) y = τ (R.e k) y
  sub : ∀ i, V.U i ⊆ A.U i
  a : S → S → H
  reg : ∀ i, ∀ s ∈ V.U i, ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ (a i) s
  eqn : ∀ i, ∀ s ∈ V.U i, ∀ y, A.j i s (ρ (D.e (a i s)) y) = V.j i s y

variable {D R}
namespace Change
variable (C : Change D R)
local notation "IR" => 𝓘(ℝ,B × K)
local notation "IP" => 𝓘(ℝ,B × E)

def liftAt (i : S) (p : R.Total) : D.Total :=
  (D.product i).symm (R.base p,C.a i (R.base p) * C.hom (R.coord i p))

theorem lift_base (i : S) (p : R.Total) (hp : R.base p ∈ V.U i) :
    D.base (C.liftAt i p) = R.base p :=
  D.product_base i (R.base p,C.a i (R.base p) * C.hom (R.coord i p)) (C.sub i hp)

theorem lift_ev (i : S) (p : R.Total) (hp : R.base p ∈ V.U i) (y : Y) :
    D.ev (C.liftAt i p,y) = R.ev (p,y) := by
  unfold liftAt
  rw [D.product_ev i (R.base p,C.a i (R.base p) * C.hom (R.coord i p)) (C.sub i hp)]
  simp only [map_mul,Homeomorph.mul_apply,C.action,C.eqn i _ hp]
  exact (R.move_ev_coord i p hp y).symm

def inc (p : R.Total) : D.Total := C.liftAt (R.base p) p

theorem base_inc (p : R.Total) : D.base (C.inc p) = R.base p :=
  C.lift_base _ _ (V.hcover _)

theorem ev_inc (p : R.Total) (y : Y) : D.ev (C.inc p,y) = R.ev (p,y) :=
  C.lift_ev _ _ (V.hcover _) y

theorem inc_injective : Function.Injective C.inc := by
  intro p q h
  apply R.frame_ext
  · rw [← C.base_inc p,← C.base_inc q,h]
  · intro y
    rw [← C.ev_inc p,← C.ev_inc q,h]

theorem inc_move (p : R.Total) (k : J) :
    C.inc (R.move p k) = D.move (C.inc p) (C.hom k) := by
  apply D.frame_ext
  · rw [C.base_inc,R.move_base,D.move_base,C.base_inc]
  · intro y
    rw [C.ev_inc,R.move_ev,D.move_ev,C.ev_inc,C.action]

private theorem real_at {U T M N : Type}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup T] [NormedSpace ℂ T]
    [TopologicalSpace M] [ChartedSpace U M] [TopologicalSpace N] [ChartedSpace T N]
    {g : M → N} {x : M}
    (h : ContMDiffAt 𝓘(ℂ,U) 𝓘(ℂ,T) ∞ g x) :
    ContMDiffAt 𝓘(ℝ,U) 𝓘(ℝ,T) ∞ g x := by
  rw [contMDiffAt_iff] at h ⊢
  exact ⟨h.1,h.2.restrict_scalars ℝ⟩

theorem inc_smooth [LieGroup 𝓘(ℂ,E) ∞ H] [LieGroup 𝓘(ℝ,K) ∞ J] : ContMDiff IR IP ∞ C.inc := by
  intro p
  let i := R.base p
  let b := fun w : R.Total => C.a i (R.base w)
  let c := fun w : R.Total => C.hom (R.coord i w)
  have hs : ContMDiffAt IR 𝓘(ℝ,E) ∞ b p :=
    (C.reg i i (V.hcover i)).comp p (R.smooth_base p)
  have hc : ContMDiffAt IR 𝓘(ℝ,E) ∞ c p :=
    (C.smooth _).comp p (R.smooth_product_center p).snd
  have hm : ContMDiff ((𝓘(ℝ,E)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun z : H × H => z.1 * z.2) := by
    let : ChartedSpace (E × E) (H × H) := prodChartedSpace E H E H
    rw [← modelWithCornersSelf_prod]
    intro x
    apply real_at
    rw [modelWithCornersSelf_prod]
    exact contMDiff_mul 𝓘(ℂ,E) ∞ x
  have hpair : ContMDiffAt IR ((𝓘(ℝ,B)).prod 𝓘(ℝ,E)) ∞
      (fun w => (R.base w,b w * c w)) p :=
    (R.smooth_base p).prodMk ((hm _).comp p (hs.prodMk hc))
  have hu : ContMDiffAt ((𝓘(ℝ,B)).prod 𝓘(ℝ,E)) IP ∞
      (D.product i).symm (R.base p,b p * c p) := by
    let : ChartedSpace (B × E) (S × H) := prodChartedSpace B S E H
    rw [← modelWithCornersSelf_prod]
    apply real_at
    rw [modelWithCornersSelf_prod]
    exact D.smooth_inverse _ _ (C.sub i (V.hcover i))
  apply (hu.comp p hpair).congr_of_eventuallyEq
  filter_upwards [(R.smooth_base.continuous.tendsto p).eventually
    ((V.hU i).mem_nhds (V.hcover _))] with q hq
  change C.inc q = C.liftAt i q
  exact D.frame_ext ((C.base_inc q).trans (C.lift_base i q hq).symm)
    (fun y => (C.ev_inc q y).trans (C.lift_ev i q hq y).symm)

end Change
end LieFrames
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
