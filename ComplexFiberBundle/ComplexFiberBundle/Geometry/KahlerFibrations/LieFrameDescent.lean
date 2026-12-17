import ComplexFiberBundle.Geometry.KahlerFibrations.LieFrameAction
import ComplexFiberBundle.Geometry.KahlerFibrations.LieFrameEvaluation
import ComplexFiberBundle.Geometry.KahlerFibrations.LieFrameChange

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction

namespace LieFrames
variable {S G X : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
  {Y F W : Type} [TopologicalSpace Y] [Group F] [Group W]
  {ρ : F →* (Y ≃ₜ Y)} {τ : W →* (Y ≃ₜ Y)}
  {f : X.carrier → S.carrier} {U : FrameAtlas ρ f} {V : FrameAtlas τ f}
  (D : LieFrames ℂ S.model G.model G.carrier U)

abbrev complexTotal : ComplexManifold.{0} := by
  let : LocallyCompactSpace S.carrier := ChartedSpace.locallyCompactSpace S.model S.carrier
  exact { carrier := D.Total
          model := S.model × G.model
          smoothAtlas := D.manifold_complex }

private theorem real_at {E T M N : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup T] [NormedSpace ℂ T]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace T N]
    {g : M → N} {x : M}
    (h : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,T) ∞ g x) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,T) ∞ g x := by
  rw [contMDiffAt_iff] at h ⊢
  exact ⟨h.1,h.2.restrict_scalars ℝ⟩

section Evaluation

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [ChartedSpace Z Y]
  [MulAction G.carrier Y]

/-- Evaluation in the original total space with its original complex structure.
The projection is literally f and the quotient map is (p,y) ↦ p(y). -/
def associated
    (h : RegularFrames ℂ S.model X.model Z U)
    (he : ∀ g y, ρ (D.e g) y = g • y)
    (ha : ContMDiff ((𝓘(ℂ,G.model)).prod 𝓘(ℂ,Z)) 𝓘(ℂ,Z) ∞
      (fun u : G.carrier × Y => u.1 • u.2)) :
    AssociatedQuotient D.principal Z X.model Y X.carrier := by
  have heval := D.regular_evaluation h (by
    simp only [he]
    exact ha)
  refine ⟨ha.mdifferentiable (by simp),f,D.ev,h.1.mdifferentiable (by simp),
    heval.mdifferentiable (by simp),?_,D.evaluation_over,?_,?_⟩
  · let : ChartedSpace ((S.model × G.model) × Z) (D.Total × Y) :=
      prodChartedSpace (S.model × G.model) D.Total Z Y
    rw [← modelWithCornersSelf_prod] at heval ⊢
    exact fun z => real_at (heval z)
  · intro p y q w
    rw [D.evaluation_orbits]
    simp only [he]
    rfl
  · intro x
    obtain ⟨p,y,hp,hy,hq⟩ := D.evaluation_sections h x
    exact ⟨p,y,real_at hp,real_at hy,hq⟩
end Evaluation

variable {J K : Type} [Group J] [TopologicalSpace J]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [ChartedSpace K J] [LieGroup 𝓘(ℝ,K) ∞ J]
  {R : LieFrames ℝ S.model K J V}

def reduction
    (C : Change D R)
    (hi : Function.Injective (tangentD ℝ K G.model (fun k => C.hom k) 1)) :
    WeakReduction (S := S) (H := G) (P := D.complexTotal)
      D.principal J K (S.model × K) R.Total :=
  ⟨C.hom,C.smooth,R.principal,C.inc,C.inc_smooth,
   reductionImmersion (S := S) (G := G) (P := D.complexTotal)
     D.principal R.principal C.hom C.smooth hi C.inc C.inc_smooth C.base_inc C.inc_move,
   C.base_inc,C.inc_move⟩

end LieFrames
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
