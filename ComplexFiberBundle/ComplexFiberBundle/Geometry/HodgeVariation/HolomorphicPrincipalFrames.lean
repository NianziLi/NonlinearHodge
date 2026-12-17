import ComplexFiberBundle.Geometry.HodgeVariation.FrameFormTransitions
import ComplexFiberBundle.Geometry.HodgeVariation.HolomorphicFramePatch

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
open BundleTypes
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S G E Z κ η ι : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : Parameter} {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {V : T.Pts → Type*} [∀ t, TopologicalSpace (V t)] {t₀ : T.Pts}
    {A : ∀ t, Atlas (V t) E S G ι}

variable {α F : Type*} {c : T.Pts → α → OpenPartialHomeomorph S ℂ}
    {fr : Marked.Frames T V α Z} {u : T.Pts → FixedTensor ι E Z}
    [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
open Marked

namespace FrameSelection
variable {X : FrameSelection T A D H c fr t₀} {i j : S} {k m : η}

variable [NormedAddCommGroup F] [NormedSpace ℂ F]
    (X : FrameSelection T A D H c fr t₀) (hg : ComplexSemisimple H e)
    (hf : Marked.familyIn (D := T) (X := fun _ => S) A c H u fr)
    (hp : ∀ t, fixedPair (A t) H e F (u t)) (hc : Marking T D c) (hs : CurveHol T c)

/-- The actual charts of the holomorphic family on the central real
bundle, indexed separately on each real coordinate neighborhood. -/
def coordinates (X : FrameSelection T A D H c fr t₀) (hg : ComplexSemisimple H e)
    (hf : Marked.familyIn (D := T) (X := fun _ => S) A c H u fr)
    (hp : ∀ t, fixedPair (A t) H e F (u t)) (hc : Marking T D c)
    (hs : CurveHol T c) : Raw.Coordinates (A t₀) X.Y.U (ℂ × Z) Z where
  op := X.Y.open_U
  charts l := {C | ∃ r i k, C = X.patch hg hf r i l k}
  inside := by
    rintro l _ ⟨r,i,k,rfl⟩
    exact (X.smoothAtlas hg).2.2.2 r i l k |>.1
  cover := by
    intro l p h
    obtain ⟨r,i,k,hq⟩ := (X.smoothAtlas hg).2.2.1 l p h
    exact ⟨_,⟨r,i,k,rfl⟩,hq⟩
  overlap := by
    rintro l n _ _ ⟨r,i,k,rfl⟩ ⟨s,j,m,rfl⟩ p ha hb hd
    exact X.overlap hg hf hp hc hs (r := r) (s := s) (i := i) (j := j)
      (k := k) (m := m) ha hb hd

theorem principal : Raw.PrincipalLaw (X.coordinates hg hf hp hc hs) H e where
  action := by
    rintro b _ l n a p g hi hg' hj _ ⟨r,i,k,rfl⟩ _ ⟨s,j,m,rfl⟩ hc' hd'
    exact X.action_hol hg hf hs (r := r) (s := s) (i := i) (j := j)
      (k := k) (m := m) (b := b) hi hg' hj hc' hd'
  annihilates := by
    rintro b _ l p hi _ ⟨r,i,k,rfl⟩ h w
    exact X.frame_horizontal hg hf r i l k b p hi h w
  transforms := by
    rintro l g _ _ ⟨r,i,k,rfl⟩ ⟨s,j,m,rfl⟩ p h₁ h₂
    exact X.translate hg hf hp hc hs (r := r) (s := s) (i := i) (j := j)
      (l := l) (k := k) (m := m) g h₁ h₂

end FrameSelection

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end
