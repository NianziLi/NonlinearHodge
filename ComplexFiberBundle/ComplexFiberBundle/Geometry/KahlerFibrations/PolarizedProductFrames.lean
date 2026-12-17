import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedProductLifts

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {ι κ : Type*} {S X : ComplexManifold.{0}}

/-- Local holomorphic products with polarized fiber maps. The lift is
required separately on each fiber, without a choice varying in the base. -/
structure PolarizedProducts (H : TotalLineAtlas X κ) (L : LineAtlas n Y ι)
    (f : X.carrier → S.carrier) where
  hf : ContMDiff 𝓘(ℂ,X.model) 𝓘(ℂ,S.model) ∞ f
  U : S.carrier → Set S.carrier
  hU : ∀ i, IsOpen (U i)
  hcover : ∀ i, i ∈ U i
  j : S.carrier → S.carrier → Y → X.carrier
  r : S.carrier → X.carrier → Y
  hj : ∀ i s, s ∈ U i → ∀ y,
    ContMDiffAt ((𝓘(ℂ,S.model)).prod (𝓘(ℂ,Coord n))) 𝓘(ℂ,X.model) ∞
      (fun z : S.carrier × Y => j i z.1 z.2) (s,y)
  hr : ∀ i x, f x ∈ U i → ContMDiffAt 𝓘(ℂ,X.model) 𝓘(ℂ,Coord n) ∞ (r i) x
  hov : ∀ i, ∀ s ∈ U i, ∀ y, f (j i s y) = s
  hl : ∀ i, ∀ s ∈ U i, ∀ y, r i (j i s y) = y
  hi : ∀ i x, f x ∈ U i → j i (f x) (r i x) = x
  lift : ∀ i s, s ∈ U i → FiberLift H L (j i s)

namespace PolarizedProducts

variable {H : TotalLineAtlas X κ} {L : LineAtlas n Y ι} {f : X.carrier → S.carrier}
  (P : PolarizedProducts H L f)

private theorem overlap {i l s : S.carrier} (hi : s ∈ P.U i) (hl : s ∈ P.U l)
    (y : Y) : P.j i s (P.r i (P.j l s y)) = P.j l s y := by
  have h := P.hi i (P.j l s y) (by rw [P.hov l s hl]; exact hi)
  rwa [P.hov l s hl] at h

private theorem inverse {i l s : S.carrier} (hi : s ∈ P.U i) (hl : s ∈ P.U l) :
    Function.LeftInverse (P.r l ∘ P.j i s) (P.r i ∘ P.j l s) := by
  intro y
  simp only [Function.comp_apply,P.overlap hi hl,P.hl l s hl]

private theorem hol {i l s : S.carrier} (hi : s ∈ P.U i) (hl : s ∈ P.U l) :
    MDifferentiable 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) (P.r i ∘ P.j l s) := by
  intro y
  exact ((P.hr i (P.j l s y) (by rw [P.hov l s hl]; exact hi)).mdifferentiableAt
    (by simp)).comp y ((P.lift l s hl).1 y)

variable [BorelSpace Y]

/-- The two products induce inverse holomorphic changes of fiber
coordinates. Comparing lifts to the same total line bundle shows that
the change of coordinates lies in the polarized automorphism group. -/
theorem transition (i l : S.carrier) (s : S.carrier) (hs : s ∈ P.U i ∩ P.U l) :
    ∃ g : polarizedGroup L, ∀ y, P.j i s (evalGroup (polarizedGroup L) g y) = P.j l s y := by
  let g : Bihol n Y :=
    ⟨⟨⟨P.r i ∘ P.j l s,P.r l ∘ P.j i s,P.inverse hs.1 hs.2,P.inverse hs.2 hs.1⟩,
      (P.hol hs.1 hs.2).continuous,(P.hol hs.2 hs.1).continuous⟩,
      P.hol hs.1 hs.2,P.hol hs.2 hs.1⟩
  have hg : P.j i s ∘ g.e = P.j l s := funext (P.overlap hs.1 hs.2)
  exact ⟨⟨g,(P.lift i s hs.1).compare (P.lift l s hs.2) g hg⟩,fun y => congrFun hg y⟩

/-- The polarized frame atlas induced by the local product charts. -/
def atlas : FrameAtlas (evalGroup (polarizedGroup L)) f where
  hρ := evalGroup_injective _
  hf := P.hf.continuous
  U := P.U
  hU := P.hU
  hcover := P.hcover
  j := P.j
  r := P.r
  hj i z hz := (P.hj i z.1 hz.1 z.2).continuousAt.continuousWithinAt
  hr i x hx := (P.hr i x hx).continuousAt.continuousWithinAt
  hov := P.hov
  hl := P.hl
  hi := P.hi
  ht := P.transition

theorem regular : RegularFrames ℂ S.model X.model (Coord n) P.atlas :=
  ⟨P.hf,P.hj,P.hr⟩

end PolarizedProducts

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
