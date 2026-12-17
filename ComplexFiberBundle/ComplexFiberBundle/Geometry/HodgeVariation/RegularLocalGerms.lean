import ComplexFiberBundle.Geometry.HodgeVariation.RegularComparisonGerms
import ComplexFiberBundle.Geometry.HodgeVariation.TargetRegular

noncomputable section
open Filter Topology Set TopologicalSpace
open scoped Manifold ContDiff Classical
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates SurfaceMarking
open SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas SurfaceMarking.MarkedClassification
open SurfaceMarking.MarkedSeparation
open DiskMotion DiskMotion.LocalDirections

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  {ι κ σ : Type} {D : CurveDisks X ι}
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  {W K : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
  {T : Type*} [TopologicalSpace T] [ChartedSpace W T]
  {Y : Type u} [TopologicalSpace Y] [ChartedSpace K Y]
  {p : Y → T} [∀ z, ChartedSpace ℂ (Fiber p z)] {t : T}
  {S : Type v} [TopologicalSpace S] [ChartedSpace SurfaceMarking.Plane S] {o : SurfaceOrientation S}
  {Λ : Type*} {V : Λ → Set X}
  {M : Cover D B κ}

set_option maxHeartbeats 2400000


namespace RelativeCover

def HasRegularGerms (W K : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup K] [NormedSpace ℂ K] {T : Type*} [TopologicalSpace T]
    {Y : Type u} [TopologicalSpace Y] [ChartedSpace W T] [ChartedSpace K Y]
    (E : M.Embeddings) (Z : RelativeCover V A Y) (t : T) (U : T → A) : Prop :=
  letI := E.totalCharts
  ∃ (s : A → B) (H : Y → B × X) (G : A × B × X → Y),
    s 0 = 0 ∧ AnalyticAt ℂ s 0 ∧
    (∀ x, H (Z.m x) = (0,x) ∧ G (0,0,x) = Z.m x) ∧
    (∀ x, ∀ᶠ y in 𝓝 (Z.m x),
      ContMDiffAt 𝓘(ℂ,K) 𝓘(ℂ,B × ℂ) 1 (E.retract ∘ H) y ∧
      (H y).1 = s (Z.p y) ∧ G (Z.p y,H y) = y) ∧
    (∀ x, ∀ᶠ q in 𝓝 ((0:A),(0:B),x), q.2.1 = s q.1 →
      ContinuousWithinAt G {r | r.2.1 = s r.1} q ∧ Z.p (G q) = q.1 ∧ H (G q) = q.2) ∧
    ∀ x, ∃ I : T × E.base × X → Y, ∀ᶠ q in 𝓝 (t,E.origin,x),
      ContMDiffAt ((𝓘(ℂ,W)).prod (𝓘(ℂ,B × ℂ))) 𝓘(ℂ,K) 1 I q ∧
        (q.2.1.val = s (U q.1) → I q = G (U q.1,E.parameterInclusion q.2))

variable [Fintype ι] [T2Space X]

/-- Read the nonlinear matching result in the original coordinates of the two
complex total spaces, including an analytic representative of the inverse
in the product near each point of the central graph. -/
theorem regular_germs {P : LocalDirections D (Fin (Module.finrank ℂ D.tangentAtlas.H1))}
    (E : P.cover.Embeddings) (Z : RelativeCover V A Y) (U : T → A)
    (hu : ∀ᶠ a in 𝓝 t, ContMDiffAt 𝓘(ℂ,W) 𝓘(ℂ,A) 1 U a) (ht : U t = 0)
    (hz : ∀ j x, x ∈ V j →
      (∀ᶠ y in 𝓝 (Z.m x), ContMDiffAt 𝓘(ℂ,K) 𝓘(ℂ,A × ℂ) 1 (Z.E j) y) ∧
      ∀ᶠ w in 𝓝 (Z.E j (Z.m x)), ContMDiffAt 𝓘(ℂ,A × ℂ) 𝓘(ℂ,K) 1 (Z.E j).symm w)
    (hl : locallyInduced E Z) : HasRegularGerms W K E Z t U := by
  let B := Fin (Module.finrank ℂ D.tangentAtlas.H1) → ℂ
  let _ := E.totalCharts
  obtain ⟨k,F,s,H,G,hs,_,ha,_,_,hc,hH,hG,han,hv,hi⟩ := hl
  let L := F.sourceFamily Z
  let N := DiskRefinement.targetFamily (M := P.cover) F E
  have hs₀ : (s 0).2 = 0 := congrArg Prod.snd hs
  refine ⟨fun t => (s t).2,H,G,hs₀,ha,hc,?_,hG,?_⟩
  · intro x
    obtain ⟨i,hx⟩ := F.disks.cover x
    have hx' := DiskFamily.inner_large (DiskFamily.inner_up hx)
    have h₁ := (Z.source_regular hz F.disks F.source
      (fun j _ h => (F.inner_mem j h).2) i x hx').1
    have h₂ := (F.target_regular E i x hx').2
    have h₃ := (han x i hx).1
    have hl₀ : L.E i (Z.m x) = (0,F.disks.e i x) := L.center _ _ hx'
    have hn₀ : N.E i (H (Z.m x)) = (0,F.disks.e i x) := by
      rw [(hc x).1]
      exact N.center _ _ hx'
    rw [← hl₀] at h₃
    rw [← hn₀] at h₂
    have hf := forward_germ (L.E i) (N.E i) E.retract H (x := Z.m x)
      (L.mem _ _ hx') ((hv x i hx).mono fun _ h => h.1) h₁ h₂ h₃
    exact hf.and ((hH x).mono fun _ h => h.2)
  · intro x
    obtain ⟨i,hx⟩ := F.disks.cover x
    have hx' := DiskFamily.inner_large (DiskFamily.inner_up hx)
    have h₁ := (Z.source_regular hz F.disks F.source
      (fun j _ h => (F.inner_mem j h).2) i x hx').2
    have h₂ := (F.target_regular E i x hx').1
    obtain ⟨e,_,he,hback⟩ := hi i
    let r := fun q : T × E.base × X => (U q.1,E.parameterInclusion q.2)
    have hr : Tendsto r (𝓝 (t,E.origin,x)) (𝓝 ((0:A),(0:B),x)) := by
      have h : ContinuousAt r (t,E.origin,x) :=
        (hu.self_of_nhds.continuousAt.comp continuousAt_fst).prodMk
          ((continuous_subtype_val.continuousAt.comp continuousAt_snd.fst).prodMk
            continuousAt_snd.snd)
      have hr₀ : r (t,E.origin,x) = (0,0,x) := Prod.ext ht rfl
      exact hr₀ ▸ h.tendsto
    have hl₀ : L.E i (G (r (t,E.origin,x))) = (0,F.disks.e i x) := by
      rw [show r (t,E.origin,x) = (0,0,x) from Prod.ext ht rfl,(hc x).2]
      exact L.center _ _ hx'
    rw [← hl₀] at h₁
    exact backward_germ (z := (E.origin,x)) U (L.E i) (N.E i ∘ E.parameterInclusion)
      (G ∘ r) e (fun q => q.2.1.val = (s (U q.1)).2) hu h₁ h₂
      (fun _ h => (he _ h).2) (show (0:B) = (s (U t)).2 by rw [ht,hs₀])
      (hr.eventually (hback x hx))

end RelativeCover
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
