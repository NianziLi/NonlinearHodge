import ComplexFiberBundle.Geometry.HodgeVariation.InverseOnGraph
import ComplexFiberBundle.Geometry.HodgeVariation.TrialParameter
import ComplexFiberBundle.Geometry.HodgeVariation.RelativeGerms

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

omit [FiniteDimensional ℂ A] in
theorem HasRegularGerms.iso [CompactSpace S]
    (E : M.Embeddings) (Z : RelativeCover V A Y)
    (U : OpenPartialHomeomorph T A) (hm : t ∈ U.source) (ht : U t = 0)
    (hu : ∀ᶠ a in 𝓝 t, ContMDiffAt 𝓘(ℂ,W) 𝓘(ℂ,A) 1 U a)
    (hp : Continuous p) (f : X ≃ₜ Fiber p t)
    (h₁ : Z.m = Subtype.val ∘ f) (h₂ : Z.p = U ∘ p)
    {m : ∀ z, S ≃ₜ Fiber p z}
    {n : ∀ b, S ≃ₜ Fiber E.projection b} (hsrc : RegularMark W K o m)
    (hg : HasRegularGerms W K E Z t U) :
    letI := E.totalCharts
    RegularMark B (B × ℂ) o n →
      Nonempty (RelativeIso W B K (B × ℂ) m n (f.symm.trans (E.includeFiber E.origin))) := by
  let _ := E.totalCharts
  intro htar
  obtain ⟨s,H,G,hs,ha,hc,hH,hG,hI⟩ := hg
  let β := E.castBase ∘ s ∘ U
  let g := fun q : T × E.base × X => G (U q.1,E.parameterInclusion q.2)
  have hb := E.castBase_hol U ht hu s hs ha
  have hb₀ : β t = E.origin := by
    change E.castBase (s (U t)) = E.origin
    rw [ht,hs,E.castBase_zero]
  have he {q : T × E.base × X} (hq : E.projection q.2 = β q.1)
      (hv : s (U q.1) ∈ E.V) : q.2.1.val = s (U q.1) :=
    (congrArg Subtype.val hq).trans (E.castBase_val hv)
  refine iso_of_germs hsrc htar _ β (E.retract ∘ H) g hb₀ (hb.mono fun _ h => h.1) ?_ ?_ ?_ ?_
  · intro w
    obtain ⟨x,rfl⟩ := f.surjective w
    have hz : Z.m x = (f x).val := congrFun h₁ x
    change E.retract (H (f x).val) = (E.origin,f.symm (f x))
    rw [← hz,(hc x).1,f.symm_apply_apply]
    exact E.retract_apply (0,x) E.zero
  · intro w
    obtain ⟨x,rfl⟩ := f.surjective w
    have hz : Z.m x = (f x).val := congrFun h₁ x
    have hh := hH x
    rw [hz] at hh
    have hb' : ∀ᶠ y in 𝓝 (f x).val, s (U (p y)) ∈ E.V := by
      have h := (hp.continuousAt (x := (f x).val)).tendsto
      rw [(f x).property] at h
      exact h.eventually (hb.mono fun _ h => h.2)
    filter_upwards [hh,hb'] with y hy hv
    have hy' : (H y).1 = s (U (p y)) := hy.2.1.trans (congrArg s (congrFun h₂ y))
    have hV : (H y).1 ∈ E.V := hy'.symm ▸ hv
    have hq : E.parameterInclusion (E.retract (H y)) = H y := by
      rw [E.retract_apply _ hV]
      rfl
    refine ⟨hy.1,?_,?_⟩
    · change E.castBase (H y).1 = E.castBase (s (U (p y)))
      rw [hy']
    · change G (U (p y),E.parameterInclusion (E.retract (H y))) = y
      rw [hq,← (show Z.p y = U (p y) from congrFun h₂ y)]
      exact hy.2.2
  · intro w
    obtain ⟨x,rfl⟩ := (E.includeFiber E.origin).surjective w
    have h₀ : p (G (0,0,x)) = t := by
      rw [(hc x).2,h₁]
      exact (f x).property
    have ha' := hG x
    rw [h₂] at ha'
    have h := inverse_on_graph E hp U hm ht s hs H G x h₀ ha'
    filter_upwards [h,(continuousAt_fst (p := (t,E.origin,x))).eventually hb] with q hq hv hq'
    exact hq (he (q := q) hq' hv.2)
  · intro w
    obtain ⟨x,rfl⟩ := (E.includeFiber E.origin).surjective w
    obtain ⟨I,hi⟩ := hI x
    refine ⟨I,?_⟩
    filter_upwards [hi,(continuousAt_fst (p := (t,E.origin,x))).eventually hb] with q hq hv
    exact ⟨hq.1,fun h => hq.2 (he (q := q) h hv.2)⟩

end RelativeCover
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
