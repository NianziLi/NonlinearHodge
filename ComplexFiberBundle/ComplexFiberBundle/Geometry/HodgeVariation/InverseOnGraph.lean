import ComplexFiberBundle.Geometry.HodgeVariation.RegularLocalGerms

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
omit [NormedSpace ℂ A] [FiniteDimensional ℂ B] [FiniteDimensional ℂ A] [ChartedSpace W T] [ChartedSpace K Y] in
theorem inverse_on_graph (E : M.Embeddings) {p : Y → T} (hp : Continuous p)
    (U : OpenPartialHomeomorph T A) (hm : t ∈ U.source) (ht : U t = 0)
    (s : A → B) (hs : s 0 = 0)
    (H : Y → B × X) (G : A × B × X → Y) (x : X) (h₀ : p (G (0,0,x)) = t)
    (hG : ∀ᶠ q in 𝓝 ((0:A),(0:B),x), q.2.1 = s q.1 →
      ContinuousWithinAt G {r | r.2.1 = s r.1} q ∧ U (p (G q)) = q.1 ∧ H (G q) = q.2) :
    ∀ᶠ q in 𝓝 (t,E.origin,x), q.2.1.val = s (U q.1) →
      p (G (U q.1,E.parameterInclusion q.2)) = q.1 ∧
      E.retract (H (G (U q.1,E.parameterInclusion q.2))) = q.2 := by
  let r := fun q : T × E.base × X => (U q.1,E.parameterInclusion q.2)
  have hr : Tendsto r (𝓝 (t,E.origin,x)) (𝓝 ((0:A),(0:B),x)) := by
    have h : ContinuousAt r (t,E.origin,x) :=
      ((U.continuousAt hm).comp continuousAt_fst).prodMk
        ((continuous_subtype_val.continuousAt.comp continuousAt_snd.fst).prodMk
          continuousAt_snd.snd)
    have hr₀ : r (t,E.origin,x) = (0,0,x) := Prod.ext ht rfl
    exact hr₀ ▸ h.tendsto
  have hc := (hG.self_of_nhds hs.symm).1
  have hm' : U.source ∈ 𝓝 (p (G (0,0,x))) := h₀.symm ▸ U.open_source.mem_nhds hm
  have hv : ∀ᶠ q in 𝓝 ((0:A),(0:B),x), q.2.1 = s q.1 → p (G q) ∈ U.source :=
    eventually_nhdsWithin_iff.mp (hc (hp.continuousAt hm'))
  filter_upwards [(continuousAt_fst (p := (t,E.origin,x))).eventually
    (U.open_source.eventually_mem hm),hr.eventually hG,hr.eventually hv] with q h hq hq' he
  have h1 : U (p (G (r q))) = U q.1 := (hq he).2.1
  have h2 : H (G (r q)) = E.parameterInclusion q.2 := (hq he).2.2
  exact ⟨U.injOn (hq' he) h h1,(congrArg E.retract h2).trans (E.retract_inclusion _)⟩

end RelativeCover
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
