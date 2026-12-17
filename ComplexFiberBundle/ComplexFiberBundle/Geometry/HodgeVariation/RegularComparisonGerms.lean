import ComplexFiberBundle.Geometry.HodgeVariation.NormalizeRegularTrial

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

variable {J : Type*} [NormedAddCommGroup J] [NormedSpace ℂ J]
  {Z : Type u} [TopologicalSpace Z] [ChartedSpace J Z]

omit [ChartedSpace ℂ X] [FiniteDimensional ℂ A] in
theorem forward_germ
    (a : OpenPartialHomeomorph Y (A × ℂ)) (b : OpenPartialHomeomorph (B × X) (B × ℂ))
    (R : B × X → Z) (H : Y → B × X) {x : Y}
    (hm : x ∈ a.source) (hv : ∀ᶠ y in 𝓝 x, H y ∈ b.source)
    (ha : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,K) 𝓘(ℂ,A × ℂ) 1 a y)
    (hb : ∀ᶠ w in 𝓝 (b (H x)), ContMDiffAt 𝓘(ℂ,B × ℂ) 𝓘(ℂ,J) 1 (R ∘ b.symm) w)
    (hh : AnalyticAt ℂ (b ∘ H ∘ a.symm) (a x)) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,K) 𝓘(ℂ,J) 1 (R ∘ H) y := by
  let r := b ∘ H ∘ a.symm
  have hr := post (e := a) (r := r) hh ha
  have hw : (r ∘ a) x = b (H x) := by simp only [r,Function.comp_apply,a.left_inv hm]
  rw [← hw] at hb
  have he : R ∘ H =ᶠ[𝓝 x] (R ∘ b.symm) ∘ r ∘ a := by
    filter_upwards [a.open_source.mem_nhds hm,hv] with y hy hu
    simp only [r,Function.comp_apply,a.left_inv hy,b.left_inv hu]
  filter_upwards [hr,hr.self_of_nhds.continuousAt.eventually hb,he.eventuallyEq_nhds] with y h g e
  exact (g.comp y h).congr_of_eventuallyEq e

omit [FiniteDimensional ℂ B] in
theorem backward_germ
    (U : T → A) (a : OpenPartialHomeomorph Y (A × ℂ)) (b : Z → B × ℂ)
    (G : T × Z → Y) (e : OpenPartialHomeomorph (A × ℂ) (A × ℂ))
    (P : T × Z → Prop) {z : Z}
    (hu : ∀ᶠ t' in 𝓝 t, ContMDiffAt 𝓘(ℂ,W) 𝓘(ℂ,A) 1 U t')
    (ha : ∀ᶠ c in 𝓝 (a (G (t,z))), ContMDiffAt 𝓘(ℂ,A × ℂ) 𝓘(ℂ,K) 1 a.symm c)
    (hb : ∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℂ,J) 𝓘(ℂ,B × ℂ) 1 b w)
    (he : ∀ q ∈ e.source, AnalyticAt ℂ e.symm (e q))
    (hp : P (t,z))
    (hg : ∀ᶠ q in 𝓝 (t,z), P q →
      (U q.1,(b q.2).2) ∈ e.target ∧ G q ∈ a.source ∧
        a (G q) = e.symm (U q.1,(b q.2).2)) :
    ∃ I : T × Z → Y, ∀ᶠ q in 𝓝 (t,z),
      ContMDiffAt ((𝓘(ℂ,W)).prod (𝓘(ℂ,J))) 𝓘(ℂ,K) 1 I q ∧ (P q → I q = G q) := by
  let r := fun q : T × Z => (U q.1,(b q.2).2)
  obtain ⟨hm,_,hc⟩ := hg.self_of_nhds hp
  have hh : AnalyticAt ℂ e.symm (r (t,z)) := by
    have h := he _ (e.map_target hm)
    rw [e.right_inv hm] at h
    exact h
  rw [hc] at ha
  have hd := pre (e := a.symm) (r := e.symm) (x := r (t,z)) hh ha
  have hr : ∀ᶠ q in 𝓝 (t,z), ContMDiffAt ((𝓘(ℂ,W)).prod (𝓘(ℂ,J))) 𝓘(ℂ,A × ℂ) 1 r q := by
    filter_upwards [(continuousAt_fst (p := (t,z))).eventually hu,
      (continuousAt_snd (p := (t,z))).eventually hb] with q h₁ h₂
    have hs : ContMDiffAt 𝓘(ℂ,B × ℂ) 𝓘(ℂ,ℂ) 1 Prod.snd (b q.2) :=
      contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
    exact (h₁.comp q (contMDiff_fst q)).prodMk_space ((hs.comp _ h₂).comp q (contMDiff_snd q))
  refine ⟨(a.symm ∘ e.symm) ∘ r,?_⟩
  filter_upwards [hr,hr.self_of_nhds.continuousAt.eventually hd,hg] with q h k g
  refine ⟨k.comp q h,fun hq => ?_⟩
  exact (congrArg a.symm (g hq).2.2.symm).trans (a.left_inv (g hq).2.1)

end RelativeCover
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
