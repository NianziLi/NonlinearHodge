import ComplexFiberBundle.Geometry.HodgeVariation.RegularTrial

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
theorem post {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    {J : Type*} [NormedAddCommGroup J] [NormedSpace ℂ J]
    {e : Y → J} {r : J → U} {x : Y}
    (ha : AnalyticAt ℂ r (e x)) (he : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,K) 𝓘(ℂ,J) 1 e y) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,K) 𝓘(ℂ,U) 1 (r ∘ e) y := by
  filter_upwards [he,he.self_of_nhds.continuousAt.eventually ha.eventually_analyticAt] with y h k
  exact (contMDiffAt_iff_contDiffAt.mpr k.contDiffAt).comp y h

omit [FiniteDimensional ℂ A] in
theorem pre {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {J : Type*} [NormedAddCommGroup J] [NormedSpace ℂ J] [CompleteSpace J]
    {e : J → Y} {r : U → J} {x : U}
    (ha : AnalyticAt ℂ r x) (he : ∀ᶠ z in 𝓝 (r x), ContMDiffAt 𝓘(ℂ,J) 𝓘(ℂ,K) 1 e z) :
    ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ,U) 𝓘(ℂ,K) 1 (e ∘ r) z := by
  filter_upwards [ha.eventually_analyticAt,ha.continuousAt.eventually he] with y h k
  exact k.comp y (contMDiffAt_iff_contDiffAt.mpr h.contDiffAt)

private theorem change_at {a b : OpenPartialHomeomorph X ℂ} {x : X}
    (ha : Adapted a x) (hb : Adapted b x) : AnalyticAt ℂ (b ∘ a.symm) (a x) := by
  have hh := hb.2.2.comp_of_eq ha.2.1 (by rw [Function.comp_apply,a.left_inv ha.1])
  apply hh.congr
  have hm : (chartAt ℂ x).source ∈ 𝓝 (a.symm (a x)) := by
    rw [a.left_inv ha.1]
    exact (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)
  filter_upwards [(a.continuousAt_symm (a.map_source ha.1)).preimage_mem_nhds hm] with z hz
  exact congrArg b ((chartAt ℂ x).left_inv hz)

theorem source_regular (L : RelativeCover V A Y)
    (hL : ∀ j x, x ∈ V j →
        (∀ᶠ y in 𝓝 (L.m x), ContMDiffAt 𝓘(ℂ,K) 𝓘(ℂ,A × ℂ) 1 (L.E j) y) ∧
        ∀ᶠ w in 𝓝 (L.E j (L.m x)), ContMDiffAt 𝓘(ℂ,A × ℂ) 𝓘(ℂ,K) 1 (L.E j).symm w)
    (D : CurveDisks X ι) (a : ι → Λ) (hs : ∀ i, (D.d i).inner 2 ⊆ V (a i))
    (i : ι) (x : X) (hx : x ∈ (D.d i).inner 2) :
    let F := L.onDisks D a hs
    (∀ᶠ y in 𝓝 (L.m x), ContMDiffAt 𝓘(ℂ,K) 𝓘(ℂ,A × ℂ) 1 (F.E i) y) ∧
      ∀ᶠ w in 𝓝 ((0:A),D.e i x), ContMDiffAt 𝓘(ℂ,A × ℂ) 𝓘(ℂ,K) 1 (F.E i).symm w := by
  let a₀ := L.e (a i)
  let d := D.e i
  have ha : Adapted a₀ x := L.adapted (a i) x (hs i hx)
  have hd : Adapted d x := ⟨hx.1,(D.d i).inverse x hx.1,(D.d i).forward x hx.1⟩
  let f := fun z : A × ℂ => (z.1,d (a₀.symm z.2))
  let g := fun z : A × ℂ => (z.1,a₀ (d.symm z.2))
  have hf : AnalyticAt ℂ f (L.E (a i) (L.m x)) := by
    rw [L.center _ _ (hs i hx)]
    exact analyticAt_fst.prod ((change_at ha hd).comp_of_eq (f := fun z : A × ℂ => z.2) analyticAt_snd rfl)
  have hg : AnalyticAt ℂ g (0,d x) :=
    analyticAt_fst.prod ((change_at hd ha).comp_of_eq (f := fun z : A × ℂ => z.2) analyticAt_snd rfl)
  have he : g (0,d x) = L.E (a i) (L.m x) := by
    rw [L.center _ _ (hs i hx)]
    exact Prod.ext rfl (congrArg a₀ (d.left_inv hd.1))
  have h := hL (a i) x (hs i hx)
  have h₁ := post (r := f) (e := L.E (a i)) hf h.1
  have h₂ := pre (K := K) (r := g) (x := (0,d x)) (e := (L.E (a i)).symm) hg
    (by rw [he]; exact h.2)
  exact ⟨h₁,h₂⟩

end RelativeCover
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
