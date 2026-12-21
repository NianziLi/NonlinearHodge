import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledProjectiveParams
import NonlinearBKNMorphism.Examples.Morphisms.WeierstrassSphere

/-!
# The holomorphic local trivializations of the projective bundle

Each product chart over a vector frame and a sheet of the elliptic
cover has the whole Riemann sphere as its fibre. Its inverse reads
the two ordinary affine parametrizations of that sphere.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled

open Filter Set Topology Examples DegreeChange
open scoped Manifold ContDiff NonlinearBKNMorphism.Examples.Square

local notation "J" => 𝓘(ℂ,ℂ)
local notation "F" => (ℂ × ℂ)

local notation "M" => ((ℂ × ℂ) × ℂ)
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

namespace Atlas
variable (A : Atlas S)

local notation "K" => 𝓘(ℂ,M)
local notation "P" => (ModelWithCorners.prod J J)
local notation "V" => (ModelWithCorners.prod P 𝓘(ℂ,F))


open scoped NonlinearBKNMorphism.GraphDegree.Elliptic

local notation "W" => (ModelWithCorners.prod P J)

theorem coord_mem (b : Bool) : Twisted.coord b ∈ atlas ℂ Sphere := by
  cases b
  · exact .inl rfl
  · exact .inr rfl

variable [IsManifold J ∞ S]

theorem product_hol (i : S × ℂ) : ContMDiffOn K W ∞ (A.product i) (A.product i).source := by
  intro x hx
  let s := (A.proj x).1
  obtain ⟨b,hb⟩ := Twisted.coord_cover (A.product i x).2
  let e := A.localChart i.1 s i.2 b
  have h : A.proj x ∈ A.domain i := hx
  have he : x ∈ e.source := ⟨h,⟨mem_chart_source _ _,h.2⟩,hb⟩
  have hg : ContMDiffAt K K ∞ e x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (A.chart_mem _ _ _ _)) he
  have ht : ContMDiffAt K J ∞ (fun q => Twisted.coord b (A.product i q).2) x :=
    contDiffAt_snd.comp_contMDiffAt hg
  have hs : ContMDiffAt J J ∞ (Twisted.coord b).symm (Twisted.coord b (A.product i x).2) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (coord_mem b))
      (Twisted.coord_target _ _)
  have hu : ContMDiffAt K J ∞ (fun q => (A.product i q).2) x := by
    apply (hs.comp x ht).congr_of_eventuallyEq
    filter_upwards [e.open_source.eventually_mem he] with q hq
    exact ((Twisted.coord b).left_inv (show (A.product i q).2 ∈ (Twisted.coord b).source
      from hq.2.2)).symm
  exact ((A.proj_hol x).prodMk hu).contMDiffWithinAt

theorem product_symm_hol (i : S × ℂ) :
    ContMDiffOn W K ∞ (A.product i).symm (A.product i).target := by
  intro x hx
  let z := Square.chart i.2 x.1.2
  obtain ⟨b,hb⟩ := Twisted.coord_cover x.2
  have h : x.1 ∈ A.domain i := hx.1
  have hz : z ∈ (Square.chart i.2).target := (Square.chart i.2).map_source h.2
  have h₁ : ContMDiffAt W P ∞ Prod.fst x := contMDiffAt_fst
  have h₂ : ContMDiffAt W J ∞ Prod.snd x := contMDiffAt_snd
  have hc : ContMDiffAt J J ∞ (Twisted.coord b) x.2 :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (coord_mem b)) hb
  have ht : ContDiff ℂ ∞ (col b) := by cases b <;> unfold col <;> fun_prop
  have hf := h₁.fst.prodMk ((chart_hol i.2 h.2).comp x h₁.snd)
  have hg := hf.prodMk (ht.contDiffAt.comp_contMDiffAt (hc.comp x h₂))
  have ha := (A.project_hol i.1 x.1.1 h.1 z (col_ne b (Twisted.coord b x.2))).comp x hg
  apply ContMDiffAt.contMDiffWithinAt
  apply ha.congr_of_eventuallyEq
  filter_upwards [h₁.continuousAt.eventually ((A.domain_open i).eventually_mem h),
    h₂.continuousAt.eventually ((Twisted.coord b).open_source.eventually_mem hb)] with q hq hv
  have hh := A.project_in_frame i.1 q.1.1 hq.1 i.2 (Square.chart i.2 q.1.2)
    ((Square.chart i.2).map_source hq.2) (col_ne b (Twisted.coord b q.2))
  rw [Square.chart_right _ hq.2,ray_col,(Twisted.coord b).left_inv hv] at hh
  exact hh

end Atlas
end NonlinearBKNMorphism.Polarized.Jumping.Ruled
