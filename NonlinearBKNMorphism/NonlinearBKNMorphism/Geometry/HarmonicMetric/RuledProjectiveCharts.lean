import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledProjectivePoints

/-!
# The three complex coordinates of a ruled family

Combine a base chart, a sheet of the elliptic covering and either affine
chart of the sphere. The parametrization uses exactly the same lift z
as the homogeneous coordinates of the bundle.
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


def localChart (i s : S) (a : ℂ) (b : Bool) : OpenPartialHomeomorph A.Projective M :=
  (A.product (i,a)).trans (((chartAt ℂ s).prod (Square.chart a)).prod (Twisted.coord b))

theorem chart_source (i s : S) (a : ℂ) (b : Bool) (p : A.Projective) :
    p ∈ (A.localChart i s a b).source ↔ A.proj p ∈ A.domain (i,a) ∧
      ((A.proj p).1 ∈ (chartAt ℂ s).source ∧ (A.proj p).2 ∈ (Square.chart a).source) ∧
      (A.product (i,a) p).2 ∈ (Twisted.coord b).source := Iff.rfl

theorem chart_target (i s : S) (a : ℂ) (b : Bool) (x : M) :
    x ∈ (A.localChart i s a b).target ↔
      x.1.1 ∈ (chartAt ℂ s).target ∧ x.1.2 ∈ (Square.chart a).target ∧
      (chartAt ℂ s).symm x.1.1 ∈ A.U i := by
  refine ⟨fun h => ⟨h.1.1.1,h.1.1.2,h.2.1.1⟩,?_⟩
  rintro ⟨hs,hz,hi⟩
  exact ⟨⟨⟨hs,hz⟩,Twisted.coord_target _ _⟩,
    ⟨hi,(Square.chart a).map_target hz⟩,mem_univ _⟩

theorem chart_center (i s : S) (hi : s ∈ A.U i) (z : ℂ) (b : Bool) (w : ℂ) :
    ((chartAt ℂ s s,z),w) ∈ (A.localChart i s z b).target := by
  rw [A.chart_target]
  refine ⟨(chartAt ℂ s).map_source (mem_chart_source _ _),center_mem z,?_⟩
  change (chartAt ℂ s).symm (chartAt ℂ s s) ∈ A.U i
  rwa [(chartAt ℂ s).left_inv (mem_chart_source _ _)]

theorem chart_symm (i s : S) (a : ℂ) (b : Bool) {x : M}
    (hx : x ∈ (A.localChart i s a b).target) :
    (A.localChart i s a b).symm x =
      A.project i ((chartAt ℂ s).symm x.1.1) x.1.2 (col b x.2) := by
  obtain ⟨_,hz,hi⟩ := (A.chart_target _ _ _ _ _).mp hx
  change (A.product (i,a)).symm (((chartAt ℂ s).symm x.1.1,(Square.chart a).symm x.1.2),
    (Twisted.coord b).symm x.2) = _
  rw [Square.chart_symm,← ray_col]
  exact A.project_in_frame i _ hi a _ hz (col_ne b x.2)

theorem chart_symm_center (i s : S) (hi : s ∈ A.U i) (z : ℂ) (b : Bool) (w : ℂ) :
    (A.localChart i s z b).symm ((chartAt ℂ s s,z),w) = A.project i s z (col b w) := by
  rw [A.chart_symm _ _ _ _ (A.chart_center i s hi z b w)]
  exact congrArg (fun t => A.project i t z (col b w))
    ((chartAt ℂ s).left_inv (mem_chart_source _ _))

theorem chart_cover (p : A.Projective) :
    ∃ i s a b, p ∈ (A.localChart i s a b).source := by
  let t := A.proj p
  let i := A.core.indexAt t
  obtain ⟨b,hb⟩ := Twisted.coord_cover (A.product i p).2
  have ht : t ∈ A.domain i := A.core.mem_baseSet_at _
  exact ⟨i.1,t.1,i.2,b,ht,⟨mem_chart_source _ _,ht.2⟩,hb⟩

instance projectiveCharts : ChartedSpace M A.Projective where
  atlas := {c | ∃ i s a b, c = A.localChart i s a b}
  chartAt p := A.localChart (A.chart_cover p).choose (A.chart_cover p).choose_spec.choose
    (A.chart_cover p).choose_spec.choose_spec.choose
    (A.chart_cover p).choose_spec.choose_spec.choose_spec.choose
  mem_chart_source p := (A.chart_cover p).choose_spec.choose_spec.choose_spec.choose_spec
  chart_mem_atlas _ := ⟨_,_,_,_,rfl⟩

theorem chart_mem (i s : S) (a : ℂ) (b : Bool) :
    A.localChart i s a b ∈ atlas M A.Projective := ⟨i,s,a,b,rfl⟩

instance projectiveCountable [T2Space S] [CompactSpace S] : SecondCountableTopology A.Projective :=
  ChartedSpace.secondCountable_of_sigmaCompact M A.Projective

end Atlas
end NonlinearBKNMorphism.Polarized.Jumping.Ruled
