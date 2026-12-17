import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFiniteOpenDimension
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsOrbifoldHamiltonian

noncomputable section
open Set Filter Module
open scoped Topology Classical ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam

set_option maxHeartbeats 2400000

variable {X : Type*} {r : Plots X} {n : ℕ}

theorem OrbitChart.open_restriction (O : OrbitChart r n)
    (V : Set (openParam O.U O.op).Pts) (hV : IsOpen V) : PlotOpen r (O.w '' V) := by
  apply (O.quotient (O.w '' V) (Set.image_subset_range _ _)).mpr
  have he : O.w ⁻¹' (O.w '' V) = ⋃ g, O.act g ⁻¹' V := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      obtain ⟨g,hg⟩ := (O.orbits x y).mp he.symm
      exact Set.mem_iUnion.mpr ⟨g,show O.act g x ∈ V from hg.symm ▸ hy⟩
    · intro hx
      obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hx
      exact ⟨_,hg,((O.orbits x _).mpr ⟨g,rfl⟩).symm⟩
  rw [he]
  exact isOpen_iUnion (fun g => hV.preimage (O.hol g).1)

theorem OrbitChart.finite_fiber (O : OrbitChart r n) (x : X) :
    (O.w ⁻¹' {x}).Finite := by
  let _ := O.finite
  by_cases hx : x ∈ range O.w
  · obtain ⟨p,rfl⟩ := hx
    apply (Set.finite_range (fun g => O.act g p)).subset
    intro y hy
    exact (O.orbits p y).mp (show O.w y = O.w p from hy).symm
  · apply Set.finite_empty.subset
    exact fun y hy => (hx ⟨y,hy⟩).elim

/-- Extend the coordinate expression by zero outside the open source. -/
def express (P : Parameter) (a : P.Pts → Coord n) (x : Coord P.dim) : Coord n :=
  if hx : x ∈ P.region then a ⟨x,hx⟩ else 0

theorem express_eq (P : Parameter) (a : P.Pts → Coord n) (p : P.Pts) :
    express P a p.val = a p := by
  simp only [express,dite_eq_left p.property]

theorem express_smooth (P : Parameter) (hP : IsOpen P.region)
    (a : P.Pts → Coord n) (ha : ∀ p, ParamAt P a p) (x : Coord P.dim) (hx : x ∈ P.region) :
    ContDiffAt ℝ 1 (express P a) x := by
  let p : P.Pts := ⟨x,hx⟩
  obtain ⟨g,hg,he⟩ := ha p
  have hh : ContDiffAt ℝ ∞ g x := contDiffAt_of_eventually_differentiableAt hg
  apply (hh.of_le (by simp)).congr_of_eventuallyEq
  have hn : Subtype.val '' {y : P.Pts | g y.val = a y} ∈ 𝓝 x :=
    hP.isOpenMap_subtype_val.image_mem_nhds he
  filter_upwards [hn] with z hz
  obtain ⟨y,hy,rfl⟩ := hz
  exact (express_eq P a y).trans hy.symm

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam
end
