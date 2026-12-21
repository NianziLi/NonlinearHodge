import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledLineRelation
import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledProjectivePoints

/-!
# Reading the polarized line in the two affine chart types

First transport the homogeneous vector to the required elliptic lift
and vector bundle frame. Divide by the nonzero chart component there,
and include the degree-one theta factor for the same lattice shift.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled

open Filter Set Topology Examples
open scoped Manifold ContDiff NonlinearBKNMorphism.Examples.Square

local notation "F" => (ℂ × ℂ)
local notation "M" => ((ℂ × ℂ) × ℂ)
local notation "J" => 𝓘(ℂ,ℂ)
local notation "B" => (ModelWithCorners.prod J J)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

namespace Atlas
variable (A : Atlas S)

abbrev LineIndex (S : Type) := (S × ℂ) × Bool

def lineDomain (p : LineIndex S) : Set A.Projective :=
  {y | A.proj y ∈ A.domain p.1 ∧ (A.product p.1 y).2 ∈ (Twisted.coord p.2).source}

theorem lineDomain_open (p : LineIndex S) : IsOpen (A.lineDomain p) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have hp : y ∈ (A.product p.1).source := hy.1
  exact inter_mem ((A.product p.1).open_source.mem_nhds hp)
    (((A.product p.1).continuousAt hp).snd ((Twisted.coord p.2).open_source.mem_nhds hy.2))

theorem lineDomain_cover (y : A.Projective) : ∃ p, y ∈ A.lineDomain p := by
  let i := A.core.indexAt (A.proj y)
  obtain ⟨b,hb⟩ := Twisted.coord_cover (A.product i y).2
  exact ⟨(i,b),A.core.mem_baseSet_at _,hb⟩

def lineBase (p : LineIndex S) (y : A.Projective) : ℂ :=
  Square.chart p.1.2 (A.proj y).2

def lineParameter (p : LineIndex S) (y : A.Projective) : ℂ :=
  Twisted.coord p.2 (A.product p.1 y).2

def lineColumn (p : LineIndex S) (y : A.Projective) : F := col p.2 (A.lineParameter p y)

theorem lineColumn_ne (p : LineIndex S) (y : A.Projective) : A.lineColumn p y ≠ 0 :=
  col_ne _ _

theorem project_lineColumn (p : LineIndex S) {y : A.Projective} (hp : y ∈ A.lineDomain p) :
    A.project p.1.1 (A.proj y).1 (A.lineBase p y) (A.lineColumn p y) = y := by
  have hx : A.lineBase p y ∈ (Square.chart p.1.2).target := (Square.chart _).map_source hp.1.2
  rw [← A.project_in_frame _ _ hp.1.1 _ _ hx (A.lineColumn_ne p y),lineColumn,
    ray_col,lineParameter,(Twisted.coord p.2).left_inv hp.2,lineBase,
    Square.chart_right _ hp.1.2]
  exact (A.product p.1).left_inv hp.1

def lineShift (p : LineIndex S) (z : ℂ) := Square.chart p.1.2 (Square.π z) - z

theorem lineShift_mem {i s : S} {z : ℂ} {v : F} {p : LineIndex S}
    (hp : A.project i s z v ∈ A.lineDomain p) : lineShift p z ∈ Square.lattice := by
  have h : Square.π z ∈ (Square.chart p.1.2).source := hp.1.2
  exact (QuotientAddGroup.eq_zero_iff _).mp (show Square.π (lineShift p z) = 0 by
    rw [lineShift,map_sub,Square.chart_right _ h,sub_self])

def lineCoeff (p : LineIndex S) (i s : S) (z : ℂ) (v : F) : ℂ :=
  Factors.theta (lineShift p z) z /
    den p.2 (A.change i p.1.1 (lineShift p z) s z v)

theorem lineCoeff_ne {i s : S} (hi : s ∈ A.U i) {z : ℂ} {v : F} (hv : v ≠ 0)
    {p : LineIndex S} (hp : A.project i s z v ∈ A.lineDomain p) :
    A.lineCoeff p i s z v ≠ 0 := by
  let c := lineShift p z
  have hc := A.lineShift_mem hp
  have hj : s ∈ A.U p.1.1 := hp.1.1
  have hn : A.change i p.1.1 c s z v ≠ 0 := by
    intro h
    have e := A.comp i p.1.1 i s hi hj hi c hc _ (Square.lattice.neg_mem hc) z v
    rw [h,map_zero,add_neg_cancel,A.identity i s hi] at e
    exact hv e.symm
  refine div_ne_zero (Factors.theta_ne _ _) ((ray_mem _ hn).mp ?_)
  have he : A.product (p.1.1,p.1.2) (A.project i s z v) =
      ((s,Square.π z),ray (A.change i p.1.1 c s z v)) :=
    A.project_read i p.1.1 s hi hj p.1.2 z hp.1.2 hv
  have h : (A.product (p.1.1,p.1.2) (A.project i s z v)).2 ∈ (Twisted.coord p.2).source :=
    hp.2
  rwa [he] at h

theorem lineCoeff_shift {i j s : S} (hi : s ∈ A.U i) (hj : s ∈ A.U j)
    {z : ℂ} {v : F} {p : LineIndex S} (hp : A.project i s z v ∈ A.lineDomain p)
    {c t : ℂ} (hc : c ∈ Square.lattice) (ht : t ≠ 0) :
    A.lineCoeff p j s (z+c) (t • A.change i j c s z v) * (t * Factors.theta c z) =
      A.lineCoeff p i s z v := by
  have he : c + lineShift p (z+c) = lineShift p z := by
    rw [lineShift,lineShift,projection_add hc]
    abel
  have hl : lineShift p (z+c) ∈ Square.lattice := by
    have ho := A.lineShift_mem hp
    rw [← he] at ho
    exact (Square.lattice.add_mem_cancel_left hc).mp ho
  have hd (w : F) : den p.2 (t • w) = t * den p.2 w := by cases p.2 <;> rfl
  have hθ := Factors.theta_add hc hl z
  rw [he] at hθ
  rw [lineCoeff,lineCoeff,map_smul,A.comp i j p.1.1 s hi hj hp.1.1 c hc _ hl,he,hd,← hθ]
  by_cases hn : den p.2 (A.change i p.1.1 (lineShift p z) s z v) = 0
  · simp [hn]
  field_simp

theorem lineRelated_iff {i j s : S} (hi : s ∈ A.U i) (hj : s ∈ A.U j)
    {z z' : ℂ} {v v' : F} (hv : v ≠ 0) (hv' : v' ≠ 0)
    {p : LineIndex S} (hp : A.project i s z v ∈ A.lineDomain p) (l l' : ℂ) :
    A.LineRelated i j s z v l z' v' l' ↔ A.project i s z v = A.project j s z' v' ∧
      A.lineCoeff p i s z v * l = A.lineCoeff p j s z' v' * l' := by
  constructor
  · rintro ⟨c,hc,t,ht,rfl,rfl,rfl⟩
    refine ⟨?_,?_⟩
    · rw [A.project_scale _ _ _ _ ht,A.project_change i j s hi hj c hc]
    · rw [← mul_assoc,A.lineCoeff_shift hi hj hp hc ht]
  · rintro ⟨e,h⟩
    have hn := A.lineCoeff_ne hj hv' (p := p) (e ▸ hp)
    obtain ⟨c,hc,rfl,a,ha,he⟩ := (A.project_eq_iff i j s hi hj z z' hv hv').mp e
    have hw : v' = a⁻¹ • A.change i j c s z v := by rw [he,inv_smul_smul₀ ha]
    refine ⟨c,hc,a⁻¹,inv_ne_zero ha,rfl,hw,mul_left_cancel₀ hn ?_⟩
    rw [← mul_assoc,← h,hw,A.lineCoeff_shift hi hj hp hc (inv_ne_zero ha)]

end Atlas
end NonlinearBKNMorphism.Polarized.Jumping.Ruled
