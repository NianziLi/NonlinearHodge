import NonlinearBKNMorphism.Analysis.ChernLu.HyperbolicTile

/-!
# Closed hyperbolic surfaces by geodesic triangles

The triangles have disjoint open interiors, while the closed triangles
cover the surface. Every side occurs twice. At a vertex, the incident
corner sectors partition the circle of directions, cut along one ray.
Neither the total area nor a sum of angles is supplied.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.HalfPlane

open Real Filter Set MeasureTheory Bochner Function
open scoped Topology Manifold ContDiff

/-- The angle used in the sector computation is the negative of
the tangent inclination, in ordinary upper-half-plane coordinates. -/
theorem Arc.tangent (C : Arc) {x : ℝ} (h : |C.abscissa x| < 1) :
    HasDerivAt C.height (-Real.tan (C.turn x)) x := by
  have hc : C.height = fun t => C.radius * Real.cos (C.turn t) := by
    funext t
    rw [Arc.turn,Real.cos_arcsin]
    rfl
  have he := ((Real.hasDerivAt_cos (C.turn x)).comp x (C.turn_deriv h)).const_mul C.radius
  have hm := C.pos
  have hp : 0 < Real.cos (C.turn x) := by
    rw [Arc.turn,Real.cos_arcsin]
    apply Real.sqrt_pos_of_pos
    have ht := abs_lt.mp h
    nlinarith
  rw [hc] at he ⊢
  rw [show -Real.tan (C.turn x) = C.radius * (-Real.sin (C.turn x) *
      (C.radius * Real.cos (C.turn x))⁻¹) by
    rw [Real.tan_eq_sin_div_cos]
    field_simp]
  exact he

theorem Arc.circle (C : Arc) {x : ℝ} (h : |C.abscissa x| < 1) :
    C.height x ^ 2 = C.radius ^ 2 - (x - C.centre) ^ 2 := by
  have hr := C.pos
  have hh : 0 ≤ 1 - C.abscissa x ^ 2 := by
    obtain ⟨hl,hu⟩ := abs_lt.mp h
    nlinarith
  rw [Arc.height,mul_pow,Real.sq_sqrt hh,Arc.abscissa]
  field_simp

theorem Arc.turn_range (C : Arc) {x : ℝ} (h : |C.abscissa x| < 1) :
    C.turn x ∈ Ioo (-(π / 2)) (π / 2) :=
  ⟨Real.neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp h).1,
    Real.arcsin_lt_pi_div_two.mpr (abs_lt.mp h).2⟩

theorem Arc.tangent_ratio (C : Arc) {x : ℝ} (h : |C.abscissa x| < 1) :
    Real.tan (C.turn x) = (x - C.centre) / C.height x := by
  have hx := abs_lt.mp h
  rw [Arc.turn,Real.tan_eq_sin_div_cos,Real.sin_arcsin hx.1.le hx.2.le,
    Real.cos_arcsin,Arc.height,Arc.abscissa]
  ring

theorem Triangle.apex (T : Triangle) : T.lower.turn T.b < T.upper.turn T.b := by
  have hb : T.b ∈ Icc T.a T.b := right_mem_Icc.mpr T.ab.le
  have ha : T.a ∈ Icc T.a T.b := left_mem_Icc.mpr T.ab.le
  have h := T.left _ (left_mem_Ico.mpr T.ab)
  have ha' := pow_lt_pow_left₀ h (T.lower.height_pos (T.lo _ ha)).le (by decide : (2:ℕ) ≠ 0)
  rw [T.lower.circle (T.lo _ ha),T.upper.circle (T.hi _ ha)] at ha'
  have hb' := congrArg (fun z => z ^ 2) T.meet
  rw [T.lower.circle (T.lo _ hb),T.upper.circle (T.hi _ hb)] at hb'
  have hc : T.upper.centre < T.lower.centre := by
    by_contra! he
    nlinarith [mul_nonneg (sub_nonneg.mpr T.ab.le) (sub_nonneg.mpr he)]
  have ht : Real.tan (T.lower.turn T.b) < Real.tan (T.upper.turn T.b) := by
    rw [T.lower.tangent_ratio (T.lo _ hb),T.upper.tangent_ratio (T.hi _ hb),T.meet]
    exact div_lt_div_of_pos_right (by linarith) (T.upper.height_pos (T.hi _ hb))
  exact (Real.strictMonoOn_tan.lt_iff_lt (T.lower.turn_range (T.lo _ hb))
    (T.upper.turn_range (T.hi _ hb))).mp ht

theorem Triangle.angle_pos (T : Triangle) (j : Fin 3) : 0 < T.angle j := by
  have ha : T.a ∈ Icc T.a T.b := left_mem_Icc.mpr T.ab.le
  fin_cases j
  · change 0 < π / 2 + T.lower.turn T.a
    linarith [(T.lower.turn_range (T.lo _ ha)).1]
  · change 0 < π / 2 - T.upper.turn T.a
    exact sub_pos.mpr (T.upper.turn_range (T.hi _ ha)).2
  · change 0 < T.upper.turn T.b - T.lower.turn T.b
    exact sub_pos.mpr T.apex

def Triangle.vertex (T : Triangle) : Fin 3 → ℝ × ℝ :=
  ![(T.a,T.lower.height T.a), (T.a,T.upper.height T.a), (T.b,T.lower.height T.b)]

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ,B) ∞ S]
    {g : MetricTensor B S}
    {F V E : Type*}

def sector (a : F → Tile g) (t : F × Fin 3 → ℝ) (j : F × Fin 3) :=
  Ico (t j) (t j + (a j.1).T.angle j.2)

/-- The local chart, incidence and vertex data of a finite geodesic
triangulation. The abstract vertices are identified with points on
the surface. The two occurrences of an edge share their endpoints. -/
structure Triangulation (g : MetricTensor B S) (F V E : Type*) where
  face : F → Tile g
  extended : ∀ i, (face i).e '' (face i).T.closed ⊆ (face i).c.target
  cover : (⋃ i, (face i).closedRegion) = univ
  disjoint : Pairwise (fun i j => Disjoint (face i).region (face j).region)
  point : V → S
  distinct : Injective point
  vertex : F × Fin 3 → V
  corners : ∀ i j, point (vertex (i,j)) =
    (face i).c.symm ((face i).e ((face i).T.vertex j))
  sides : (F × Fin 3) ≃ (E × Bool)
  ends : E → Set V
  incidence : ∀ i j, ends (sides (i,j)).1 = {vertex (i,j),vertex (i,j+1)}
  start : F × Fin 3 → ℝ
  full : ∀ v, (⋃ k : {j // vertex j = v}, sector face start k.val) = Ico 0 (2 * π)
  separate : ∀ v, Pairwise (fun k l : {j // vertex j = v} =>
    Disjoint (sector face start k.val) (sector face start l.val))

namespace Triangulation

variable [Fintype F] [Fintype V] [Fintype E] (A : Triangulation g F V E)

omit [Fintype E] in
include A in
theorem angle_sum : (∑ i, ∑ j, (A.face i).T.angle j) = Fintype.card V * (2 * π) := by
  classical
  let a (j : F × Fin 3) := (A.face j.1).T.angle j.2
  have hs (v : V) : (∑ k : {j // A.vertex j = v}, a k) = 2 * π := by
    have h := measureReal_iUnion_fintype (μ := volume)
      (f := fun k : {j // A.vertex j = v} => sector A.face A.start k.val)
      (A.separate v) (fun _ => measurableSet_Ico) (fun _ => measure_Ico_lt_top.ne)
    rw [A.full,volume_real_Ico_of_le (by positivity),sub_zero] at h
    refine (Finset.sum_congr rfl fun j _ => ?_).trans h.symm
    rw [sector,volume_real_Ico_of_le (le_add_of_nonneg_right ((A.face _).T.angle_pos _).le),add_sub_cancel_left]
  have h := Fintype.sum_fiberwise A.vertex a
  rw [Fintype.sum_prod_type] at h
  refine h.symm.trans ?_
  simp only [hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

omit [Fintype V] in
include A in
theorem sides_count : (Fintype.card F : ℝ) * 3 = (Fintype.card E : ℝ) * 2 := by
  have h := Fintype.card_congr A.sides
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool] at h
  exact_mod_cast h

/-- The usual Euler characteristic in the finite triangulation. -/
def euler (F V E : Type*) [Fintype F] [Fintype V] [Fintype E] : ℤ :=
  Fintype.card V - (Fintype.card E : ℤ) + Fintype.card F

variable [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] [CompactSpace S]

include A in
theorem area {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ B) :
    (g.volume b 1).real Set.univ = -(2 * π) * euler F V E := by
  let μ := g.volume b 1
  let _ : IsLocallyFiniteMeasure μ := g.locallyFinite _ _
  have hn : μ (⋃ i, ((A.face i).closedRegion \ (A.face i).region)) = 0 :=
    measure_iUnion_null fun i => (A.face i).frontier_null b
  have hu : univ =ᵐ[μ] ⋃ i, (A.face i).region := by
    have he : ∀ᵐ s ∂μ, s ∉ ⋃ i, ((A.face i).closedRegion \ (A.face i).region) := by
      rw [ae_iff]
      simp only [not_not]
      exact hn
    filter_upwards [he] with s hs
    constructor
    · intro h
      rw [← A.cover] at h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      refine mem_iUnion.mpr ⟨i,?_⟩
      by_contra h'
      exact hs (mem_iUnion.mpr ⟨i,hi,h'⟩)
    · exact fun _ => trivial
  have he := measureReal_iUnion_fintype (μ := μ) (f := fun i => (A.face i).region)
    A.disjoint (fun i => (A.face i).region_open.measurableSet)
  change μ.real _ = _
  rw [measureReal_def,measure_congr hu,← measureReal_def,he]
  unfold μ
  simp_rw [Tile.measure_region]
  rw [Finset.sum_sub_distrib,A.angle_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold euler
  push_cast
  linear_combination π * A.sides_count

end Triangulation
end NonlinearBKNMorphism.ChernLu.Normal.HalfPlane
