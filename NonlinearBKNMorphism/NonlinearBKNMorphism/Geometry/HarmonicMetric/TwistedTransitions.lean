import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedCharts

/-!
# Complex atlas of the ruled surface

On a connected piece of a chart overlap the change of elliptic
coordinate is translation by a lattice element. The corresponding
fiber map is a constant unitary rotation in equal charts and a
rotation composed with inversion in opposite charts.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Twisted

open Set Filter Topology Complex Examples DegreeChange
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

variable (u : ℂ)

/-- Formula in the split coordinates over the universal cover. -/
def transition (i j : Bool) (c : ℂ) (x : Coord 2) : Coord 2 :=
  ![x 0+c,(weight u j c)⁻¹ * (if i = j then x 1 else (x 1)⁻¹)]

theorem transition_smooth (i j : Bool) (c : ℂ) (x : Coord 2) (h : i ≠ j → x 1 ≠ 0) :
    ContDiffAt ℂ ∞ (transition u i j c) x := by
  have hh : ∀ k : Fin 2, ContDiffAt ℂ ∞ (fun t : Coord 2 => t k) x :=
    contDiffAt_pi.mp contDiffAt_id
  apply contDiffAt_pi.mpr
  intro k
  fin_cases k
  · exact (hh 0).add contDiffAt_const
  · change ContDiffAt ℂ ∞ (fun t : Coord 2 =>
      (weight u j c)⁻¹ * (if i = j then t 1 else (t 1)⁻¹)) x
    by_cases hi : i = j
    · simp only [ite_eq_left hi]
      exact contDiffAt_const.mul (hh 1)
    · simp only [ite_eq_right hi]
      exact contDiffAt_const.mul ((hh 1).inv (h hi))

private theorem exchange (i j : Bool) (z w : ℂ) :
    coord j ((coord i).symm (weight u i z * w)) =
      weight u j z * (if i = j then w else w⁻¹) := by
  rw [coord_transition]
  cases i <;> cases j <;> simp [weight,mul_comm]

theorem change_param (i j : Bool) (b : ℂ) (x : Coord 2)
    (h : param u i x ∈ (chart u j b).source) :
    ∃ c ∈ Square.lattice, (i ≠ j → x 1 ≠ 0) ∧
      (chart u j b ∘ param u i) =ᶠ[𝓝 x] transition u i j c := by
  have hx : Square.π (x 0) ∈ (Square.chart b).source := h.1
  obtain ⟨c,hc⟩ := Square.chart_translation b (x 0) hx
  have hp := Square.chart_right b hx
  have e : Square.chart b (Square.π (x 0)) = x 0 + c := hc.self_of_nhds
  rw [e,map_add] at hp
  have hz : Square.π c = 0 := add_eq_left.mp hp
  refine ⟨c,(QuotientAddGroup.eq_zero_iff _).mp hz,?_,?_⟩
  · intro hij h₀
    have hn := coord_nonzero i j (weight u i (x 0) * x 1) h.2 hij
    exact hn (by rw [h₀,mul_zero])
  filter_upwards [hc.comp_tendsto (continuous_apply 0).continuousAt] with y hy
  have he : chart u j b (param u i y) 0 = y 0 + c := hy
  funext k
  fin_cases k
  · exact he
  · change chart u j b (param u i y) 1 =
      (weight u j c)⁻¹ * (if i = j then y 1 else (y 1)⁻¹)
    rw [chart_second,he,weight_add]
    change _ * coord j ((coord i).symm (weight u i (y 0) * y 1)) = _
    rw [exchange,mul_inv_rev,mul_assoc,inv_mul_cancel_left₀ (weight_ne _ _ _)]

theorem «change» (i j : Bool) (a b : ℂ) (y : Twisted u)
    (hi : y ∈ (chart u i a).source) (hj : y ∈ (chart u j b).source) :
    ∃ c ∈ Square.lattice, ∀ᶠ t in 𝓝 y,
      let x := chart u i a t
      chart u j b t = ![x 0+c,(weight u j c)⁻¹ * (if i = j then x 1 else (x 1)⁻¹)] ∧
        (i ≠ j → x 1 ≠ 0) := by
  have hp : param u i (chart u i a y) = y := (chart u i a).left_inv hi
  obtain ⟨c,hc,_,he⟩ := change_param u i j b (chart u i a y) (by rwa [hp])
  refine ⟨c,hc,?_⟩
  filter_upwards [he.comp_tendsto ((chart u i a).continuousAt hi),
    (chart u i a).open_source.eventually_mem hi,(chart u j b).open_source.eventually_mem hj]
      with t ht h₁ h₂
  have ht' : param u i (chart u i a t) = t := (chart u i a).left_inv h₁
  have h₃ := change_param u i j b (chart u i a t) (by rwa [ht'])
  refine ⟨?_,h₃.choose_spec.2.1⟩
  change chart u j b (param u i (chart u i a t)) = _ at ht
  rwa [ht'] at ht

theorem chart_cover (y : Twisted u) :
    ∃ p : Bool × ℂ, y ∈ (chart u p.1 p.2).source := by
  obtain ⟨i,hi⟩ := coord_cover (product u y).2
  obtain ⟨a,ha⟩ := Square.covering.surjective (product u y).1
  refine ⟨(i,a),?_,hi⟩
  change (product u y).1 ∈ (Square.chart a).source
  rw [← ha]
  exact (Square.covering.isLocalHomeomorph Square.π Square.lattice).apply_self_mem_localInverseAt_source

instance charts : ChartedSpace (Coord 2) (Twisted u) where
  atlas := Set.range (fun p : Bool × ℂ => chart u p.1 p.2)
  chartAt y := chart u (chart_cover u y).choose.1 (chart_cover u y).choose.2
  mem_chart_source y := (chart_cover u y).choose_spec
  chart_mem_atlas y := ⟨(chart_cover u y).choose,rfl⟩

instance manifold : IsManifold 𝓘(ℂ,Coord 2) ∞ (Twisted u) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨⟨i,a⟩,rfl⟩ ⟨⟨j,b⟩,rfl⟩ x hx
  obtain ⟨c,_,hn,he⟩ := change_param u i j b x hx.1.2
  exact ((transition_smooth u i j c x hn).congr_of_eventuallyEq he).contDiffWithinAt

end NonlinearBKNMorphism.Polarized.Jumping.Twisted

