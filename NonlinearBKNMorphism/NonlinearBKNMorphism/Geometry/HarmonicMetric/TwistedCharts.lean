import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedSurface

/-!
# Split coordinates on the ruled surface

The chart inverses are globally continuous. Their restrictions to
a sheet of the elliptic covering parametrize the two affine pieces
of the projective bundle.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Twisted

open Set Filter Topology Complex Examples DegreeChange
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

variable (u : ℂ)

def coord : Bool → OpenPartialHomeomorph Sphere ℂ
  | false => affineChart
  | true => inftyChart

theorem coord_target (i : Bool) (w : ℂ) : w ∈ (coord i).target := by
  cases i
  · exact mem_univ _
  · exact ⟨mem_univ _,mem_univ _⟩

theorem coord_cover (v : Sphere) : ∃ i, v ∈ (coord i).source := by
  induction v using OnePoint.rec with
  | infty => exact ⟨true,mem_univ _,OnePoint.coe_ne_infty _⟩
  | coe w => exact ⟨false,OnePoint.coe_ne_infty _⟩

theorem coord_transition (i j : Bool) (w : ℂ) :
    coord j ((coord i).symm w) = if i = j then w else w⁻¹ := by
  by_cases h : i = j
  · rw [← h,ite_eq_left rfl]
    exact (coord i).right_inv (coord_target i w)
  rw [ite_eq_right h]
  cases i <;> cases j
  · contradiction
  · exact affine_switch ↑w
  · exact affine_switch ↑w
  · contradiction

theorem coord_nonzero (i j : Bool) (w : ℂ)
    (h : (coord i).symm w ∈ (coord j).source) (hne : i ≠ j) : w ≠ 0 := by
  rintro rfl
  have h₀ : switchChart ↑(0:ℂ) ≠ OnePoint.infty := by
    cases i <;> cases j
    · contradiction
    · exact h.2
    · exact h
    · contradiction
  exact h₀ switch_zero

def weight (i : Bool) (z : ℂ) : ℂ := if i then (ρ u z)⁻¹ else ρ u z

theorem weight_norm (i : Bool) (z : ℂ) : ‖weight u i z‖ = 1 := by
  cases i <;> simp [weight,ρ_norm]

theorem weight_ne (i : Bool) (z : ℂ) : weight u i z ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [weight_norm]; exact one_ne_zero)

theorem weight_add (i : Bool) (z w : ℂ) :
    weight u i (z+w) = weight u i z * weight u i w := by
  cases i <;> simp [weight,ρ_add,mul_comm]

theorem weight_continuous (i : Bool) : Continuous (weight u i) := by
  cases i
  · exact ρ_continuous u
  · exact (ρ_continuous u).inv₀ (ρ_ne u)

def param (i : Bool) (x : Coord 2) : Twisted u :=
  (Square.π (x 0), (coord i).symm (weight u i (x 0) * x 1))

theorem param_raw (i : Bool) (x : Coord 2) :
    param u i x = if i then raw u (x 0) 1 (x 1) else raw u (x 0) (x 1) 1 := by
  cases i
  · apply (product u).injective
    rw [ite_eq_right Bool.false_ne_true,raw_finite u _ _ _ one_ne_zero,div_one]
    rfl
  · rw [ite_eq_left rfl]
    apply (product u).injective
    change (Square.π (x 0),switchChart ↑((ρ u (x 0))⁻¹ * x 1)) = _
    by_cases h : x 1 = 0
    · rw [h,mul_zero,switch_zero,raw_zero]
    rw [switch_coe (mul_ne_zero (inv_ne_zero (ρ_ne _ _)) h), raw_finite u _ _ _ h,
      mul_inv, inv_inv,one_div]

theorem param_continuous (i : Bool) : Continuous (param u i) := by
  have hc : Continuous (coord i).symm :=
    continuous_iff_continuousAt.mpr fun w => (coord i).symm.continuousAt (coord_target i w)
  exact (Square.covering.continuous.comp (continuous_apply _)).prodMk
    (hc.comp (((weight_continuous u i).comp (continuous_apply _)).mul (continuous_apply _)))

def chart (i : Bool) (a : ℂ) : OpenPartialHomeomorph (Twisted u) (Coord 2) where
  source := (product u) ⁻¹' ((Square.chart a).source ×ˢ (coord i).source)
  target := {x | x 0 ∈ (Square.chart a).target}
  toFun y :=
    let z := Square.chart a (product u y).1
    ![z,(weight u i z)⁻¹ * coord i (product u y).2]
  invFun := param u i
  map_source' _ h := (Square.chart a).map_source h.1
  map_target' x h := by
    refine ⟨?_,(coord i).map_target (coord_target i _)⟩
    change Square.π (x 0) ∈ (Square.chart a).source
    rw [← Square.chart_symm a]
    exact (Square.chart a).map_target h
  left_inv' y h := by
    apply (product u).injective
    let z := Square.chart a (product u y).1
    apply Prod.ext
    · exact Square.chart_right _ h.1
    · change (coord i).symm (weight u i z * ((weight u i z)⁻¹ * coord i (product u y).2)) = _
      rw [mul_inv_cancel_left₀ (weight_ne _ _ _),(coord i).left_inv h.2]
  right_inv' x h := by
    have he := (Square.chart a).right_inv (show x 0 ∈ (Square.chart a).target from h)
    rw [Square.chart_symm] at he
    funext k
    fin_cases k
    · exact he
    · change (weight u i (Square.chart a (Square.π (x 0))))⁻¹ *
        coord i ((coord i).symm (weight u i (x 0) * x 1)) = x 1
      rw [he,(coord i).right_inv (coord_target i _),inv_mul_cancel_left₀ (weight_ne _ _ _)]
  open_source := ((Square.chart a).open_source.prod (coord i).open_source).preimage
    (product u).continuous
  open_target := (Square.chart a).open_target.preimage (continuous_apply _)
  continuousOn_toFun := by
    intro y h
    have hy := (product u).continuous.continuousAt (x := y)
    have hz := ((Square.chart a).continuousAt h.1).comp hy.fst
    have hw := ((coord i).continuousAt h.2).comp hy.snd
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro k
    fin_cases k
    · exact hz
    · exact (((weight_continuous u i).continuousAt.comp hz).inv₀ (weight_ne u i _)).mul hw
  continuousOn_invFun := (param_continuous u i).continuousOn

theorem chart_symm (i : Bool) (a : ℂ) : ⇑(chart u i a).symm = param u i := rfl

theorem chart_first (i : Bool) (a : ℂ) (y : Twisted u) :
    chart u i a y 0 = Square.chart a (product u y).1 := rfl

theorem chart_second (i : Bool) (a : ℂ) (y : Twisted u) :
    chart u i a y 1 = (weight u i (chart u i a y 0))⁻¹ * coord i (product u y).2 := rfl

theorem chart_target (i : Bool) (a w : ℂ) : ![a,w] ∈ (chart u i a).target :=
  (Square.covering.isLocalHomeomorph Square.π Square.lattice).self_mem_localInverseAt_target

end NonlinearBKNMorphism.Polarized.Jumping.Twisted

