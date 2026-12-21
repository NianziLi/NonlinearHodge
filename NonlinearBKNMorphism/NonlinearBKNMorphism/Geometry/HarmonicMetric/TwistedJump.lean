import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedIsometry
import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedModification
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ModifiedLattice
import NonlinearBKNMorphism.Geometry.HarmonicMetric.RulingObstruction

/-!
# Failure of continuous cscK choice along the elementary modification

On the real path the splitting has unitary multiplier a/b for t ≠ 0,
and the central transition is the identity. We take the two affine
charts of the modified frame. Each individual surface admits a form
of constant scalar curvature in its polarization. But no choices in
this class, even just for t close to zero, are continuous at the two
marked points in these charts.
-/

noncomputable section
open Set Filter Topology Complex
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

namespace NonlinearBKNMorphism.Polarized.Jumping.Twisted

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 220000

def realTwist (t : ℝ) : ℂ := Lattice.a t / Lattice.b t

theorem unit_realTwist (t : ℝ) : ‖realTwist t‖ = 1 := by
  obtain ⟨ha,hb⟩ := Lattice.unitary t
  simp [realTwist,ha,hb]

theorem realTwist_ne {t : ℝ} (ht : t ≠ 0) : realTwist t ≠ 1 := by
  have hb : Lattice.b t ≠ 0 := norm_ne_zero_iff.mp (by rw [(Lattice.unitary t).2]; exact one_ne_zero)
  exact mt (div_eq_one_iff_eq hb).mp
    (Lattice.distinct (Lattice.real_mem t) (by exact_mod_cast ht))

theorem realTwist_zero : realTwist 0 = 1 := by
  simp [realTwist,Lattice.a,Lattice.b,Lattice.plus,Lattice.minus]

abbrev family (t : ℝ) : Surface where
  Y := Twisted (realTwist t)
  ι := Bool × ℂ
  L := polarization (realTwist t)
  p := if ht : t = 0 then patch (realTwist t) false 0 else modifiedP (realTwist t) t ht
  q := if ht : t = 0 then patch (realTwist t) true 0 else modifiedQ (realTwist t) t ht

theorem family_p {t : ℝ} (ht : t ≠ 0) :
    (family t).p = modifiedP (realTwist t) t ht := by simp [family,ht]

theorem family_q {t : ℝ} (ht : t ≠ 0) :
    (family t).q = modifiedQ (realTwist t) t ht := by simp [family,ht]

theorem pair_flip {t : ℝ} (ht : t ≠ 0) :
    ∀ᶠ x in 𝓝 (point t), (rotation (realTwist t) 1).e ((family t).p.param x) =
      (family t).q.param (flip t x) := by
  let u := realTwist t
  have h₀ : point t 1 ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast ht)) (by norm_num)
  have h₁ : flip t (point t) ∈ (modifiedQ u t ht).dom := by
    rw [flip_point ht]
    exact hq u t ht
  have h₂ : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  rw [family_p ht,family_q ht]
  filter_upwards [(modifiedP u t ht).openDom.eventually_mem (hp u t ht),
    (flip_hol ht).continuousAt.eventually ((modifiedQ u t ht).openDom.eventually_mem h₁),
    (continuous_apply (1 : Fin 2)).continuousAt.eventually_ne h₀] with x hx hy hn
  rw [source _ _ ht x hx,rotate_one,target _ _ ht _ hy]
  change raw u (x 0) (x 1 + t) (-(x 1)) =
    raw u (x 0) (1 + t * (-2 / (t:ℂ) - (x 1)⁻¹)) 1
  rw [← scale u (x 0) (1 + t * (-2 / (t:ℂ) - (x 1)⁻¹)) 1 (-(x 1)) (neg_ne_zero.mpr hn),
    mul_one]
  congr 1
  field_simp
  ring

theorem forced {t : ℝ} (ht : t ≠ 0) {om : Forms 2 (family t).Y} (hc : (family t).Csc om) :
    t^4 * om (family t).p (point t) axis (I • axis) =
      16 * om (family t).q 0 axis (I • axis) := by
  let p := (family t).p
  let q := (family t).q
  have hP : point t ∈ p.dom := by unfold p; rw [family_p ht]; exact hp _ _ _
  have hQ : 0 ∈ q.dom := by unfold q; rw [family_q ht]; exact hq _ _ _
  let f := rotation (realTwist t) 1
  have hi : pull f om = om :=
    sign_isometry _ (unit_realTwist _) (realTwist_ne ht) hc.1 hc.2.1 hc.2.2
  have h := hc.1.2 (move f p) q (point t) (flip t) hP
    (by rwa [flip_point ht]) (flip_hol ht) (pair_flip ht) axis (I • axis)
  change pull f om p (point t) axis (I • axis) = _ at h
  rw [hi,flip_point ht,flip_derivative ht axis rfl,
    flip_derivative ht (I • axis) (by simp [axis])] at h
  change t^4 * om p (point t) axis (I • axis) = 16 * om q 0 axis (I • axis)
  rw [h,map_smul (om q 0) (4/t^2 : ℝ),smul_apply,
    map_smul (om q 0 axis) (4/t^2 : ℝ),smul_eq_mul,smul_eq_mul]
  field_simp
  ring

theorem fiberwise (t : ℝ) : ∃ om : Forms 2 (family t).Y, (family t).Csc om := by
  obtain ⟨om,h₁,h₂,_,h₃⟩ := polarized_product (realTwist t)
  exact ⟨om,h₁,h₂,4 * Real.pi,h₃⟩

theorem central_q : 0 ∈ (family 0).q.dom := by
  have h : (family 0).q = patch (realTwist 0) true 0 := by simp [family]
  rw [h]
  exact mem_target (realTwist 0) true (0 : Coord 2)

theorem no_limits (om : ∀ t, Forms 2 (family t).Y)
    (hc : ∀ᶠ t in 𝓝[≠] (0:ℝ), (family t).Csc (om t)) {x y : ℝ} (hy : 0 < y)
    (hp : Tendsto (fun t => om t (family t).p (point t) axis (I • axis)) (𝓝[≠] 0) (𝓝 x))
    (hq : Tendsto (fun t => om t (family t).q 0 axis (I • axis)) (𝓝[≠] 0) (𝓝 y)) : False := by
  have h₁ := ((show Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).pow 4).mul hp
  have h₂ := (tendsto_const_nhds (x := (16:ℝ)) (f := 𝓝[≠] (0:ℝ))).mul hq
  have h := tendsto_nhds_unique_of_eventuallyEq h₁ h₂ (by
    filter_upwards [hc,self_mem_nhdsWithin] with t h ht using forced ht h)
  linarith

/-- This rules out continuity, with no assumptions about how the
cscK representatives on distinct fibers are chosen. -/
theorem obstruction (om : ∀ t, Forms 2 (family t).Y)
    (hc : ∀ᶠ t in 𝓝 (0:ℝ), (family t).Csc (om t))
    (hp : ContinuousAt (fun z : ℝ × Coord 2 => om z.1 (family z.1).p z.2) (0,0))
    (hr : ContinuousAt (fun z : ℝ × Coord 2 => om z.1 (family z.1).q z.2) (0,0)) :
    False := by
  have ht : Continuous (fun t : ℝ => (t,point t)) := by
    apply continuous_id.prodMk
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact Complex.continuous_ofReal.neg.div_const 2
  have hz : point 0 = 0 := by funext i; fin_cases i <;> simp [point]
  rw [← hz] at hp
  have hp₀ : 0 < om 0 (family 0).q 0 axis (I • axis) :=
    ((hc.self_of_nhds.1.1 (family 0).q).2.2 _ central_q).2.2.1 axis
      (by intro he; have e := congrFun he 1; simp [axis] at e)
  exact no_limits om (hc.filter_mono nhdsWithin_le_nhds) hp₀
    (((hp.comp (f := fun t => (t,point t)) ht.continuousAt).clm_apply
      continuousAt_const).clm_apply continuousAt_const).continuousWithinAt
    (((hr.comp (f := fun t => (t,0)) (continuousAt_id.prodMk_nhds continuousAt_const)).clm_apply
      continuousAt_const).clm_apply continuousAt_const).continuousWithinAt

theorem counterexample :
    (∀ t, ∃ om : Forms 2 (family t).Y, (family t).Csc om) ∧
    ¬∃ om : ∀ t, Forms 2 (family t).Y,
      (∀ᶠ t in 𝓝 (0:ℝ), (family t).Csc (om t)) ∧
      ContinuousAt (fun z : ℝ × Coord 2 => om z.1 (family z.1).p z.2) (0,0) ∧
      ContinuousAt (fun z : ℝ × Coord 2 => om z.1 (family z.1).q z.2) (0,0) := by
  refine ⟨fiberwise,?_⟩
  rintro ⟨om,hc,hp,hr⟩
  exact obstruction om hc hp hr

end NonlinearBKNMorphism.Polarized.Jumping.Twisted

