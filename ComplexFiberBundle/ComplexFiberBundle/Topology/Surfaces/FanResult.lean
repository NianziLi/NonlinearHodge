import ComplexFiberBundle.Topology.Surfaces.FanDisk
import ComplexFiberBundle.Topology.Surfaces.FanCoords

namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

open NzLean.HolomorphicConnections.PolygonFace
open scoped unitInterval

/-- Transfer the radial disk chart to the image of the closed fan neighborhood.
Its interior is exactly the image of the strict superlevel set of the peak. -/
theorem fan_result {g : ℕ} {X : Type} [TopologicalSpace X] (q : Fan g → X) (m : X → ℝ)
    (hm : Continuous m) (hp : ∀ x, m (q x) = peak x) (v : X) (hv : m v = 1)
    (hs : Function.Surjective q)
    (hd : ∃ h : {y : X // 3/4 ≤ m y} ≃ₜ Metric.closedBall (0 : ℂ) 1,
      ∀ y, ‖(h y : ℂ)‖ = 4 * (1 - m y.val)) :
    IsOpen (q '' {x | 3/4 < peak x}) ∧
    ∃ h : (q '' {x | 3/4 ≤ peak x}) ≃ₜ Metric.closedBall (0 : ℂ) 1,
      (∃ y : ↥(q '' {x | 3/4 ≤ peak x}), y.val = v ∧ (h y : ℂ) = 0) ∧
      (∀ (y : ↥(q '' {x | 3/4 ≤ peak x})) x,
        y.val = q x → ‖(h y : ℂ)‖ = 4 * (1 - peak x)) ∧
      (fun y => (h y : ℂ)) '' {y | y.val ∈ q '' {x | 3/4 < peak x}} =
        Metric.ball (0 : ℂ) 1 := by
  have him (P : ℝ → Prop) : q '' {x | P (peak x)} = {y | P (m y)} := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      show P (m (q x))
      rwa [hp]
    · intro hy
      obtain ⟨x,rfl⟩ := hs y
      refine ⟨x,?_,rfl⟩
      show P (peak x)
      rwa [← hp]
  have ho : q '' {x | 3/4 < peak x} = {y | 3/4 < m y} := him (3/4 < ·)
  have hc : q '' {x | 3/4 ≤ peak x} = {y | 3/4 ≤ m y} := him (3/4 ≤ ·)
  obtain ⟨h,hh⟩ := hd
  let k := Homeomorph.setCongr hc
  let e := k.trans h
  have he (y : ↥(q '' {x | 3/4 ≤ peak x})) : ‖(e y : ℂ)‖ = 4 * (1 - m y.val) :=
    hh (k y)
  refine ⟨?_,e,?_,?_,?_⟩
  · rw [ho]
    exact isOpen_lt continuous_const hm
  · have hv' : v ∈ q '' {x | 3/4 ≤ peak x} := by
      rw [hc]
      show 3/4 ≤ m v
      rw [hv]
      norm_num
    refine ⟨⟨v,hv'⟩,rfl,norm_eq_zero.mp ?_⟩
    rw [he]
    simp [hv]
  · intro y x hy
    rw [he,hy,hp]
  · rw [ho]
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      change 3/4 < m y.val at hy
      rw [Metric.mem_ball, dist_zero_right, he]
      linarith
    · intro hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      obtain ⟨y,hy⟩ := e.surjective ⟨z, mem_closedBall_zero_iff.mpr hz.le⟩
      have hy' : (e y : ℂ) = z := congrArg Subtype.val hy
      refine ⟨y,?_,hy'⟩
      show 3/4 < m y.val
      rw [← hy',he] at hz
      linarith

end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
