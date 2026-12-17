import ComplexFiberBundle.Geometry.WeilCriterion.WeilCurveProjection
import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilHomPower

/-! # Simultaneous local projections onto kernels of powers -/

noncomputable section

open Filter TopologicalSpace Topology
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil.Remak

local notation "IC" => 𝓘(ℂ, ℂ)

/-- A common neighborhood supports holomorphic extensions of all the kernel
projections through order `d`. At the center the actual kernels may be larger.
Higher indices are filled with the zero map. -/
theorem CurveFrames.power_projection_cover {S ι V : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] {O : ι → Opens S}
    {J : ι → ι → S → ℂ →L[ℂ] ℂ} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (e : CurveFrames O J) {A : Bundle O V} (N : Hom A A)
    (d : ℕ) {i : ι} {s : S} (hs : s ∈ O i) :
    ∃ (U : Opens S) (P : ℕ → S → V →L[ℂ] V), U ≤ O i ∧ s ∈ U ∧
      (∀ n, MDifferentiableOn IC 𝓘(ℂ,V →L[ℂ] V) (P n) U) ∧
      ∀ t, t ∈ U → t ≠ s → ∀ n ≤ d, ∀ x,
        ((N.matrix i t)^n) (P n t x) = 0 ∧ (((N.matrix i t)^n) x = 0 → P n t x = x) := by
  choose P hp hk using fun n => e.local_kernel_projection hs ((N.power n).hol i)
  have h : ∀ᶠ t in 𝓝 s, ∀ n ∈ Set.Iic d,
      MDifferentiableAt IC 𝓘(ℂ,V →L[ℂ] V) (P n) t ∧
      (t ≠ s → ∀ x, ((N.matrix i t)^n) (P n t x) = 0 ∧
        (((N.matrix i t)^n) x = 0 → P n t x = x)) := by
    apply (eventually_all_finite (Set.finite_Iic d)).mpr
    intro n _
    exact (hp n).and (eventually_nhdsWithin_iff.mp (hk n))
  have hi : ∀ᶠ t in 𝓝 s, t ∈ O i := (O i).isOpen.mem_nhds hs
  obtain ⟨U, sub, op, mem⟩ := mem_nhds_iff.mp (hi.and h)
  refine ⟨⟨U, op⟩, fun n => if n ≤ d then P n else 0,
    fun t ht => (sub ht).1, mem, ?_, ?_⟩
  · intro n
    by_cases hn : n ≤ d
    · simp only [if_pos hn]
      exact fun t ht => ((sub ht).2 n hn).1.mdifferentiableWithinAt
    · simp only [if_neg hn]
      exact mdifferentiableOn_const
  · intro t ht hts n hn x
    simp only [if_pos hn]
    exact ((sub ht).2 n hn).2 hts x

end NonlinearHodge.PaperGeometry.Weil.Remak
