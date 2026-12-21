import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Extension near a fiber

A cutoff pulled back from the base agrees with one over a neighborhood
of the entire fiber. The total space and the base may both be noncompact.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling

open Set Filter
open scoped Manifold Topology ContDiff

variable {A B X S : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace X] [ChartedSpace A X]
    [TopologicalSpace S] [T2Space S] [ChartedSpace B S] [IsManifold 𝓘(ℝ,B) ∞ S]
    {f : X → S} {g : X → ℝ} {U : Set S} {s : S}

/-- Extend a smooth function defined over an open base set so that it
is unchanged on all fibers over a smaller neighborhood. -/
theorem extend_near_fiber (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    (hg : ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,ℝ) ∞ g (f ⁻¹' U)) (ho : IsOpen U) (hs : s ∈ U) :
    ∃ h : X → ℝ, ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,ℝ) ∞ h ∧
      ∀ᶠ t in 𝓝 s, ∀ x, f x = t → g x = h x := by
  obtain ⟨a, _, ha⟩ := (SmoothBumpFunction.nhds_basis_tsupport
    (I := 𝓘(ℝ,B)) s).mem_iff.mp (ho.mem_nhds hs)
  refine ⟨fun x => a (f x) * g x, ?_, ?_⟩
  · intro x
    by_cases hx : f x ∈ U
    · exact (a.contMDiffAt.comp x (hf x)).mul
        (hg.contMDiffAt ((ho.preimage hf.continuous).mem_nhds hx))
    · have hn : f x ∉ tsupport a := fun h => hx (ha h)
      have hz := notMem_tsupport_iff_eventuallyEq.mp hn
      apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hz.comp_tendsto (hf.continuous.continuousAt (x := x))] with z h
      exact (congrArg (· * g z) (show a (f z) = 0 from h)).trans (zero_mul _)
  · filter_upwards [a.eventuallyEq_one] with t ht
    intro x hx
    rw [hx, show a t = 1 from ht, one_mul]

end NonlinearBKNMorphism.Coupling
