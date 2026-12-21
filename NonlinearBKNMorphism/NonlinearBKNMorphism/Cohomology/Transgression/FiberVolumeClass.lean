import NonlinearBKNMorphism.Cohomology.Transgression.FiberStokes
import NonlinearBKNMorphism.Cohomology.Transgression.ExactTransgression
import NonlinearBKNMorphism.Cohomology.Transgression.ConstantVolume

/-!
# The volume of a fiber depends on the restricted de Rham class

The integral of a vertical exact top form vanishes. Consequently the
top power is unchanged in integral by an exact variation of the closed
two-form. Adding a pullback does not even change the vertical coefficient.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.FiberAtlas

open MeasureTheory Set Filter Coupling.Global SubmersionAtlas
open scoped Topology ContDiff Manifold

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]
    [MeasurableSpace B] [MeasurableSpace V] [BorelSpace V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [MeasurableSpace X]
    [TopologicalSpace S] [ChartedSpace B S] {k l : ℕ}
    {f : X → S} {O : Subfibrations.TwoForm (B × V) X}
    {e : Module.Basis (Fin (2*k)) ℝ V}
    (A : FiberAtlas f e O)

variable {α β : Subfibrations.TwoForm (B × V) X}
    (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (hα : Subfibrations.SmoothTwo α) (cα : Subfibrations.ClosedTwo α)

include hf hα cα

theorem volume_constant [PreconnectedSpace S] (s t : S) :
    A.volume α s = A.volume α t :=
  A.volume_constant_of_zero hα (A.volume_d_zero hf hα cα) s t

theorem volume_eq_of_exact_sub (hβ : Subfibrations.SmoothTwo β)
    (cβ : Subfibrations.ClosedTwo β) (h : ExactTwo (α - β)) (s : S) :
    A.volume α s = A.volume β s := by
  rw [A.volume_apply hα,A.volume_apply hβ]
  cases k with
  | zero =>
    apply fiberIntegral_congr
    intro i z hz
    simp only [volumeCoeff,verticalCoeff,powerPlot,exteriorPower,pow_zero]
  | succ m =>
    obtain ⟨σ,hσ⟩ := exact_power_sub m hα cα hβ cβ h
    let P := A.atlas s
    have hg : P.RegularForm σ := fun i t ht =>
      (hσ _ _ (P.patch i).chart.open_target (P.inverse i) t ht).1
    have hy := (A.q s).map_source (A.mem s)
    apply sub_eq_zero.mp
    unfold fiberVolume
    rw [← fiberIntegral_sub ((A.orients s).volume_regular hα)
      ((A.orients s).volume_regular hβ) hy]
    refine Eq.trans ?_ ((A.orients s).fiber_stokes hf hg hy)
    refine fiberIntegral_congr _ fun i z hz => ?_
    have he := (hσ _ _ (P.patch i).chart.open_target (P.inverse i) (A.q s s,z) hz).2
    unfold volumeCoeff verticalCoeff inProduct
    rw [he,ContinuousAlternatingMap.sub_apply,mul_sub]
    rfl

omit cα in
theorem volume_sub_pull {ζ : Subfibrations.TwoForm B S}
    (hζ : Subfibrations.SmoothTwo ζ) (s : S) :
    A.volume (α - Subfibrations.pullTwo (B × V) f ζ) s = A.volume α s := by
  rw [A.volume_apply (smooth_corrected_input hf hα hζ), A.volume_apply hα]
  exact (A.atlas s).fiberVolume_sub_pull e O α ζ hf (A.inverse s) ((A.q s).map_source (A.mem s))

end NonlinearBKNMorphism.Bochner.FiberAtlas

