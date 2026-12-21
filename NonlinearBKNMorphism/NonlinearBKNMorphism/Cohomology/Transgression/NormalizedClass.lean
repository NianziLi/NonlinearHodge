import NonlinearBKNMorphism.Cohomology.Transgression.FiberVolumeClass
import NonlinearBKNMorphism.Cohomology.Transgression.ClassOperations

/-!
# The normalized class of a fibration

The mean form is the raw pushforward divided by the actual fiber volume.
A closed pullback changes the normalized mean by precisely the base
class. Exact changes in the input leave the corrected class unchanged.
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

variable (α : Subfibrations.TwoForm (B × V) X)

/-- The mean form, using the unnormalized fiber power in the denominator. -/
def meanForm : Subfibrations.TwoForm B S :=
  fun s => (A.volume α s)⁻¹ • A.raw α s

def normalized : Subfibrations.TwoForm (B × V) X :=
  α - Subfibrations.pullTwo (B × V) f (A.meanForm α)

theorem corrected_mean (hv : ∀ s, A.volume α s ≠ 0) :
    A.corrected α (A.meanForm α) = 0 := by
  funext s
  simp only [corrected,meanForm,smul_inv_smul₀ (hv s),sub_self,Pi.zero_apply]

variable [ConnectedSpace S] {α β : Subfibrations.TwoForm (B × V) X}
    (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (hα : Subfibrations.SmoothTwo α) (cα : Subfibrations.ClosedTwo α)

include hf hα cα

theorem meanForm_eq (s : S) : A.meanForm α = (A.volume α s)⁻¹ • A.raw α := by
  funext t
  rw [meanForm,A.volume_constant hf hα cα t s]
  rfl

theorem meanForm_smooth : Subfibrations.SmoothTwo (A.meanForm α) := by
  rw [A.meanForm_eq hf hα cα (Classical.arbitrary S)]
  intro n p U ho hp
  exact (A.raw_smooth hα p U ho hp).const_smul (A.volume α (Classical.arbitrary S))⁻¹

theorem meanForm_closed : Subfibrations.ClosedTwo (A.meanForm α) := by
  rw [A.meanForm_eq hf hα cα (Classical.arbitrary S)]
  exact closed_smul (A.raw_closed hf hα cα) _

theorem normalized_closed : Subfibrations.ClosedTwo (A.normalized α) :=
  closed_sub hα cα (Subfibrations.SmoothTwo.pull hf (A.meanForm_smooth hf hα cα))
    (Subfibrations.ClosedTwo.pull hf (A.meanForm_closed hf hα cα))

variable (hβ : Subfibrations.SmoothTwo β) (cβ : Subfibrations.ClosedTwo β)
    {ξ : Subfibrations.TwoForm B S}
    (hξ : Subfibrations.SmoothTwo ξ) (cξ : Subfibrations.ClosedTwo ξ)
    (he : ExactTwo ((α - Subfibrations.pullTwo (B × V) f ξ) - β))

include hβ cβ hξ cξ he

theorem meanForm_class (hv : ∀ s, A.volume α s ≠ 0) :
    ExactTwo ((A.meanForm α - ξ) - A.meanForm β) := by
  let s := Classical.arbitrary S
  let γ := α - Subfibrations.pullTwo (B × V) f ξ
  have hγ : Subfibrations.SmoothTwo γ := smooth_corrected_input hf hα hξ
  have cγ : Subfibrations.ClosedTwo γ := closed_sub hα cα (hξ.pull hf) (cξ.pull hf)
  have hvol : A.volume β s = A.volume α s :=
    (A.volume_eq_of_exact_sub hf hγ cγ hβ cβ he s).symm.trans (A.volume_sub_pull hf hα hξ s)
  have h := (A.raw_exact_sub hf hγ cγ hβ cβ he).smul (A.volume α s)⁻¹
  have hw : A.raw γ = A.raw α - A.volume α s • ξ := by
    rw [show A.raw γ = _ from A.raw_sub_pull hf hα hξ]
    funext t
    rw [corrected,A.volume_constant hf hα cα t s]
    rfl
  rw [A.meanForm_eq hf hα cα s,A.meanForm_eq hf hβ cβ s,hvol]
  rw [hw,smul_sub,smul_sub,inv_smul_smul₀ (hv s)] at h
  exact h

theorem normalized_class (hv : ∀ s, A.volume α s ≠ 0) :
    ExactTwo (A.normalized α - A.normalized β) := by
  have hc := A.meanForm_class hf hα cα hβ cβ hξ cξ he hv
  have h := he.sub (hc.pull hf)
  have hw : Subfibrations.pullTwo (B × V) f ((A.meanForm α - ξ) - A.meanForm β) =
      Subfibrations.pullTwo (B × V) f (A.meanForm α) - Subfibrations.pullTwo (B × V) f ξ -
      Subfibrations.pullTwo (B × V) f (A.meanForm β) := by
    funext x
    rfl
  rw [hw] at h
  convert h using 1
  unfold normalized
  abel

end NonlinearBKNMorphism.Bochner.FiberAtlas

