import NonlinearBKNMorphism.Cohomology.Transgression.GlobalTransgression
import NonlinearBKNMorphism.Cohomology.Transgression.FiberBasis

/-!
# Independence of the choices in fiber integration

The two atlases may use unrelated source and base reference measures,
different submersion charts, vertical bases and partitions of unity. The
reference two-forms may also vary provided they determine the same
vertical orientation.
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

variable {O' : Subfibrations.TwoForm (B × V) X}
    {b : Module.Basis (Fin (2*k)) ℝ V} (R : FiberAtlas f b O')
    {γ : X → (B × V) [⋀^Fin (2*k+l)]→L[ℝ] ℝ}

/-- Compare the two induced orientations in the product charts of A. -/
def SameOrientation (O' : Subfibrations.TwoForm (B × V) X) : Prop :=
  ∀ s i t, t ∈ ((A.atlas s).patch i).chart.target → t.1 ∈ (A.q s).target →
    (A.atlas s).orientation e O' i t = (A.atlas s).orientation e O i t

theorem pushforward_eq_of_orientation (ho : A.SameOrientation O')
    (hγ : A.Regular γ) (hγ' : R.Regular γ) :
    A.pushforward γ = R.pushforward γ := by
  funext s
  apply ContinuousAlternatingMap.ext
  intro a
  let c := A.q s
  let d := R.q s
  have hc := A.mem s
  have hr := R.mem s
  have hi := (A.inverse s).contMDiffAt (c.open_target.mem_nhds (c.map_source hc))
  have hd : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ d (c.symm (c s)) := by
    rw [c.left_inv hc]
    exact (R.forward s).contMDiffAt (d.open_source.mem_nhds hr)
  have ha : DifferentiableAt ℝ (d ∘ c.symm) (c s) :=
    (contMDiffAt_iff_contDiffAt.mp (hd.comp (c s) hi)).differentiableAt (by simp)
  have he : fderiv ℝ (d ∘ c.symm) (c s) =
      (D B B d s).comp (D B B c.symm (c s)) := by
    have hh := mfderiv_comp (c s) (hd.mdifferentiableAt (by simp))
      (hi.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv,c.left_inv hc] at hh
    exact hh
  have hab (i : Fin l) : fderiv ℝ (d ∘ c.symm) (c s) ((D B B c s ∘ a) i) =
      (D B B d s ∘ a) i := by
    rw [he]
    exact congrArg (D B B d s)
      (MetricTensor.chartInverse_forward c (A.forward s) (A.inverse s) s hc (a i))
  obtain ⟨P,hP⟩ := exists_pushForm_basis b (A.atlas s) O' γ
  rw [A.pushforward_apply hγ,R.pushforward_apply hγ',
    pushForm_change _ hc ha hr (R.orients s) (hγ' s) _ hab P,hP]
  apply fiberIntegral_congr
  intro i z hz
  unfold formCoeff
  rw [ho s i _ hz (c.map_source hc)]

theorem pushforward_eq (R : FiberAtlas f b O)
    (hγ : A.Regular γ) (hγ' : R.Regular γ) :
    A.pushforward γ = R.pushforward γ :=
  A.pushforward_eq_of_orientation R (fun _ _ _ _ _ => rfl) hγ hγ'

variable {α : Subfibrations.TwoForm (B × V) X}

theorem volume_eq_of_orientation (ho : A.SameOrientation O')
    (hα : Subfibrations.SmoothTwo α) : A.volume α = R.volume α := by
  funext s
  rw [volume, volume, A.pushforward_eq_of_orientation R (l := 0) ho
    (A.regular_power hα k) (R.regular_power hα k)]

theorem raw_eq_of_orientation (ho : A.SameOrientation O')
    (hα : Subfibrations.SmoothTwo α) : A.raw α = R.raw α := by
  funext s
  rw [raw,raw,A.pushforward_eq_of_orientation R (l := 2) ho
    (A.regular_power hα (k+1)) (R.regular_power hα (k+1))]

theorem corrected_eq_of_orientation (ho : A.SameOrientation O')
    (hα : Subfibrations.SmoothTwo α) (ζ : Subfibrations.TwoForm B S) :
    A.corrected α ζ = R.corrected α ζ := by
  funext s
  rw [corrected,corrected,A.raw_eq_of_orientation R ho hα,A.volume_eq_of_orientation R ho hα]


variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [IsManifold 𝓘(ℂ,B) 1 S] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] {Ω : Subfibrations.TwoForm B S}
    (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

theorem degree_eq_of_orientation (ho : A.SameOrientation O')
    (hα : Subfibrations.SmoothTwo α) (ζ : Subfibrations.TwoForm B S) :
    A.transgressedDegree hΩ α ζ = R.transgressedDegree hΩ α ζ := by
  rw [transgressedDegree,transgressedDegree,A.corrected_eq_of_orientation R ho hα]

/-- In particular the transgressed degree is independent of all auxiliary
choices in the two atlases for the same oriented fibration. -/
theorem degree_independent (R : FiberAtlas f b O) (hα : Subfibrations.SmoothTwo α)
    (ζ : Subfibrations.TwoForm B S) :
    A.transgressedDegree hΩ α ζ = R.transgressedDegree hΩ α ζ :=
  A.degree_eq_of_orientation R hΩ (fun _ _ _ _ _ => rfl) hα ζ

end NonlinearBKNMorphism.Bochner.FiberAtlas

