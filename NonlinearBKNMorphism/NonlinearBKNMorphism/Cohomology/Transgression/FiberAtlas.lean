import NonlinearBKNMorphism.Cohomology.Transgression.FiberProjection
import NonlinearBKNMorphism.Geometry.Correspondence.SubmersionCover

/-!
# Oriented fiber atlases for compact submersions

The same vertical basis normalizes Haar measure in each product chart.
A two-form that has nonzero vertical top power determines the orientation.
Auxiliary measures are obtained from continuous positive metrics and
need not be specified by the geometric data.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open MeasureTheory Set Coupling.Global TopologicalSpace
open scoped Manifold ContDiff

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]
    [MeasurableSpace B] [MeasurableSpace V] [BorelSpace V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [MeasurableSpace X]
    [TopologicalSpace S] [ChartedSpace B S] {k : ℕ}

/-- A choice of base chart at each point, with a finite oriented family
of adapted product charts over it. -/
structure FiberAtlas (f : X → S) (e : Module.Basis (Fin (2*k)) ℝ V)
    (O : Subfibrations.TwoForm (B × V) X) where
  μ : Measure X
  τ : Measure B
  q : S → OpenPartialHomeomorph S B
  mem : ∀ s, s ∈ (q s).source
  forward : ∀ s, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (q s) (q s).source
  inverse : ∀ s, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (q s).symm (q s).target
  atlas : ∀ s, SubmersionAtlas μ τ e.addHaar f (q s)
  orients : ∀ s, (atlas s).Orients e O

variable {f : X → S} {O : Subfibrations.TwoForm (B × V) X}
    (e : Module.Basis (Fin (2*k)) ℝ V)
    (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (hO : Subfibrations.SmoothTwo O)
    (hv : ∀ x (L : V →L[ℝ] B × V), Function.Injective L →
      (∀ v, D (B × V) B f x (L v) = 0) → exteriorPower k (val O x) (L ∘ e) ≠ 0)

omit [BorelSpace V] in
include hf hO hv in
/-- Vertical nondegeneracy gives a nonzero orientation coefficient in
every smooth submersion chart. -/
theorem SubmersionAtlas.orients_of_vertical
    {μ : Measure X} {τ : Measure B} {ν : Measure V} {q : OpenPartialHomeomorph S B}
    (P : SubmersionAtlas μ τ ν f q)
    (hi : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ q.symm q.target) : P.Orients e O := by
  refine ⟨hO, ?_⟩
  intro i t ht hy
  let c := (P.patch i).chart
  let L := (D (B × V) (B × V) c.symm t).comp (ContinuousLinearMap.inr ℝ B V)
  have hinj : Function.Injective L := by
    have left (v : V) : D (B × V) (B × V) c (c.symm t) (L v) = (0, v) := by
      have h := MetricTensor.forward_chartInverse c (P.forward i) (P.inverse i)
        (c.symm t) (c.map_target ht) (0, v)
      rw [MetricTensor.chartInverse, c.right_inv ht] at h
      exact h
    intro v w he
    have h := left v
    rw [he, left] at h
    exact (congrArg Prod.snd h).symm
  have hver (v : V) : D (B × V) B f (c.symm t) (L v) = 0 :=
    (P.inverse_projects_D hf hi i ht hy (0, v)).trans (map_zero _)
  have h := hv (c.symm t) L hinj hver
  change exteriorPower k ((val O (c.symm t)).compContinuousLinearMap
    (D (B × V) (B × V) c.symm t)) (fun j => (0, e j)) ≠ 0
  rw [exteriorPower_comp]
  exact h

variable [BorelSpace B] [BorelSpace X] [T2Space X] [CompactSpace X]
    [IsManifold 𝓘(ℝ,B × V) ∞ X] [T2Space S] [CompactSpace S] [IsManifold 𝓘(ℝ,B) ∞ S]

/-- Existence of an oriented fiber atlas without prescribing either an
auxiliary source metric or a volume form on the base. -/
theorem FiberAtlas.nonempty (e : Module.Basis (Fin (2*k)) ℝ V)
    (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (onto : ∀ x, Function.Surjective (D (B × V) B f x))
    (hO : Subfibrations.SmoothTwo O)
    (hv : ∀ x (L : V →L[ℝ] B × V), Function.Injective L →
      (∀ v, D (B × V) B f x (L v) = 0) → exteriorPower k (val O x) (L ∘ e) ≠ 0) :
    Nonempty (FiberAtlas f e O) := by
  classical
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (B × V) X
  let b := Module.finBasis ℝ B
  obtain ⟨σ, _, _, A, ha, _⟩ := VolumeAtlas.exists_subordinate b (fun _ : Set S => True)
    (fun _ _ _ h => h) (fun _ => ⟨univ, isOpen_univ, mem_univ _, trivial⟩)
  obtain ⟨g⟩ := MetricTensor.exists_continuous (X := X) (b.prod e)
  let μ := g.volume (b.prod e) 0
  have inv (c : OpenPartialHomeomorph X (B × V))
      (cf : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ c c.source)
      (ci : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ c.symm c.target) :
      Nonempty (DensityChart.InverseDensity μ (b.addHaar.prod e.addHaar) c) := by
    rw [← Module.Basis.prod_addHaar]
    exact ⟨g.chartInverseDensity (b.prod e) 0 c cf ci⟩
  obtain ⟨C, hC, cov⟩ := SubmersionAtlas.refine_base hf onto inv ha
  choose i hi using C.covers
  let P (s : S) := Classical.choice (cov (i s))
  exact ⟨{
    μ := μ
    τ := b.addHaar
    q := fun s => (C.patch (i s)).chart
    mem := hi
    forward := fun s => hC.forward (i s)
    inverse := fun s => hC.inverse (i s)
    atlas := P
    orients := fun s => (P s).orients_of_vertical e hf hO hv (hC.inverse (i s)) }⟩

end NonlinearBKNMorphism.Bochner

