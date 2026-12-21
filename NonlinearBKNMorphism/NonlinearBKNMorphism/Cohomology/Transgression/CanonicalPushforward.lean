import NonlinearBKNMorphism.Cohomology.Transgression.AtlasIndependence
import NonlinearBKNMorphism.Cohomology.Transgression.FiberVolumeClass

/-!
# Intrinsic pushforward of smooth differential forms

A smooth submersion of compact manifolds, a relative dimension and
an orienting form are enough to specify a unique integral of each
smooth differential form. No auxiliary chart family, integration
measure or lifting of tangent vectors is part of the input.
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
    [BorelSpace B] [BorelSpace X] [T2Space X] [CompactSpace X]
    [IsManifold 𝓘(ℝ,B × V) ∞ X] [T2Space S] [CompactSpace S] [IsManifold 𝓘(ℝ,B) ∞ S]
    (hk : Module.finrank ℝ V = 2*k)
    (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (onto : ∀ x, Function.Surjective (D (B × V) B f x))
    (hO : Subfibrations.SmoothTwo O)
    (hv : ∀ x (v : Fin (2*k) → B × V), LinearIndependent ℝ v →
      (∀ i, D (B × V) B f x (v i) = 0) → exteriorPower k (val O x) v ≠ 0)

include hf onto hO hv

theorem exists_atlas (e : Module.Basis (Fin (2*k)) ℝ V) :
    Nonempty (FiberAtlas f e O) := by
  apply FiberAtlas.nonempty e hf onto hO
  intro x L hi hL
  exact hv x (L ∘ e)
    (e.linearIndependent.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr hi)) (fun i => hL (e i))

include hk

/-- There is one differential form representing every local fiber
integral, with any choice of vertical basis and auxiliary measures. -/
theorem existsUnique_pushforward
    (γ : X → (B × V) [⋀^Fin (2*k+l)]→L[ℝ] ℝ)
    (hg : ∀ p : B × V → X, ∀ U : Set (B × V), IsOpen U →
      ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ p U →
        ContDiffOn ℝ ∞ (fun z => (γ (p z)).compContinuousLinearMap
          (D (B × V) (B × V) p z)) U) :
    ∃! η : S → B [⋀^Fin l]→L[ℝ] ℝ, ∀ (e : Module.Basis (Fin (2*k)) ℝ V)
        (A : FiberAtlas f e O), η = A.pushforward γ := by
  let b := Module.finBasisOfFinrankEq ℝ V hk
  obtain ⟨P⟩ := exists_atlas hf onto hO hv b
  have h (e : Module.Basis (Fin (2*k)) ℝ V) (A : FiberAtlas f e O) : A.Regular γ := by
    intro s i t ht
    exact (hg _ _ ((A.atlas s).patch i).chart.open_target ((A.atlas s).inverse i)).contDiffAt
      (((A.atlas s).patch i).chart.open_target.mem_nhds ht)
  exact ⟨P.pushforward γ,fun e A => P.pushforward_eq A (h b P) (h e A),fun _ he => he b P⟩

/-- For any smooth input form the fiber volume and raw transgression
are uniquely determined, and the raw transgression is smooth. -/
theorem existsUnique_transgression {α : Subfibrations.TwoForm (B × V) X}
    (hα : Subfibrations.SmoothTwo α) :
    ∃! t : (S → ℝ) × Subfibrations.TwoForm B S,
      Subfibrations.SmoothTwo t.2 ∧
      ∀ (e : Module.Basis (Fin (2*k)) ℝ V) (A : FiberAtlas f e O),
        t = (A.volume α, A.raw α) := by
  let b := Module.finBasisOfFinrankEq ℝ V hk
  obtain ⟨P⟩ := exists_atlas hf onto hO hv b
  refine ⟨(P.volume α,P.raw α),⟨P.raw_smooth hα,?_⟩,fun _ h => h.2 b P⟩
  intro e A
  have ho : P.SameOrientation O := fun _ _ _ _ _ => rfl
  exact Prod.ext (P.volume_eq_of_orientation A ho hα) (P.raw_eq_of_orientation A ho hα)

/-- For a closed orienting form the raw transgression is closed and
the fiber volume is a single strictly positive real number. -/
theorem existsUnique_closed_transgression [ConnectedSpace S]
    (surj : Function.Surjective f) (cO : Subfibrations.ClosedTwo O) :
    ∃! t : ℝ × Subfibrations.TwoForm B S,
      0 < t.1 ∧ Subfibrations.SmoothTwo t.2 ∧ Subfibrations.ClosedTwo t.2 ∧
      ∀ (e : Module.Basis (Fin (2*k)) ℝ V) (A : FiberAtlas f e O) (s : S),
        t = (A.volume O s, A.raw O) := by
  let b := Module.finBasisOfFinrankEq ℝ V hk
  obtain ⟨P⟩ := exists_atlas hf onto hO hv b
  let x := Classical.arbitrary S
  refine ⟨(P.volume O x,P.raw O),⟨P.volume_pos surj x,P.raw_smooth hO,
    P.raw_closed hf hO cO,?_⟩,fun _ h => h.2.2.2 b P x⟩
  intro e A s
  have ho : P.SameOrientation O := fun _ _ _ _ _ => rfl
  exact Prod.ext ((P.volume_constant hf hO cO x s).trans
    (congrFun (P.volume_eq_of_orientation A ho hO) s)) (P.raw_eq_of_orientation A ho hO)


/-- The unique volume and raw form, now defined without an atlas argument. -/
def powers {α : Subfibrations.TwoForm (B × V) X} (hα : Subfibrations.SmoothTwo α) :=
  (existsUnique_transgression hk hf onto hO hv hα).exists.choose

theorem powers_eq {α : Subfibrations.TwoForm (B × V) X} (hα : Subfibrations.SmoothTwo α)
    {e : Module.Basis (Fin (2*k)) ℝ V} (A : FiberAtlas f e O) :
    powers hk hf onto hO hv hα = (A.volume α,A.raw α) :=
  (existsUnique_transgression hk hf onto hO hv hα).exists.choose_spec.2 e A

variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [IsManifold 𝓘(ℂ,B) 1 S] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] {Ω : Subfibrations.TwoForm B S}
    (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

/-- The geometric degree, using only the smooth submersion and the forms. -/
def geometricDegree {α : Subfibrations.TwoForm (B × V) X}
    (hα : Subfibrations.SmoothTwo α) (ζ : Subfibrations.TwoForm B S) : ℝ :=
  let p := powers hk hf onto hO hv hα
  twoDegree Ω hΩ (fun s => p.2 s - p.1 s • ζ s)

theorem geometricDegree_eq {α : Subfibrations.TwoForm (B × V) X}
    (hα : Subfibrations.SmoothTwo α) (ζ : Subfibrations.TwoForm B S)
    {e : Module.Basis (Fin (2*k)) ℝ V} (A : FiberAtlas f e O) :
    geometricDegree hk hf onto hO hv hΩ hα ζ = A.transgressedDegree hΩ α ζ := by
  unfold geometricDegree
  rw [powers_eq hk hf onto hO hv hα A]
  rfl

end NonlinearBKNMorphism.Bochner.FiberAtlas

