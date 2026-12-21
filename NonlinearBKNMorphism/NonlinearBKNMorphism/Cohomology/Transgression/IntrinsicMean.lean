import NonlinearBKNMorphism.Cohomology.Transgression.SliceProjection
import NonlinearBKNMorphism.Cohomology.Transgression.FiberOrientation

/-!
# The minimal-coupling correction of Remark 6.15

The mean-zero condition is imposed on the fiber comoment. The descent
of the sum of the horizontal block and that comoment agrees with the
normalized global integral of the two exterior powers.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.FiberAtlas

open Set MeasureTheory Coupling.Global
open scoped Manifold ContDiff Topology

variable {B V X S : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℂ V] [TopologicalSpace X] [ChartedSpace (B × V) X]
    [TopologicalSpace S] [ChartedSpace B S]
    [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace V] [BorelSpace V]
    [BorelSpace B] [BorelSpace X] [T2Space X] [CompactSpace X]
    [IsManifold 𝓘(ℝ,B × V) ∞ X] [T2Space S] [CompactSpace S] [IsManifold 𝓘(ℝ,B) ∞ S]
    {Y : S → Type*} [∀ s, TopologicalSpace (Y s)] [∀ s, ChartedSpace V (Y s)]
    [∀ s, IsManifold 𝓘(ℂ,V) 1 (Y s)] [∀ s, CompactSpace (Y s)]
    [∀ s, MeasurableSpace (Y s)] [∀ s, BorelSpace (Y s)] [∀ s, SecondCountableTopology (Y s)]
    {f : X → S} {O : Subfibrations.TwoForm (B × V) X}
    {M : X → Coupling.TwoForm B} {L : X → B →L[ℝ] B × V}

local instance : FiniteDimensional ℝ V := Module.Finite.trans (R := ℝ) ℂ V

/-- The geometric mean is the unique solution of the minimal-coupling
identity. It is smooth, even before imposing parallelism on the comoment. -/
theorem minimal_geometricMean (P : Submersion (B × V) B V f)
    (hO : Subfibrations.SmoothTwo O) (cO : Subfibrations.ClosedTwo O)
    (hr : ∀ x a, D (B × V) B f x (L x a) = a)
    (orth : ∀ x a v, D (B × V) B f x v = 0 → val O x ![L x a,v] = 0)
    (hL : Subfibrations.SmoothTwo (total (B × V) f (block O L)))
    (hM : Subfibrations.SmoothTwo (total (B × V) f M))
    (cover : HamiltonianCover V f O L M)
    (F : ∀ s, FiberSlice V (Y s) f s O) (mean : ∀ s, (F s).MeanZero M) :
    let onto : ∀ x, Function.Surjective (D (B × V) B f x) := fun x a => ⟨L x a,hr x a⟩
    let hk : Module.finrank ℝ V = 2 * Module.finrank ℂ V := by
      rw [← Module.finrank_mul_finrank ℝ ℂ V,Complex.finrank_real_complex]
    let ζ := geometricMean hk P.smooth onto hO (vertical_power_ne P.smooth onto F) hO
    Subfibrations.SmoothTwo ζ ∧
      (∀ x u v, val O x ![L x u,L x v] + M x ![u,v] = val ζ (f x) ![u,v]) ∧
      ∀ η : Subfibrations.TwoForm B S, Subfibrations.SmoothTwo η →
        (∀ x u v, val O x ![L x u,L x v] + M x ![u,v] = val η (f x) ![u,v]) → η = ζ := by
  intro onto hk ζ
  obtain ⟨ξ,⟨hs,he⟩,uniq⟩ := minimal_coupling P hO cO orth hL hM cover
  obtain ⟨A⟩ := exists_atlas P.smooth onto hO (vertical_power_ne P.smooth onto F)
    (realReference V)
  have eq : ζ = ξ := by
    unfold ζ
    rw [geometricMean_eq _ _ _ _ _ _ A]
    funext s
    obtain ⟨x,hx⟩ := P.surjective s
    let : Nonempty (Y s) := ⟨(F s).e.symm ⟨x,hx⟩⟩
    exact A.mean_eq_correction (F s) P.smooth L hr orth (mean s) he
  rw [eq]
  exact ⟨hs,he,fun η hη h => uniq η ⟨hη,h⟩⟩

end NonlinearBKNMorphism.Bochner.FiberAtlas

