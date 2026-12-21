import NonlinearBKNMorphism.Geometry.HarmonicMetric.CompactPositiveMean

/-!
# Gluing vertical positivity over a compact complex manifold

The map may have critical points. There is no assumption of local
triviality, and the cover of the base is obtained from compactness of
the total space.
-/

noncomputable section
namespace NonlinearBKNMorphism.HarmonicMetric.CompactPositive

open Filter Set Subfibrations Bochner Coupling.Global
open scoped Manifold Topology ContDiff

set_option maxHeartbeats 1000000

variable {A B X S : Type}
  [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [TopologicalSpace X] [ChartedSpace A X] [IsManifold 𝓘(ℂ,A) 1 X]
  [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]

local notation "IX" => 𝓘(ℝ,A)
local notation "IS" => 𝓘(ℝ,B)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℂ,A)
local notation "IB" => 𝓘(ℂ,B)

local instance : FiniteDimensional ℝ A := Module.Finite.trans (R := ℝ) ℂ A
local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance : IsManifold IC ∞ X := complexAtlasSmooth A X
local instance : IsManifold IX ∞ X := realAtlasOfComplex A X
local instance : IsManifold IB ∞ S := complexAtlasSmooth B S
local instance : IsManifold IS ∞ S := realAtlasOfComplex B S

variable (f : X → S) (hf : MDifferentiable 𝓘(ℂ,A) 𝓘(ℂ,B) f)

variable [CompactSpace X] [T2Space S] [SecondCountableTopology S]

include hf in
/-- A single global metric is strictly positive in every nonzero vertical
direction once this holds fiber by fiber for separately chosen metrics. -/
theorem glue (L : Bochner.Line.Atlas A X)
    (h : ∀ s, ∃ (u : X → ℝ) (hu : ContMDiff IX IR ∞ u), ∀ x, f x = s →
      ∀ v : A, D A B f x v = 0 → v ≠ 0 →
        0 < val (scale L u hu).c₁ x ![v,Complex.I • v]) :
    ∃ (u : X → ℝ) (hu : ContMDiff IX IR ∞ u), ∀ x, ∀ v : A, D A B f x v = 0 → v ≠ 0 →
      0 < val (scale L u hu).c₁ x ![v,Complex.I • v] := by
  let _ : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace B S
  choose u hu hp using h
  let M := fun s => scale L (u s) (hu s)
  let U := fun i => {s | ∀ x, f x = s → Positive (B := B) f (M i).c₁ x}
  obtain ⟨ρ,sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate IS isClosed_univ U
    (fun i => fiber_open f hf _ (M i).smooth_c₁)
    (fun s _ => Set.mem_iUnion.mpr ⟨s,hp s⟩)
  refine ⟨patched f ρ u,patched_smooth f hf ρ u hu,?_⟩
  intro x v hv hn
  rw [curvature_sum f hf ρ u hu L x hv]
  have hpos (i : S) (hi : i ∈ ρ.fintsupport (f x)) :
      0 < val (M i).c₁ x ![v,Complex.I • v] :=
    sub i ((ρ.mem_fintsupport_iff (f x) i).mp hi) x rfl v hv hn
  obtain ⟨i,hi⟩ := ρ.exists_pos_of_mem (mem_univ (f x))
  have hm := ρ.finsupport_subset_fintsupport (f x) ((ρ.mem_finsupport (f x)).mpr hi.ne')
  exact Finset.sum_pos' (fun j hj => mul_nonneg (ρ.nonneg j _) (hpos j hj).le)
    ⟨i,hm,mul_pos hi (hpos i hm)⟩

end NonlinearBKNMorphism.HarmonicMetric.CompactPositive
