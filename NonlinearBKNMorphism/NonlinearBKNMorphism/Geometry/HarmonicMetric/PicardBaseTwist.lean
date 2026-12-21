import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardPositiveBase
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernTensor

/-!
# Positivity after an integral twist from the base

Tensoring the global line with a high power pulled back from the
curve makes its curvature positive on the total space. The vertical
curvature in the split charts is unchanged at every power.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled.Branch
open Set Filter Topology Manifold
open scoped Manifold ContDiff Classical
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open Coupling.Global Subfibrations Bochner Bochner.Line.Atlas
local notation "J" => 𝓘(ℂ,ℂ)
local notation "M" => ((ℂ × ℂ) × ℂ)
local notation "K" => 𝓘(ℂ,M)
local notation "Z" => Coord 2
local notation "J₂" => 𝓘(ℂ,Coord 2)
local notation "R" => 𝓘(ℝ,M)
local notation "R₂" => 𝓘(ℝ,Coord 2)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S]
    [IsManifold 𝓘(ℂ,ℂ) ∞ S] (B : Branch S)

open Graphs Graphs.SmoothMorphism Transgression

def baseTwist (L : Line.Atlas M B.atlas.Projective) (A : Line.Atlas ℂ S) (n : ℕ) :=
  L.tensor ((pullback B.atlas.base (B.atlas.base_hol.mdifferentiable (by simp)) A).tensorPower n)

theorem twist_c₁ (L : Line.Atlas M B.atlas.Projective) (A : Line.Atlas ℂ S) (n : ℕ) :
    (B.baseTwist L A n).c₁ = L.c₁ + (n : ℝ) • pullTwo M B.atlas.base A.c₁ := by
  rw [baseTwist,c₁_tensor,c₁_tensorPower,c₁_pullback]

theorem twist_split {L : Line.Atlas M B.atlas.Projective} {s : S}
    (h : B.SplitCurvature L s) (A : Line.Atlas ℂ S) (n : ℕ) :
    B.SplitCurvature (B.baseTwist L A n) s := by
  intro b z v w
  have he : D M ℂ B.atlas.base (B.fiberPlot s b z) (D Z M (B.fiberPlot s b) z v) = 0 := by
    have hk : D Z M (B.fiberPlot s b) z v ∈
        LinearMap.range (D Z M (B.fiberPlot s b) z).toLinearMap := ⟨v,rfl⟩
    rw [B.fiberPlot_exact] at hk
    exact hk
  rw [B.twist_c₁]
  let x := B.fiberPlot s b z
  let d := D Z M (B.fiberPlot s b) z
  change val L.c₁ x ![d v,d w] +
    (n : ℝ) * val (pullTwo M B.atlas.base A.c₁) x ![d v,d w] = _
  rw [val_pull]
  have hz : D M ℂ B.atlas.base x (d v) = 0 := he
  rw [hz,(val A.c₁ _).map_coord_zero (0 : Fin 2) rfl,mul_zero,add_zero]
  exact h b z v w

theorem positive_twist [CompactSpace S]
    {L : Line.Atlas M B.atlas.Projective} (hp : B.RelPositive L)
    {A : Line.Atlas ℂ S} (ha : Subfibrations.Hermitian (complexJ ℂ S) A.c₁) :
    ∃ N : ℕ, ∀ n ≥ N,
      Subfibrations.Hermitian (complexJ M B.atlas.Projective) (B.baseTwist L A n).c₁ := by
  let _ := realAtlasOfComplex ℂ S
  let _ := realAtlasOfComplex M B.atlas.Projective
  let I := complexJ M B.atlas.Projective
  let Q := pullTwo M B.atlas.base A.c₁
  have hr : ContMDiff R 𝓘(ℝ,ℂ) ∞ B.atlas.base := fun x =>
    smoothAt_of_complex (B.atlas.base_hol x)
  have ph := pseudoHolomorphic_of_smooth B.atlas.base_hol hr
  have hq : SmoothTwo Q := SmoothTwo.pull hr ha.1
  have ca : Continuous (Subfibrations.diagonal I L.c₁) := continuous_diagonal_of_smooth L.smooth_c₁
  have cb : Continuous (Subfibrations.diagonal I Q) := continuous_diagonal_of_smooth hq
  have test (z : TangentBundle R B.atlas.Projective) :
      Subfibrations.diagonal I Q z = A.c₁ (B.atlas.base z.1)
        ![D M ℂ B.atlas.base z.1 z.2,Complex.I • D M ℂ B.atlas.base z.1 z.2] :=
    congrFun (diagonal_pull ph A.c₁) z
  have pos (z : TangentBundle R B.atlas.Projective) (hn : D M ℂ B.atlas.base z.1 z.2 ≠ 0) :
      0 < Subfibrations.diagonal I Q z := by
    rw [test]
    exact ha.2.2 ⟨_,D M ℂ B.atlas.base z.1 z.2⟩ hn
  have nonneg (z) : 0 ≤ Subfibrations.diagonal I Q z := by
    by_cases h : D M ℂ B.atlas.base z.1 z.2 = 0
    · rw [test,h]
      exact ((A.c₁ _).map_coord_zero (0 : Fin 2) rfl).ge
    exact (pos z h).le
  have vert (z : TangentBundle R B.atlas.Projective) (hz : z.2 ≠ 0) (h : Subfibrations.diagonal I Q z = 0) :
      0 < Subfibrations.diagonal I L.c₁ z :=
    hp z.1 z.2 (Classical.byContradiction fun hn => (pos z hn).ne' h) hz
  obtain ⟨r,_,h⟩ := positiveOnBundle _ _ ca cb (diagonal_smul I L.c₁) (diagonal_smul I Q)
    nonneg vert
  obtain ⟨N,hN⟩ := exists_nat_gt r
  refine ⟨N,fun n hn => ⟨(B.baseTwist L A n).smooth_c₁,(B.baseTwist L A n).type_c₁,?_⟩⟩
  rw [B.twist_c₁]
  exact h n (hN.le.trans (Nat.cast_le.mpr hn))

end NonlinearBKNMorphism.Polarized.Jumping.Ruled.Branch
