import NonlinearBKNMorphism.Geometry.Subfibrations.AdaptedMatrix

/-!
A global atlas for the two nested subspaces of the tangent bundle along
a map. The first block measures the base derivative. The middle block
is tangent to an immersed fiber, and the last block gives coordinates
on the normal quotient.
-/

noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology
namespace NonlinearBKNMorphism.Subfibrations

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  (E B W N : Type*)
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B] [NormedSpace ℝ B]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedSpace ℝ W]
  [NormedAddCommGroup N] [NormedSpace 𝕜 N] [NormedSpace ℝ N]
  {A T : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace T] [ChartedSpace E T]

local notation "R" => B × W × N

/-- Real tangent coordinates with smooth or holomorphic overlap maps,
according to the scalar field. The two predicates refer to the actual
vectors before changing coordinates. -/
structure FlagAtlas (vertical tangent : T → A → Prop) where
  source : T → Set T
  isOpen : ∀ i, IsOpen (source i)
  mem : ∀ i, i ∈ source i
  forward : T → T → A →ₗ[ℝ] R
  inverse : T → T → R →ₗ[ℝ] A
  left : ∀ i x, x ∈ source i → Function.LeftInverse (inverse i x) (forward i x)
  right : ∀ i x, x ∈ source i → Function.LeftInverse (forward i x) (inverse i x)
  base : ∀ i x, x ∈ source i → ∀ v, vertical x v ↔ (forward i x v).1 = 0
  fiber : ∀ i x, x ∈ source i → ∀ v,
    tangent x v ↔ (forward i x v).1 = 0 ∧ (forward i x v).2.2 = 0
  change : T → T → T → R →L[𝕜] R
  reads : ∀ i j x, x ∈ source i → x ∈ source j → ∀ v,
    change i j x v = forward j x (inverse i x v)
  regular : ∀ i j x, x ∈ source i → x ∈ source j →
    ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,R →L[𝕜] R) ∞ (change i j) x

namespace FlagAtlas
variable {𝕜 E B W N} {vertical tangent : T → A → Prop}
  (F : FlagAtlas 𝕜 E B W N vertical tangent)

theorem identity (i x : T) (h : x ∈ F.source i) (v : R) : F.change i i x v = v := by
  rw [F.reads i i x h h,F.right i x h]

theorem cocycle (i j k x : T) (hi : x ∈ F.source i) (hj : x ∈ F.source j)
    (hk : x ∈ F.source k) (v : R) :
    F.change j k x (F.change i j x v) = F.change i k x v := by
  rw [F.reads i j x hi hj,F.reads j k x hj hk,F.left j x hj,F.reads i k x hi hk]

theorem relative (i j x : T) (hi : x ∈ F.source i) (hj : x ∈ F.source j) (v : R) :
    (F.change i j x v).1 = 0 ↔ v.1 = 0 := by
  rw [F.reads i j x hi hj,← F.base j x hj,F.base i x hi,F.right i x hi]

theorem tangential (i j x : T) (hi : x ∈ F.source i) (hj : x ∈ F.source j) (v : R) :
    ((F.change i j x v).1 = 0 ∧ (F.change i j x v).2.2 = 0) ↔ v.1 = 0 ∧ v.2.2 = 0 := by
  rw [F.reads i j x hi hj,← F.fiber j x hj,F.fiber i x hi,F.right i x hi]

def frame (i x : T) : W →ₗ[ℝ] A :=
  (F.inverse i x).comp ((LinearMap.inr ℝ B (W × N)).comp (LinearMap.inl ℝ W N))

theorem frame_injective (i x : T) (hi : x ∈ F.source i) : Function.Injective (F.frame i x) := by
  intro u v h
  exact congrArg (fun z : R => z.2.1) ((F.right i x hi).injective h :
    ((0,u,0) : R) = (0,v,0))

theorem frame_range (i x : T) (hi : x ∈ F.source i) (v : A) :
    v ∈ (F.frame i x).range ↔ tangent x v := by
  constructor
  · rintro ⟨w,rfl⟩
    rw [F.fiber _ _ hi]
    change (F.forward i x (F.inverse i x (0,w,0))).1 = 0 ∧
      (F.forward i x (F.inverse i x (0,w,0))).2.2 = 0
    rw [F.right i x hi]
    exact ⟨rfl,rfl⟩
  · intro h
    obtain ⟨h₁,h₂⟩ := (F.fiber i x hi v).mp h
    exact ⟨(F.forward i x v).2.1,by
      change F.inverse i x (0, (F.forward i x v).2.1,0) = _
      rw [← h₁,← h₂]
      exact F.left i x hi v⟩

end FlagAtlas

namespace Adapted

variable (D G : Type*) [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedSpace ℝ G]

/-- Differential matrices in local charts along an immersion. -/
structure Data (vertical tangent : T → A → Prop) where
  source : T → Set T
  near : ∀ i, source i ∈ 𝓝 i
  forward : T → T → A →ₗ[ℝ] G
  inverse : T → T → G →ₗ[ℝ] A
  left : ∀ i x, x ∈ source i → Function.LeftInverse (inverse i x) (forward i x)
  right : ∀ i x, x ∈ source i → Function.LeftInverse (forward i x) (inverse i x)
  d : T → T → D →L[𝕜] G
  p : T → T → G →L[𝕜] B
  injective : ∀ i, Function.Injective (d i i)
  onto : ∀ i, Function.Surjective ((p i i).comp (d i i))
  smooth_d : ∀ i x, x ∈ source i → ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,D →L[𝕜] G) ∞ (d i) x
  smooth_p : ∀ i x, x ∈ source i → ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,G →L[𝕜] B) ∞ (p i) x
  base : ∀ i x, x ∈ source i → ∀ v, vertical x v ↔ p i x (forward i x v) = 0
  fiber : ∀ i x, x ∈ source i → ∀ v,
    tangent x v ↔ vertical x v ∧ forward i x v ∈ (d i x).range
  change : T → T → T → G →L[𝕜] G
  reads : ∀ i j x, x ∈ source i → x ∈ source j → ∀ v,
    change i j x v = forward j x (inverse i x v)
  regular : ∀ i j x, x ∈ source i → x ∈ source j →
    ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,G →L[𝕜] G) ∞ (change i j) x

variable {𝕜 E B D G} [NormedAlgebra ℝ 𝕜] [CompleteSpace 𝕜]
  [IsScalarTower ℝ 𝕜 G] [IsScalarTower ℝ 𝕜 B]
  [FiniteDimensional 𝕜 D] [FiniteDimensional 𝕜 G] [FiniteDimensional 𝕜 B]
  {vertical tangent : T → A → Prop}

local notation "K₀" => RankModel 𝕜 (Module.finrank 𝕜 D - Module.finrank 𝕜 B)
local notation "N₀" => RankModel 𝕜 (Module.finrank 𝕜 G - Module.finrank 𝕜 D)
local notation "R₀" => B × K₀ × N₀

set_option maxHeartbeats 560000 in
/-- The frames are obtained by composing the derivative in the ambient
chart with a local linear change adapted to the two nested subspaces. -/
theorem Data.glue (C : Data 𝕜 E B D G vertical tangent) :
    Nonempty (FlagAtlas 𝕜 E B K₀ N₀ vertical tangent) := by
  let _ := FiniteDimensional.completeSpace 𝕜 G
  choose c hc using fun i => matrix (d := C.d i) (p := C.p i)
    (C.injective i) (C.onto i)
    ((eventually_mem_set.mpr (C.near i)).mono (C.smooth_d i))
    ((eventually_mem_set.mpr (C.near i)).mono (C.smooth_p i))
  choose U hU ho hx using fun i =>
    mem_nhds_iff.mp ((eventually_mem_set.mpr (C.near i)).and (hc i))
  let f (i x : T) := ((c i x).restrictScalars ℝ).toLinearMap.comp (C.forward i x)
  let g (i x : T) := (C.inverse i x).comp ((c i x).inverse.restrictScalars ℝ).toLinearMap
  let L (i j x : T) := (c j x).comp ((C.change i j x).comp (c i x).inverse)
  refine ⟨⟨U,ho,hx,f,g,?_,?_,?_,?_,L,?_,?_⟩⟩
  · intro i x hi v
    change C.inverse i x ((c i x).inverse (c i x (C.forward i x v))) = v
    rw [(hU i hi).2.1.inverse_apply_eq.mpr (rfl : c i x (C.forward i x v) = _)]
    exact C.left i x (hU i hi).1 v
  · intro i x hi v
    change c i x (C.forward i x (C.inverse i x ((c i x).inverse v))) = v
    rw [C.right i x (hU i hi).1]
    exact ((hU i hi).2.1.inverse_apply_eq.mp (rfl : (c i x).inverse v = _)).symm
  · intro i x hi v
    change vertical x v ↔ (c i x (C.forward i x v)).1 = 0
    rw [(hU i hi).2.2.2.1,C.base i x (hU i hi).1]
  · intro i x hi v
    change tangent x v ↔ (c i x (C.forward i x v)).1 = 0 ∧
      (c i x (C.forward i x v)).2.2 = 0
    rw [(hU i hi).2.2.2.1,(hU i hi).2.2.2.2,C.fiber i x (hU i hi).1,C.base i x (hU i hi).1]
  · intro i j x hi hj v
    exact congrArg (c j x) (C.reads i j x (hU i hi).1 (hU j hj).1 ((c i x).inverse v))
  · intro i j x hi hj
    exact (hU j hj).2.2.1.clm_comp ((C.regular i j x (hU i hi).1 (hU j hj).1).clm_comp
      ((hU i hi).2.1.contDiffAt_map_inverse.comp_contMDiffAt (hU i hi).2.2.1))

end Adapted
end NonlinearBKNMorphism.Subfibrations
