import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledAtlas
import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedFactors

/-!
# The theta-twisted hyperplane line in homogeneous coordinates

The last entry is evaluation on the given homogeneous vector. A change
of matrix frame acts on the vector, while a rescaling of the vector
also rescales the value of the covector.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled

open Filter Set Topology Examples
open scoped Manifold ContDiff NonlinearBKNMorphism.Examples.Square

local notation "F" => (ℂ × ℂ)
local notation "M" => ((ℂ × ℂ) × ℂ)
local notation "J" => 𝓘(ℂ,ℂ)
local notation "B" => (ModelWithCorners.prod J J)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

namespace Atlas
variable (A : Atlas S)

/-- Change of homogeneous data over a fixed point of the base curve. -/
def LineRelated (i j s : S) (z : ℂ) (v : F) (l z' : ℂ) (v' : F) (l' : ℂ) : Prop :=
  ∃ c ∈ Square.lattice, ∃ t : ℂ, t ≠ 0 ∧ z' = z + c ∧
    v' = t • A.change i j c s z v ∧ l' = t * Factors.theta c z * l

theorem lineRelated_refl {i s : S} (hi : s ∈ A.U i) (z : ℂ) (v : F) (l : ℂ) :
    A.LineRelated i i s z v l z v l := by
  refine ⟨0,Square.lattice.zero_mem,1,one_ne_zero,(add_zero z).symm,?_,?_⟩
  · rw [one_smul,A.identity _ _ hi]
  · simp [Factors.theta]

theorem lineRelated_trans {i j k s : S} (hi : s ∈ A.U i) (hj : s ∈ A.U j)
    (hk : s ∈ A.U k) {z z' z'' : ℂ} {v v' v'' : F} {l l' l'' : ℂ}
    (h : A.LineRelated i j s z v l z' v' l') (h' : A.LineRelated j k s z' v' l' z'' v'' l'') :
    A.LineRelated i k s z v l z'' v'' l'' := by
  obtain ⟨c,hc,t,ht,rfl,rfl,rfl⟩ := h
  obtain ⟨d,hd,r,hr,rfl,rfl,rfl⟩ := h'
  refine ⟨c+d,Square.lattice.add_mem hc hd,r*t,mul_ne_zero hr ht,add_assoc _ _ _,?_,?_⟩
  · rw [map_smul,smul_smul,A.comp i j k s hi hj hk c hc d hd]
  · rw [← Factors.theta_add hc hd]
    ring

theorem lineRelated_symm {i j s : S} (hi : s ∈ A.U i) (hj : s ∈ A.U j)
    {z z' : ℂ} {v v' : F} {l l' : ℂ} (h : A.LineRelated i j s z v l z' v' l') :
    A.LineRelated j i s z' v' l' z v l := by
  obtain ⟨c,hc,t,ht,rfl,rfl,rfl⟩ := h
  have hm := Square.lattice.neg_mem hc
  refine ⟨-c,hm,t⁻¹,inv_ne_zero ht,by abel,?_,?_⟩
  · rw [map_smul,inv_smul_smul₀ ht,A.comp i j i s hi hj hi c hc (-c) hm,add_neg_cancel,
      A.identity _ _ hi]
  · have he := Factors.theta_add hc hm z
    rw [add_neg_cancel,show Factors.theta 0 z = 1 by simp [Factors.theta]] at he
    calc
      l = t⁻¹ * t * (Factors.theta (-c) (z+c) * Factors.theta c z) * l := by
        rw [inv_mul_cancel₀ ht,he,one_mul,one_mul]
      _ = _ := by ring

end Atlas
end NonlinearBKNMorphism.Polarized.Jumping.Ruled

