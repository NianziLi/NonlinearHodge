import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardFiber
import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedLocalFamily
import NonlinearBKNMorphism.Geometry.HarmonicMetric.BranchedMultiplier
import NonlinearBKNMorphism.Geometry.HarmonicMetric.BranchedConnected

/-!
# A transverse parameter on the compact branched cover

The holomorphic parameter of the Picard curve gives the modified
homogeneous coordinates used in the two tests for continuity.
-/

noncomputable section
open Complex Set Filter Topology
open scoped Manifold ContDiff Classical
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled
open Examples Poincare Twisted.Dual
open Twisted (complexTwist modifiedPoint)
local notation "J" => 𝓘(ℂ,ℂ)
local notation "V" => ℂ × ℂ
set_option maxHeartbeats 900000

namespace Branch
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] (B : Branch S)

/-- Keep the same lift of the Picard coordinate near the branch. -/
def index (s : S) := if s ∈ B.U B.o then B.o else s

omit [T2Space S] in
theorem in_chart (s : S) : s ∈ B.U (B.index s) := by
  unfold index
  split
  · assumption
  · exact B.mem _

def twist (s : S) : ℂ := B.multiplier (B.index s) s

def insert (s : S) := B.fiber (B.index s) s (B.in_chart s) (B.twist s)

theorem range_insert (s : S) :
    Function.Injective (B.insert s) ∧ range (B.insert s) = {x | (B.atlas.proj x).1 = s} :=
  B.fiber_bijective _ _ _ _ rfl

omit [T2Space S] in
theorem near_twist :
    ∀ᶠ r : ℂ in 𝓝 0, B.twist (B.arc r) = complexTwist r := by
  filter_upwards [B.arc_inv] with r hr
  rw [twist,index,ite_eq_left hr.1,B.multiplier_central hr.1,hr.2,complexTwist]

def along (r : ℂ) : Twisted (complexTwist r) → B.atlas.Projective :=
  B.fiber (B.index (B.arc r)) (B.arc r) (B.in_chart (B.arc r)) (complexTwist r)

theorem along_modified :
    ∀ᶠ r : ℂ in 𝓝 0, ∀ (z : ℂ) (v : V), v ≠ 0 →
      B.along r (modifiedPoint r z v.1 v.2) = B.atlas.project B.o (B.arc r) z v := by
  filter_upwards [B.arc_inv] with r hr
  intro z v hv
  have hidx : B.index (B.arc r) = B.o := ite_eq_left hr.1
  have hmul : complexTwist r = B.multiplier B.o (B.arc r) := by
    rw [B.multiplier_central hr.1,hr.2,complexTwist]
  have hpt : modifiedPoint r z v.1 v.2 =
      Twisted.Dual.point (complexTwist r) z (B.unitary B.o (B.arc r) hr.1 (complexTwist r) z v) := by
    by_cases he : r = 0
    · subst r
      have h : ‖complexTwist 0‖ = 1 := by simpa [complexTwist,Twisted.realTwist] using Twisted.unit_realTwist 0
      simp only [modifiedPoint,↓reduceIte,Twisted.Dual.point,unitary_apply,toPair,B.arc_zero,ne_eq,
        not_true_eq_false,and_false,LinearMap.id_apply,Lattice.gauge,h,Real.log_one,
        ofReal_zero,neg_zero,zero_mul,exp_zero,one_mul]
    · have hne : B.arc r ≠ B.o := fun h => he (hr.2.symm.trans (by rw [h,B.t_zero]))
      rw [modifiedPoint,ite_eq_right he,Twisted.Dual.point,unitary_apply,toPair,ite_eq_left ⟨rfl,hne⟩,hr.2]
      rfl
  rw [hpt]
  have hh : B.along r = B.fiber B.o (B.arc r) hr.1 (complexTwist r) := by
    unfold along
    exact (show ∀ i (hi : B.arc r ∈ B.U i), i = B.o →
        B.fiber i (B.arc r) hi (complexTwist r) = B.fiber B.o (B.arc r) hr.1 (complexTwist r)
      from fun i hi e => by subst i; rfl) _ _ hidx
  rw [hh,B.fiber_point _ _ _ _ hmul _ hv]

omit [T2Space S] in
def Regular : Prop := ∀ᶠ r in 𝓝 (0 : ℂ), ContMDiffAt J J ∞ B.arc r

theorem regular_exists : ∃ B : Branch Branched.Curve, B.Regular := by
  obtain ⟨e,b₀,ht,h₁,h₂,h₃⟩ := Branched.multiplier_chart
  obtain ⟨D,_,_,he,_⟩ := exists_of_chart Branched.b Branched.b_local_on e b₀ ht h₁ h₂ h₃
  refine ⟨D,?_⟩
  unfold Regular
  rw [he]
  filter_upwards [e.open_target.eventually_mem ht] with r hr
  exact h₂.contMDiffAt (e.open_target.mem_nhds hr)

end Branch
end NonlinearBKNMorphism.Polarized.Jumping.Ruled
