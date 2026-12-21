import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledProjectiveCore
import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledAtlasFrame

/-!
# Homogeneous coordinates on the projective bundle

The vector bundle projection to lines intertwines its changes of
frame with the projective changes. Over a fixed base point, every
choice of a vector frame and elliptic lift covers the entire sphere.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled

open Filter Set Topology Examples DegreeChange
open scoped Manifold ContDiff NonlinearBKNMorphism.Examples.Square

local notation "J" => 𝓘(ℂ,ℂ)
local notation "F" => (ℂ × ℂ)

local notation "M" => ((ℂ × ℂ) × ℂ)
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

namespace Atlas
variable (A : Atlas S)


def ofVector (v : A.core.TotalSpace) : A.Projective := A.bindLine v.proj (ray v.2)

def project (i s : S) (z : ℂ) (v : F) : A.Projective :=
  A.ofVector (A.vector i s z v)

theorem proj_project (i s : S) (z : ℂ) (v : F) :
    A.proj (A.project i s z v) = (s,Square.π z) := rfl

theorem project_scale (i s : S) (z : ℂ) (v : F) {a : ℂ} (ha : a ≠ 0) :
    A.project i s z (a • v) = A.project i s z v := by
  have he : (show F from A.frame i s z (a • v)) = a • (show F from A.frame i s z v) :=
    map_smul (A.frame i s z) a v
  change A.bindLine (s,Square.π z) (ray (A.frame i s z (a • v))) = _
  exact congrArg (A.bindLine (s,Square.π z)) ((congrArg ray he).trans (ray_scale _ _ ha))

theorem project_change (i j s : S) (hi : s ∈ A.U i) (hj : s ∈ A.U j)
    (c : ℂ) (hc : c ∈ Square.lattice) (z : ℂ) (v : F) :
    A.project j s (z+c) (A.change i j c s z v) = A.project i s z v :=
  congrArg A.ofVector (A.vector_change i j s hi hj c hc z v)

theorem project_read (i j s : S) (hi : s ∈ A.U i) (hj : s ∈ A.U j)
    (a z : ℂ) (ha : Square.π z ∈ (Square.chart a).source) {v : F} (hv : v ≠ 0) :
    A.product (j,a) (A.project i s z v) =
      ((s,Square.π z),ray (A.change i j (Square.chart a (Square.π z) - z) s z v)) := by
  have hn : (show F from A.frame i s z v) ≠ 0 :=
    (map_ne_zero_iff _ (A.frame_injective i s hi z)).mpr hv
  refine Prod.ext rfl ?_
  change act (A.matrix (A.core.indexAt (s,Square.π z)) (j,a) (s,Square.π z))
    (ray (A.frame i s z v)) = _
  erw [act_ray _ hn]
  exact congrArg (ray ∘ Prod.snd) (A.read_vector i j s hi hj a z ha v)

theorem project_same (i s : S) (hi : s ∈ A.U i) (a z : ℂ)
    (ha : z ∈ (Square.chart a).target) {v : F} (hv : v ≠ 0) :
    A.product (i,a) (A.project i s z v) = ((s,Square.π z),ray v) := by
  rw [A.project_read i i s hi hi a z (projection_mem ha) hv,chart_reads ha,
    sub_self,A.identity i s hi]

theorem project_in_frame (i s : S) (hi : s ∈ A.U i) (a z : ℂ)
    (ha : z ∈ (Square.chart a).target) {v : F} (hv : v ≠ 0) :
    (A.product (i,a)).symm ((s,Square.π z),ray v) = A.project i s z v := by
  rw [← A.project_same i s hi a z ha hv]
  exact (A.product (i,a)).left_inv
    (show (s,Square.π z) ∈ A.domain (i,a) from ⟨hi,projection_mem ha⟩)

theorem project_eq_iff (i j s : S) (hi : s ∈ A.U i) (hj : s ∈ A.U j)
    (z z' : ℂ) {v w : F} (hv : v ≠ 0) (hw : w ≠ 0) :
    A.project i s z v = A.project j s z' w ↔
      ∃ c ∈ Square.lattice, z' = z+c ∧ ∃ a : ℂ, a ≠ 0 ∧ A.change i j c s z v = a • w := by
  constructor
  · intro e
    have hp : Square.π z = Square.π z' := congrArg (Prod.snd ∘ A.proj) e
    have hc : z'-z ∈ Square.lattice := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change Square.π (z'-z) = 0
      rw [map_sub,hp,sub_self]
    refine ⟨z'-z,hc,(add_sub_cancel _ _).symm,?_⟩
    have hn : A.change i j (z'-z) s z v ≠ 0 := by
      intro h
      have he := A.comp i j i s hi hj hi _ hc _ (Square.lattice.neg_mem hc) z v
      rw [h,map_zero,add_neg_cancel,A.identity i s hi] at he
      exact hv he.symm
    have ht : Square.π z ∈ (Square.chart z').source :=
      hp.symm ▸ projection_mem (center_mem z')
    have hr := congrArg (A.product (j,z')) e
    rw [A.project_read i j s hi hj z' z ht hv,A.project_same j s hj z' z' (center_mem z') hw,
      hp,chart_reads (center_mem z')] at hr
    exact (ray_eq hn hw).mp (Prod.mk.inj hr).2
  · rintro ⟨c,hc,rfl,a,ha,he⟩
    rw [← A.project_change i j s hi hj c hc z v,he,A.project_scale _ _ _ _ ha]

theorem project_surjective_lift (p : A.Projective) {i s : S} {z : ℂ}
    (hs : A.proj p = (s,Square.π z)) (hi : s ∈ A.U i) :
    ∃ v : F, v ≠ 0 ∧ A.project i s z v = p := by
  let q := (A.product (i,z) p).2
  have hp : p ∈ (A.product (i,z)).source := by
    rw [A.product_source,hs]
    exact ⟨hi,projection_mem (center_mem z)⟩
  refine ⟨rep q,rep_ne _,?_⟩
  rw [← A.project_in_frame i s hi z z (center_mem z) (rep_ne q),ray_rep,← hs]
  exact (A.product (i,z)).left_inv hp

theorem project_surjective_at (p : A.Projective) {i s : S} (hs : (A.proj p).1 = s)
    (hi : s ∈ A.U i) : ∃ (z : ℂ) (v : F), v ≠ 0 ∧ A.project i s z v = p := by
  obtain ⟨z,hz⟩ := Square.covering.surjective (A.proj p).2
  exact ⟨z,A.project_surjective_lift p (Prod.ext hs hz.symm) hi⟩

theorem project_surjective (p : A.Projective) :
    ∃ (i s : S) (z : ℂ) (v : F), s ∈ A.U i ∧ v ≠ 0 ∧ A.project i s z v = p := by
  obtain ⟨z,v,hv,he⟩ := A.project_surjective_at p rfl (A.mem _)
  exact ⟨_,_,z,v,A.mem _,hv,he⟩

end Atlas
end NonlinearBKNMorphism.Polarized.Jumping.Ruled
