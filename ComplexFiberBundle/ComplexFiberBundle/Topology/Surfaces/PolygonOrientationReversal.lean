import ComplexFiberBundle.Topology.Surfaces.PositivePolygonDisk
import ComplexFiberBundle.Topology.Surfaces.PolygonMirror

noncomputable section
open Set Metric Filter
open NzLean.HolomorphicConnections
open NzLean.HolomorphicConnections.PolygonFace
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
open scoped Manifold Topology unitInterval
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


namespace PositiveDisk
variable {g : ℕ} (A B : PositiveDisk g)

theorem respect_mirror (m : Side g → Side g)
    (hm : ∀ i, m (pairedSide i) = pairedSide (m i))
    (he : ∀ i t, reflectDisk (B.arc i t) = A.arc (m i) (σ t))
    (x y : RoundDisk) (hxy : B.project x = B.project y) :
    A.project (reflectDisk x) = A.project (reflectDisk y) := by
  by_cases hz : g = 0
  · subst g
    have hr (x : RoundDisk) : (reflectDisk x).val ∈ sphere (0:ℂ) 1 ↔
        x.val ∈ sphere (0:ℂ) 1 := by
      simp only [mem_sphere_zero_iff_norm]
      exact iff_of_eq (congrArg (fun r : ℝ => r = 1) (norm_star x.val))
    simp only [project,Function.comp_apply,chartFiberZero,boundary_iff] at hxy ⊢
    rw [hr,hr]
    exact hxy.imp_left (fun h => congrArg A.homeo.symm
      (congrArg reflectDisk (B.homeo.symm.injective h)))
  have hA := polygonMap (Nat.one_le_iff_ne_zero.mpr hz) A.homeo A.arc A.side
  have hB := polygonMap (Nat.one_le_iff_ne_zero.mpr hz) B.homeo B.arc B.side
  have h : Respects pairedSide (polygonWord g) B.arc (A.project ∘ reflectDisk) := by
    intro i _ t
    simp only [Function.comp_apply,he,hm]
    exact hA.respects (m i) (mem_polygonWord _) (σ t)
  exact h.sound ((hB.fibers x y).mp hxy)

theorem mirror_equiv (m : Side g → Side g) (hi : Function.Involutive m)
    (hm : ∀ i, m (pairedSide i) = pairedSide (m i))
    (he : ∀ i t, reflectDisk (B.arc i t) = A.arc (m i) (σ t)) :
    ∃ M : Space g .polygon ≃ₜ Space g .polygon,
      M (.rim (vertex g)) = .rim (vertex g) ∧
      ∀ z, M (B.project z) = A.project (reflectDisk z) := by
  have : CompactSpace (Space g .polygon) := (polygonTopology g).1
  have : T2Space (Space g .polygon) := (polygonTopology g).2.1
  have he' (i t) : reflectDisk (A.arc i t) = B.arc (m i) (σ t) := by
    have hh := congrArg reflectDisk (he (m i) (σ t))
    rw [reflectDisk_involutive _,hi i] at hh
    simpa using hh.symm
  obtain ⟨M,hc,hM⟩ := descend_cont B.project_cont B.project_surj
    (A.project_cont.comp continuous_reflectDisk) (A.respect_mirror B m hm he)
  have hb : Function.Bijective M := by
    constructor
    · intro x y
      obtain ⟨x,rfl⟩ := B.project_surj x
      obtain ⟨y,rfl⟩ := B.project_surj y
      rw [hM,hM]
      intro h
      have e := B.respect_mirror A m hm he' (reflectDisk x) (reflectDisk y) h
      rwa [reflectDisk_involutive x,reflectDisk_involutive y] at e
    intro z
    obtain ⟨x,rfl⟩ := A.project_surj z
    exact ⟨B.project (reflectDisk x),by rw [hM,Function.comp_apply,reflectDisk_involutive x]⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective M hb) hc,?_,hM⟩
  let i : Side g := (firstBlock g,0)
  change M (.rim (vertex g)) = .rim (vertex g)
  rw [← B.project_vertex i 0 (Or.inl rfl),hM,Function.comp_apply,he]
  exact (A.project_vertex _ _ (by simp)).trans (B.project_vertex _ _ (Or.inl rfl)).symm

lemma reflect_fill (z : ℂ) : reflectDisk (fillRoundDisk z) = fillRoundDisk (star z) := by
  by_cases hz : z ∈ closedBall (0:ℂ) 1
  · have hz' : star z ∈ closedBall (0:ℂ) 1 := by
      rw [mem_closedBall_zero_iff,norm_star]
      exact mem_closedBall_zero_iff.mp hz
    apply Subtype.ext
    change star (fillRoundDisk z).val = _
    rw [fill_value hz,fill_value hz']
  · have hz' : star z ∉ closedBall (0:ℂ) 1 := by
      rw [mem_closedBall_zero_iff,norm_star]
      exact (mem_closedBall_zero_iff.not).mp hz
    rw [fillRoundDisk,fillRoundDisk,dite_eq_right hz,dite_eq_right hz']
    exact Subtype.ext (star_zero ℂ)

theorem mirror : ∃ (B : PositiveDisk g) (M : Space g .polygon ≃ₜ Space g .polygon),
    M (.rim (vertex g)) = .rim (vertex g) ∧
    ∀ z, M (B.openFace z) = A.openFace (star z) := by
  obtain ⟨m,b,hi,hm,hb,hj,hθ,he⟩ := mirrorFrame A.frame A.join A.asc
  obtain ⟨e,hs,hr⟩ := polygonRadialDisk b (fun i => hb.continuous i (mem_polygonWord _))
    (fun i => hb.injective i (mem_polygonWord _))
    (fun i => hb.on_circle i (mem_polygonWord _))
    (fun z hz => by obtain ⟨i,_,h⟩ := hb.cover z hz; exact ⟨i,h⟩)
    (fun i j => hb.separate i (mem_polygonWord _) j (mem_polygonWord _))
    (fun i j => hb.starts i (mem_polygonWord _) j (mem_polygonWord _)) hj
  let B : PositiveDisk g := ⟨b,e,hb,hj,hθ,hs,hr⟩
  obtain ⟨M,hM,ht⟩ := A.mirror_equiv B m hi hm he
  exact ⟨B,M,hM,fun z => (ht _).trans (congrArg A.project (reflect_fill z))⟩

end PositiveDisk

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
