import NonlinearBKNMorphism.Geometry.Correspondence.AdaptedCoordinates
import NonlinearBKNMorphism.Geometry.Coupling.CompactProjection

/-!
# Common chart domains over a proper projection

Start with charts centered along a fiber and with a fixed unit ball in
their second coordinate. A finite subcover controls the base radii.
Closedness of the projection keeps the images of these charts covering
all fibers over a smaller base ball.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Set Metric TopologicalSpace Filter
open scoped Topology

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedAddCommGroup V]
    [TopologicalSpace X] [TopologicalSpace S] [ChartedSpace B S]
    {f : X → S} {s : S}

def productBall (B V : Type*) [NormedAddCommGroup B] [NormedAddCommGroup V] (r : ℝ) :
    Opens (B × V) :=
  ⟨ball 0 r ×ˢ ball 0 1, isOpen_ball.prod isOpen_ball⟩

/-- A finite family covering precisely the inverse image of a base ball
in the chart at s. Neither model needs to have positive dimension. -/
theorem finite_saturated_domain (hf : IsProperMap f) (s : S)
    (p : {z // f z = s} → OpenPartialHomeomorph (B × V) X)
    (center : ∀ z, p z 0 = z.val)
    (mem : ∀ z, ∃ r : ℝ, 0 < r ∧ (productBall B V r : Set (B × V)) ⊆ (p z).source)
    (proj : ∀ z t, t ∈ (p z).source → f (p z t) ∈ (chartAt B s).source ∧
      chartAt B s (f (p z t)) = chartAt B s s + t.1) :
    ∃ (n : ℕ) (r : ℝ) (i : Fin n → {z // f z = s}), 0 < r ∧
      (∀ j, (productBall B V r : Set (B × V)) ⊆ (p (i j)).source) ∧
      ∀ y : X, (∃ j t, t ∈ productBall B V r ∧ p (i j) t = y) ↔
        f y ∈ (chartAt B s).source ∧ chartAt B s (f y) - chartAt B s s ∈ ball 0 r := by
  classical
  let a := chartAt B s
  let Z := {z // f z = s}
  choose ρ hρ hsub using mem
  let O (z : Z) := (p z).target ∩ (p z).symm ⁻¹' (Prod.snd ⁻¹' ball (0 : V) 1)
  have ho (z : Z) : IsOpen (O z) :=
    (p z).symm.continuousOn.isOpen_inter_preimage (p z).open_target
      (isOpen_ball.preimage continuous_snd)
  have hcov : f ⁻¹' {s} ⊆ ⋃ z : Z, O z := by
    intro y hy
    let z : Z := ⟨y, hy⟩
    have hzero : 0 ∈ (p z).source :=
      hsub z ⟨mem_ball_self (hρ z), mem_ball_self zero_lt_one⟩
    apply mem_iUnion.mpr
    refine ⟨z, ?_⟩
    have h : p z 0 = y := center z
    rw [← h]
    refine ⟨(p z).map_source hzero, ?_⟩
    change ((p z).symm (p z 0)).2 ∈ ball 0 1
    rw [(p z).left_inv hzero]
    exact mem_ball_self zero_lt_one
  obtain ⟨T,hT⟩ := (hf.isCompact_preimage (isCompact_singleton (x := s))).elim_finite_subcover O ho hcov
  let n := Fintype.card (↥T)
  let e : Fin n ≃ (↥T) := (Fintype.equivFin (↥T)).symm
  let i (j : Fin n) : Z := (e j).val
  let G := ⋃ j, O (i j)
  have hG : IsOpen G := isOpen_iUnion fun _ => ho _
  have hGs : ∀ y, f y = s → y ∈ G := by
    intro y hy
    obtain ⟨z,hz⟩ := mem_iUnion.mp (hT (show y ∈ f ⁻¹' {s} from hy))
    obtain ⟨hz',hy'⟩ := mem_iUnion.mp hz
    apply mem_iUnion.mpr
    refine ⟨e.symm ⟨z,hz'⟩, ?_⟩
    simpa only [i,e.apply_symm_apply] using hy'
  let N := (f '' Gᶜ)ᶜ
  have hn : IsOpen N := (hf.isClosedMap _ hG.isClosed_compl).isOpen_compl
  have hs : s ∈ N := by
    rintro ⟨y,hy,he⟩
    exact hy (hGs y he)
  let U := (⋂ j, ball (0 : B) (ρ (i j))) ∩
    (fun b : B => a s + b) ⁻¹' (a.target ∩ a.symm ⁻¹' N)
  have hu : IsOpen U := (isOpen_iInter_of_finite fun _ => isOpen_ball).inter
    ((a.symm.continuousOn.isOpen_inter_preimage a.open_target hn).preimage
      (continuous_const.add continuous_id))
  have ha : s ∈ a.source := mem_chart_source _ _
  have hu₀ : 0 ∈ U := by
    refine ⟨mem_iInter.mpr fun _ => mem_ball_self (hρ _),?_⟩
    change a s + 0 ∈ a.target ∩ a.symm ⁻¹' N
    rw [add_zero]
    exact ⟨a.map_source ha, show a.symm (a s) ∈ N by rwa [a.left_inv ha]⟩
  obtain ⟨r,hr,hU⟩ := Metric.isOpen_iff.mp hu _ hu₀
  have ht (j : Fin n) : (productBall B V r : Set (B × V)) ⊆ (p (i j)).source :=
    fun _ h => hsub (i j) ⟨mem_iInter.mp (hU h.1).1 j,h.2⟩
  refine ⟨n,r,i,hr,ht,fun y => ?_⟩
  constructor
  · rintro ⟨j,t,ht',rfl⟩
    obtain ⟨hs',he⟩ := proj (i j) t (ht j ht')
    refine ⟨hs', ?_⟩
    rw [he,add_sub_cancel_left]
    exact ht'.1
  rintro ⟨hy,hb⟩
  have hy' : f y ∈ N := by
    have h : a.symm (a s + (a (f y) - a s)) ∈ N := (hU hb).2.2
    rwa [add_sub_cancel,a.left_inv hy] at h
  have hgy : y ∈ G := by
    by_contra hn'
    exact hy' ⟨y,hn',rfl⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hgy
  let q := p (i j)
  have hq : y ∈ q.target := hj.1
  refine ⟨j,q.symm y,⟨?_,hj.2⟩,q.right_inv hq⟩
  have he : a (f (q (q.symm y))) = a s + (q.symm y).1 :=
    (proj (i j) _ (q.map_target hq)).2
  rw [q.right_inv hq] at he
  change a (f y) - a s ∈ ball 0 r at hb
  rwa [he,add_sub_cancel_left] at hb

end NonlinearBKNMorphism.Graphs.Hamiltonian
