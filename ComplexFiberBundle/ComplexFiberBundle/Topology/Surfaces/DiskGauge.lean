import ComplexFiberBundle.Topology.Surfaces.FaceClock

noncomputable section
open scoped unitInterval Manifold
open NzLean.HolomorphicConnections
open PolygonEdgePresentation hiding Flat
open FlatPrincipalDeckDescent
open PolygonFace hiding vertex attach
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
open ComplexFiberBundle.Topology.Surfaces.DiskCuts
open ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan
open NonlinearHodge.PaperGeometry.FlatCharts
namespace ComplexFiberBundle.Topology.Surfaces.Clutching
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S G ι U : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Z : FiberBundleCore ι S G} {s : S} {g : ℕ}
  [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
  {q : U →* G}
  (d : Descent Z s) (P : Presentation s g) (e : Disk g ≃ₜ RoundDisk)

/-- The gluing function compares the graph section with the disk
section in that order: the latter multiplied on the right by f
is the former. Both sections are normalized over the chosen corner. -/
structure Matching (Z : FiberBundleCore ι S G) (v : Z.TotalSpace)
    (P : Presentation s g) (e : Disk g ≃ₜ RoundDisk) (f : C(Circle,G)) where
  τ : C(Rose (Letter g), Z.TotalSpace)
  δ : C(RoundDisk, Z.TotalSpace)
  graph_proj : ∀ y, Z.proj (τ y) = graph P y
  base : τ (vtx (Letter g)) = v
  disk_proj : ∀ z, Z.proj (δ z) = P.diskMap e z
  corner : δ (diskRim 1) = v
  on_rim : ∀ c y, P.diskMap e (diskRim c) = P.roseMap y →
    actRight Z (δ (diskRim c)) (f c) = τ y

variable {f : C(Circle,G)}

omit [ChartedSpace ℂ S] [IsTopologicalGroup G] [IsTopologicalGroup U] in
lemma recover_endpoint (hq : IsCoveringMap q) (f : C(Circle,G)) (a : I → I)
    (ha : Continuous a) (h₀ : a 0 = 0) (h₁ : a 1 = 1) (v : C(I,U))
    (hv : v 0 = 1) (h : ∀ t, q (v t) = f (turn (a t))) :
    ∃ r : Path 1 (v 1), ∀ t, q (r t) = f (turn t) := by
  let l : C(I,G) := ⟨fun t => f (turn t), f.continuous.comp turn_continuous⟩
  have hl : l 0 = q 1 := by
    have h0 := h 0
    rw [hv,h₀] at h0
    exact h0.symm
  let r := hq.liftPath l 1 hl
  have hr (t : I) : q (r t) = f (turn t) := congrFun (hq.liftPath_lifts l 1 hl) t
  have hs : r 0 = 1 := hq.liftPath_zero l 1 hl
  have he : r ∘ a = v := by
    apply hq.eq_of_comp_eq (r.continuous.comp ha) v.continuous ?_ 0
    · simp [h₀,hv,hs]
    · exact funext fun t => (hr (a t)).trans (h t).symm
  have hend : r 1 = v 1 := by simpa [h₁] using congrFun he 1
  exact ⟨⟨r,hs,hend⟩,hr⟩

omit [IsTopologicalGroup U] in
/-- A lift on the disk identifies the lift of the word over its
boundary. Any other normalized disk section changes the reading
by a function lifting on the *whole* disk, with identical endpoints. -/
lemma disk_gauge (he : RegularReading g e) (principal : PrincipalChanges Z)
    (hq : IsCoveringMap q) (M : Matching Z (d.σ d.x₀) P e f) :
    ∃ (b : C(RoundDisk,d.E)) (k : C(RoundDisk,U)),
      (∀ z, d.p (b z) = P.diskMap e z) ∧ b (diskRim 1) = d.x₀ ∧
      k (diskRim 1) = 1 ∧ ∀ z, actRight Z (d.σ (b z)) (q (k z)) = M.δ z := by
  obtain ⟨b,hb,hb₀⟩ := roundDiskLift d.cover (P.diskMap e) (diskRim 1) d.x₀
    (d.hx₀.trans (corner_projection P e he).symm)
  let m : C(RoundDisk,Z.TotalSpace) := ⟨fun z => d.σ (b z),d.cont.comp b.continuous⟩
  obtain ⟨c,hc,_⟩ := principalSectionComparison Z principal m M.δ
    (fun z => (d.horizontal.1 _).trans ((hb z).trans (M.disk_proj z).symm))
  have hc₀ : q 1 = c (diskRim 1) := by
    rw [map_one]
    apply right_injective Z (m (diskRim 1))
    rw [right_one,hc,M.corner]
    exact congrArg d.σ hb₀
  obtain ⟨k,hk,hk₀⟩ := roundDiskLift hq c (diskRim 1) 1 hc₀
  refine ⟨b,k,hb,hb₀,hk₀,fun z => ?_⟩
  rw [hk]
  exact hc z

theorem transition_endpoint [PreconnectedSpace U]
    (he : RegularReading g e) (principal : PrincipalChanges Z)
    (hq : IsCoveringMap q) (M : Matching Z (d.σ d.x₀) P e f)
    (w : Letter g → U) (hw : ∀ i, q (w i) = d.ρ (loop (P.α i))) :
    ∃ r : Path 1 (FreeGroup.lift w (relator g)), ∀ t, q (r t) = f (turn t) := by
  obtain ⟨z',u',hu'⟩ := lifted_boundary d P M.τ principal hq M.graph_proj M.base w hw
  obtain ⟨z,u,hu⟩ := wait_at_vertex P d M.τ z' u' hu'
  obtain ⟨a,ha,_,h₀,h₁,ha'⟩ := read_clock P e he
  obtain ⟨b,k,hb,hb₀,hk₀,hk⟩ := disk_gauge d P e he principal hq M
  let c (t : I) := turn (a t)
  let y (t : I) := diskRim (c t)
  have hy : Continuous y := diskRim.continuous.comp (turn_continuous.comp ha)
  have h0 : y 0 = diskRim 1 := by simp [y,c,h₀]
  have h1 : y 1 = diskRim 1 := by simp [y,c,h₁]
  have hz : b ∘ y = z := by
    apply d.cover.eq_of_comp_eq (b.continuous.comp hy) z.continuous ?_ 0
    · rw [Function.comp_apply,h0,hb₀,z.source]
    · exact funext fun t => (hb _).trans ((ha' t).trans (hu t).1.symm)
  let v : C(I,U) := ⟨fun t => (k (y t))⁻¹ * u t,
    (k.continuous.comp hy).inv.mul u.continuous⟩
  have hv : v 0 = 1 := by
    change (k (y 0))⁻¹ * u 0 = 1
    rw [h0,hk₀,u.source,inv_one,mul_one]
  have hend : v 1 = FreeGroup.lift w (relator g) := by
    change (k (y 1))⁻¹ * u 1 = _
    rw [h1,hk₀,u.target,inv_one,one_mul]
  have hread (t : I) : q (v t) = f (turn (a t)) := by
    have hz' : b (y t) = z t := congrFun hz t
    have hdiff : actRight Z (d.σ (z t)) (q (u t)) = M.τ (delayed g t) := by
      rw [(hu t).2]
      exact difference_spec Z ((d.horizontal.1 _).trans
        ((hu t).1.trans (M.graph_proj _).symm))
    have hr := M.on_rim _ _ (ha' t)
    change actRight Z (M.δ (y t)) (f (turn (a t))) = _ at hr
    rw [← hk, hz', right_assoc,← hdiff] at hr
    have hval := right_injective Z _ hr
    change q ((k (y t))⁻¹ * u t) = _
    rw [map_mul,map_inv,← hval,inv_mul_cancel_left]
  have hfinal := recover_endpoint hq f a ha h₀ h₁ v hv hread
  rw [hend] at hfinal
  exact hfinal

end ComplexFiberBundle.Topology.Surfaces.Clutching
end
