import ComplexFiberBundle.Topology.Surfaces.CommutatorFrameModel
import ComplexFiberBundle.Topology.Surfaces.BigonContraction

noncomputable section
open Set Metric Filter
open NzLean.HolomorphicConnections
open NzLean.HolomorphicConnections.PolygonFace
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
open scoped Manifold Topology unitInterval
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


theorem chartFiberZero (x y : PolygonFace.Disk 0) :
    PolygonFace.chart .polygon x = PolygonFace.chart .polygon y ↔
      x = y ∨ (x.val none = 0 ∧ y.val none = 0) := by
  constructor
  · intro h
    by_cases hx : x.val none = 0
    · by_cases hy : y.val none = 0
      · exact Or.inr ⟨hx,hy⟩
      exact Or.inl ((chart_eq_face .polygon x ⟨y,hy⟩).mp
        (h.trans (chart_inside .polygon ⟨y,hy⟩)))
    exact Or.inl ((chart_eq_face .polygon y ⟨x,hx⟩).mp
      (h.symm.trans (chart_inside .polygon ⟨x,hx⟩))).symm
  rintro (rfl | ⟨hx,hy⟩)
  · rfl
  unfold PolygonFace.chart
  rw [dite_eq_left hx,dite_eq_left hy,attach_zero ⟨x,hx⟩ ⟨y,hy⟩]

theorem zeroCollapse :
    ∃ p : RoundDisk → Space 0 .polygon, Continuous p ∧ Function.Surjective p ∧
      ∀ x y, p x = p y ↔ x = y ∨
        (x.val ∈ sphere (0:ℂ) 1 ∧ y.val ∈ sphere (0:ℂ) 1) := by
  obtain ⟨_,e,_,_,_,_,_,_,_,_,_,hr⟩ := existsPolygonRadialDisk 0
  have hb (x : RoundDisk) : (e.symm x).val none = 0 ↔ x.val ∈ sphere (0:ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have h := hr (e.symm x)
    rw [e.apply_symm_apply] at h
    constructor <;> intro he <;> linarith
  refine ⟨PolygonFace.chart .polygon ∘ e.symm,
    (chart_continuous 0 .polygon).comp e.symm.continuous,
    (chart_surjective 0 .polygon).comp e.symm.surjective,fun x y => ?_⟩
  rw [Function.comp_apply,Function.comp_apply,chartFiberZero,e.symm.injective.eq_iff,hb,hb]

variable {S : Type*} [TopologicalSpace S] [T2Space S]

theorem Models.spherical {α : Type*} {rev : α → α} {i : α} (h : Models S rev [i,rev i])
    (hi : rev (rev i) = i) (hn : i ≠ rev i) :
    Nonempty (Space 0 .polygon ≃ₜ S) := by
  have : CompactSpace (Space 0 .polygon) := (polygonTopology 0).1
  have : T2Space (Space 0 .polygon) := (polygonTopology 0).2.1
  obtain ⟨f,hf,hfs,hfe⟩ := h.bigon hi hn
  obtain ⟨p,hp,hps,hpe⟩ := zeroCollapse
  obtain ⟨k,hk,he⟩ := descend_cont hp hps hf
    (fun x y e => (hfe x y).mpr ((hpe x y).mp e))
  have hb : Function.Bijective k := by
    constructor
    · intro x y
      obtain ⟨x,rfl⟩ := hps x
      obtain ⟨y,rfl⟩ := hps y
      rw [he,he,hpe,hfe]
      exact id
    intro z
    obtain ⟨x,rfl⟩ := hfs z
    exact ⟨_,he x⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective k hb) hk⟩

theorem Models.commutators {α : Type*} {rev : α → α} (hi : Function.Involutive rev)
    (l : List (α × α)) (hl : l ≠ [])
    (hw : PairedWord rev (l.flatMap (fun p => [p.1,p.2,rev p.1,rev p.2])))
    (h : Models S rev (l.flatMap (fun p => [p.1,p.2,rev p.1,rev p.2]))) :
    Nonempty (Space l.length .polygon ≃ₜ S) := by
  have : T2Space (Space l.length .polygon) := (polygonTopology _).2.1
  obtain ⟨h₁,h₂⟩ := Models.blocks hi l hl hw h
  exact (polygonModel (List.length_pos_iff.mpr hl)).equiv h₁ h₂

/-- The unmarked classification, with the literal cellular model as source.
The index is existential. Its identification with the genus is a separate step. -/
theorem compactSurfacePolygonSpace [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) ⊤ S]
    [ConnectedSpace S] [CompactSpace S] :
    ∃ g : ℕ, Nonempty (Space g .polygon ≃ₜ S) := by
  obtain ⟨_,r,u,hi,hf,hw,hn,hu,h,_⟩ := surfaceNormalWord (S := S)
  rcases hu with ⟨i,rfl⟩ | ⟨l,rfl⟩
  · exact ⟨0,h.spherical (hi i) (hf i).symm⟩
  exact ⟨l.length,h.commutators hi l (fun he => hn (by rw [he]; rfl)) hw⟩

/-- A fixed unmarked representative admits every prescribed vertex image
through an isotopy, with no change on integral singular homology. -/
theorem markedPolygonSpace {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ,ℂ) ⊤ Y] [T2Space Y] [ConnectedSpace Y] [CompactSpace Y] :
    ∃ (g : ℕ) (F : Space g .polygon ≃ₜ Y), ∀ s : Y,
      ∃ f : Space g .polygon ≃ₜ Y, f (.rim (vertex g)) = s ∧
        (∃ H : (⟨F,F.continuous⟩ : C(Space g .polygon,Y)).Homotopy (⟨f,f.continuous⟩ : C(_,Y)),
          ∀ t : I, Function.Bijective (fun z : Space g .polygon => H (t,z))) ∧
        ∀ n, (integralSingular n).map (TopCat.ofHom (⟨f,f.continuous⟩ : C(_,Y))) =
          (integralSingular n).map (TopCat.ofHom (⟨F,F.continuous⟩ : C(_,Y))) := by
  obtain ⟨g,⟨F⟩⟩ := compactSurfacePolygonSpace (S := Y)
  exact ⟨g,F,fun s => markRepresentative F (.rim (vertex g)) s⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
