import ComplexFiberBundle.Topology.Surfaces.PolygonOrientationReversal

noncomputable section
open Set Metric Filter
open NzLean.HolomorphicConnections
open NzLean.HolomorphicConnections.PolygonFace
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
open scoped Manifold Topology unitInterval
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) ⊤ S]
  {g : ℕ}

/-- Positive orientation is measured in the interior coordinates induced by
the cyclically positive frame. Every sufficiently small rotating diameter
makes angular change π in each complex coordinate of the target. -/
def PositiveOnFace (F : Space g .polygon ≃ₜ S) (A : PositiveDisk g) : Prop :=
  ∀ z ∈ ball (0:ℂ) 1, HasSecantAngle logSecants (F ∘ A.openFace) z Real.pi

theorem orientHomeomorph (F : Space g .polygon ≃ₜ S) :
    ∃ (G : Space g .polygon ≃ₜ S) (A : PositiveDisk g),
      G (.rim (vertex g)) = F (.rim (vertex g)) ∧ PositiveOnFace G A := by
  obtain ⟨A⟩ := positiveDisk_exists g
  let U := ball (0:ℂ) 1
  let f := F ∘ A.openFace
  have ho : Topology.IsOpenEmbedding (fun z : U => f z.val) :=
    F.isOpenEmbedding.comp A.face_embedding
  have hu : IsOpen U := isOpen_ball
  rcases openChartUnit (F:=f) hu isPreconnected_ball
    ⟨0,mem_ball_self one_pos⟩ ho with hp|hn
  · exact ⟨F,A,rfl,hp⟩
  obtain ⟨B,M,hM,hB⟩ := A.mirror
  refine ⟨M.trans F,B,congrArg F hM,?_⟩
  have hc : ContinuousOn f U := continuousOn_iff_continuous_domRestrict.mpr ho.continuous
  have hi : InjOn f U := fun x hx y hy h =>
    congrArg Subtype.val (show (⟨x,hx⟩ : U) = ⟨y,hy⟩ from ho.injective h)
  have he : (M.trans F) ∘ B.openFace = f ∘ star :=
    funext fun z => congrArg F (hB z)
  intro z hz
  have hz' : star z ∈ U := by
    change star z ∈ ball (0:ℂ) 1
    rwa [mem_ball_zero_iff,norm_star,← mem_ball_zero_iff]
  have hh := (hn _ hz').reflect hu hc hi hz'
  rw [star_star,neg_neg] at hh
  rw [he]
  exact hh

/-- The index k is existential. This result treats topological realization
and orientation, leaving the period dimension and the integral fundamental
class comparison to separate statements. -/
theorem orientedMarkedPolygon [ConnectedSpace S] [CompactSpace S] [T2Space S] :
    ∃ k : ℕ, ∀ s : S, ∃ (F : Space k .polygon ≃ₜ S) (A : PositiveDisk k),
      F (.rim (vertex k)) = s ∧ PositiveOnFace F A := by
  obtain ⟨k,⟨F⟩⟩ := compactSurfacePolygonSpace (S:=S)
  refine ⟨k,fun s => ?_⟩
  obtain ⟨G,hG,_⟩ := (polygonMarkedSurface k).2.2.2.2.2.2 (F.symm s)
  obtain ⟨H,A,hH,hA⟩ := orientHomeomorph (G.trans F)
  exact ⟨H,A,hH.trans ((congrArg F hG).trans (F.apply_symm_apply s)),hA⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
