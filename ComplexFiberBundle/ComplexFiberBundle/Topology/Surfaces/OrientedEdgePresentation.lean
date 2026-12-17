import ComplexFiberBundle.Topology.Surfaces.PointedOrientedPolygonModel

noncomputable section
open NzLean.HolomorphicConnections
open NzLean.HolomorphicConnections.PolygonFace hiding vertex
open NzLean.HolomorphicConnections.PolygonEdgePresentation hiding Flat
open NzLean.HolomorphicConnections.FlatPrincipalDeckDescent
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
open scoped Manifold unitInterval

namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- Map a based loop using path multiplication in traversal order. -/
def changeBase {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ Y) {x : X} {y : Y} (he : f x = y) : PiOne x ≃* PiOne y :=
  (orderCorrection x).symm.trans ((baseHomeoEquiv f he).trans (orderCorrection y))

theorem changeBase_loop {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ Y) {x : X} {y : Y} (he : f x = y) (p : Path x x) :
    changeBase f he (loop p) = loop ((p.map f.continuous).cast he.symm he.symm) := by
  let d := baseHomeoEquiv f he
  let γ : FundamentalGroup X x := FundamentalGroup.fromArrow (loop p)
  have hd : changeBase f he (loop p) = (show PiOne y from (d γ).asHom) := by
    have ht : (orderCorrection x).symm (loop p) = γ⁻¹ := by
      apply (orderCorrection x).injective
      rw [MulEquiv.apply_symm_apply,map_inv]
      exact (inv_inv (loop p)).symm
    change orderCorrection y (d ((orderCorrection x).symm (loop p))) = _
    rw [ht,map_inv,map_inv]
    exact inv_inv (show PiOne y from (d γ).asHom)
  rw [hd]
  change (show PiOne y from
    (FundamentalGroup.mapOfEq (⟨f,f.continuous⟩ : C(X,Y)) he γ).asHom) = _
  rw [FundamentalGroup.mapOfEq_apply]
  rfl

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The labeled based paths are precisely those of the one-vertex
polygon. The fan subdivision computes the orientation class and records
the actual boundary of the characteristic disk in the same coordinates. -/
structure Presentation (s : S) (g : ℕ) where
  F : Space g .polygon ≃ₜ S
  A : PositiveDisk g
  u : H2 g .polygon .absolute
  v : CellularH2 F .absolute
  marked : F (.rim (PolygonFace.vertex g)) = s
  positive : PositiveOnFace F A
  relative_face : relative g .polygon u = qRelative g (diskClass g)
  generator : IntegralGenerator u
  fundamental : ComplexFundamentalClass F A v
  pushed : pushH2 F .absolute u = v
  α : Letter g → Path s s
  edge_eq : ∀ i t, α i t = F (polygonRose g (PolygonEdgePresentation.edge i t))
  boundary_eq : ∀ i t, A.project (A.arc i t) = PolygonFace.chart .polygon (diskSector (i,t,1))
  sides : ∀ b : Fin g, ∀ t : I,
    F (A.project (A.arc (roseBlock b,0) t)) = α (b,false) t ∧
    F (A.project (A.arc (roseBlock b,1) t)) = α (b,true) t ∧
    F (A.project (A.arc (roseBlock b,2) t)) = α (b,false) (unitInterval.symm t) ∧
    F (A.project (A.arc (roseBlock b,3) t)) = α (b,true) (unitInterval.symm t)
  iso : (FreeGroup (Letter g) ⧸ normalRelator g) ≃* PiOne s
  iso_edge : ∀ i, iso (QuotientGroup.mk' (normalRelator g) (FreeGroup.of i)) = loop (α i)

lemma project_sector {g : ℕ} (A : PositiveDisk g) (i : Side g) (t : I) :
    A.project (A.arc i t) = PolygonFace.chart .polygon (diskSector (i,t,1)) := by
  rw [PositiveDisk.project,Function.comp_apply,← A.side,A.homeo.symm_apply_apply,← q_chart,
    sector_followSide]
  rfl

theorem basedPresentation [IsManifold 𝓘(ℂ,ℂ) ⊤ S] [ConnectedSpace S] [T2Space S]
    [CompactSpace S] (s : S) {g : ℕ}
    (genus : Module.finrank ℂ (periodSpace (FundamentalGroup S s)) = 2 * g) :
    Nonempty (Presentation s g) := by
  obtain ⟨F,A,u,v,hF,ha,hu,hgen,hfund,hv⟩ := pointedOrientedPolygonModel s genus
  obtain ⟨_,_,f,_,_,_,_,_,hf,he,_⟩ := wordPolygonEquivalence g
  let W : Rose (Letter g) → S := F ∘ polygonRose g
  have hc : Continuous W := F.continuous.comp (polygonRose g).continuous
  have hw : W (vtx (Letter g)) = s := (congrArg F (polygonRose_vertex g)).trans hF
  let α : Letter g → Path s s := fun i =>
    ((PolygonEdgePresentation.edge i).map hc).cast hw.symm hw.symm
  let e := f.trans F
  have hs : e (PolygonEdgePresentation.vertex g) = s := (congrArg F hf).trans hF
  obtain ⟨_,_,_,j,hj⟩ := edgePresentation g
  let k := j.trans (changeBase e hs)
  refine ⟨{ F:=F, A:=A, u:=u, v:=v, marked:=hF, positive:=ha, relative_face:=hu
            generator:=hgen, fundamental:=hfund, pushed:=hv, α:=α, edge_eq:=fun _ _ => rfl
            boundary_eq:=project_sector A, sides:=?_, iso:=k, iso_edge:=?_ }⟩
  · intro b t
    simp only [project_sector]
    obtain ⟨h₁,h₂,h₃,h₄⟩ := polygonRose_sides b t
    exact ⟨congrArg F h₁,congrArg F h₂,congrArg F h₃,congrArg F h₄⟩
  intro i
  change changeBase e hs (j _) = _
  rw [hj,edgeMapOf,changeBase_loop]
  apply congrArg loop
  ext t
  exact congrArg F (he _)

namespace Presentation
variable {s : S} {g : ℕ} (P : Presentation s g)

theorem quotient_action (w : FreeGroup (Letter g)) :
    P.iso (QuotientGroup.mk' (normalRelator g) w) =
      FreeGroup.lift (fun i => loop (P.α i)) w := by
  have he : P.iso.toMonoidHom.comp (QuotientGroup.mk' (normalRelator g)) =
      FreeGroup.lift (fun i => loop (P.α i)) := by
    let f : (Letter g → PiOne s) ≃ (FreeGroup (Letter g) →* PiOne s) := FreeGroup.lift
    apply f.symm.injective
    funext i
    change P.iso (QuotientGroup.mk' (normalRelator g) (FreeGroup.of i)) = _
    rw [P.iso_edge]
    exact congrFun (f.symm_apply_apply (fun i => loop (P.α i))).symm i
  exact DFunLike.congr_fun he w

theorem holonomy_relator {G : Type} [Group G] (ρ : PiOne s →* G) :
    FreeGroup.lift (fun i => ρ (loop (P.α i))) (relator g) = 1 := by
  let m := ρ.comp (FreeGroup.lift (fun i => loop (P.α i)))
  have hm : FreeGroup.lift (fun i => ρ (loop (P.α i))) = m := by
    let f : (Letter g → G) ≃ (FreeGroup (Letter g) →* G) := FreeGroup.lift
    apply f.symm.injective
    funext i
    refine (congrFun (f.symm_apply_apply (fun i => ρ (loop (P.α i)))) i).trans ?_
    change ρ (loop (P.α i)) = m (FreeGroup.of i)
    simp [m]
  have hr : QuotientGroup.mk' (normalRelator g) (relator g) = 1 := by
    change relator g ∈ (QuotientGroup.mk' (normalRelator g)).ker
    rw [QuotientGroup.ker_mk']
    exact Subgroup.subset_normalClosure (Set.mem_singleton _)
  rw [hm]
  change ρ (FreeGroup.lift (fun i => loop (P.α i)) _) = _
  rw [← P.quotient_action,hr,map_one,map_one]

end Presentation

end ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan
end
