import ComplexFiberBundle.Topology.Surfaces.PolygonEdgePresentation
import ComplexFiberBundle.Geometry.FlatBundles.FlatPrincipalDeckDescent

noncomputable section
open scoped unitInterval
open NzLean.HolomorphicConnections.PolygonEdgePresentation
open NzLean.HolomorphicConnections.FlatPrincipalDeckDescent
namespace ComplexFiberBundle.Topology.Surfaces.Clutching
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X E G U Γ : Type} [TopologicalSpace X] [TopologicalSpace E]
  [Group G] [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [Group Γ]
  {p : E → S}

/-- A flat frame on the cover reads a section of the graph as a group
coordinate. We only use the change rule over the appropriate fibre. -/
structure FrameRule (p : E → S) (X : Type) (G Γ : Type) [Group G] [Group Γ] where
  x₀ : E
  D : Γ ≃* deckGroup p
  ρ : Γ →* G
  W : X → S
  read : E → X → G
  equiv : ∀ a z t, p z = W t → read (deckEval D a z) t = ρ a * read z t

variable {q : U →* G} {R : FrameRule p X G Γ} {v : X}

/-- Both components are paths. The first follows the base loop in the
cover. The second lifts the group coordinate of the chosen section. -/
def Follows (R : FrameRule p X G Γ) (q : U →* G) (l : Path v v) (a : Γ) (u : U) : Prop :=
  q u = R.ρ a ∧
    ∃ (z : Path R.x₀ (deckEval R.D a R.x₀)) (h : Path 1 u),
      ∀ t, p (z t) = R.W (l t) ∧ q (h t) = R.read (z t) (l t)

lemma shift_mul (D : Γ ≃* deckGroup p) (a b : Γ) (x : E) :
    deckEval D (a*b) x = deckEval D a (deckEval D b x) :=
  congrArg (fun f : deckGroup p => f.val x) (map_mul D a b)

lemma shift_one (D : Γ ≃* deckGroup p) (x : E) : deckEval D 1 x = x :=
  congrArg (fun f : deckGroup p => f.val x) (map_one D)

variable {a b : Γ} {u w : U} {l m : Path v v}

lemma Follows.join (h : Follows R q l a u) (k : Follows R q m b w) :
    Follows R q (l.trans m) (a*b) (u*w) := by
  obtain ⟨hu,z,s,h⟩ := h
  obtain ⟨hw,y,t,k⟩ := k
  let y' : Path (deckEval R.D a R.x₀) (deckEval R.D (a*b) R.x₀) :=
    (y.map (R.D a).val.continuous).cast rfl (shift_mul _ _ _ _)
  let t' : Path u (u*w) :=
    (t.map (continuous_const.mul continuous_id : Continuous (fun r : U => u*r))).cast
      (mul_one _).symm rfl
  refine ⟨by rw [map_mul, map_mul, hu, hw], z.trans y',s.trans t',fun i => ?_⟩
  have right (j : I) : p (y' j) = R.W (m j) ∧ q (t' j) = R.read (y' j) (m j) := by
    refine ⟨((R.D a).property _).trans (k j).1,?_⟩
    change q (u * t j) = R.read (deckEval R.D a (y j)) (m j)
    rw [map_mul,hu,(k j).2,R.equiv _ _ _ (k j).1]
  simp only [Path.trans_apply]
  split
  · exact h _
  · exact right _

lemma Follows.reverse (h : Follows R q l a u) : Follows R q l.symm a⁻¹ u⁻¹ := by
  obtain ⟨hu,z,s,h⟩ := h
  have hz : R.x₀ = deckEval R.D a⁻¹ (deckEval R.D a R.x₀) := by
    rw [← shift_mul, inv_mul_cancel,shift_one]
  let y : Path R.x₀ (deckEval R.D a⁻¹ R.x₀) :=
    (z.symm.map (R.D a⁻¹).val.continuous).cast hz rfl
  let t : Path 1 u⁻¹ :=
    (s.symm.map (continuous_const.mul continuous_id : Continuous (fun r : U => u⁻¹*r))).cast
      (inv_mul_cancel _).symm (mul_one _).symm
  refine ⟨by rw [map_inv, hu,map_inv], y,t,fun i => ?_⟩
  let j := unitInterval.symm i
  refine ⟨((R.D a⁻¹).property (z j)).trans (h j).1,?_⟩
  change q (u⁻¹ * s j) = R.read (deckEval R.D a⁻¹ (z j)) (l j)
  rw [map_mul,map_inv,hu,(h j).2,R.equiv _ _ _ (h j).1,map_inv]

omit [IsTopologicalGroup U] in
lemma Follows.stationary (h : p R.x₀ = R.W v) (he : R.read R.x₀ v = 1) :
    Follows R q (Path.refl v) 1 1 := by
  refine ⟨by simp, (Path.refl R.x₀).cast rfl (shift_one _ _),Path.refl _,?_⟩
  exact fun _ => ⟨h,(map_one q).trans he.symm⟩

variable {g : ℕ} {R' : FrameRule p (Rose (Letter g)) G Γ}

theorem positiveWord (a : Letter g → Γ) (u : Letter g → U)
    (hW : p R'.x₀ = R'.W (vtx (Letter g)))
    (he : R'.read R'.x₀ (vtx (Letter g)) = 1)
    (h : ∀ i, Follows R' q (edge i) (a i) (u i)) :
    Follows R' q (boundary g) (FreeGroup.lift a (relator g))
      (FreeGroup.lift u (relator g)) := by
  unfold boundary relator
  generalize List.finRange g = l
  induction l with
  | nil =>
    simp only [boundaryOn, relOn, map_one]
    exact Follows.stationary hW he
  | cons i l ih =>
    have A := h (i,false)
    have B := h (i,true)
    simp only [boundaryOn,blockLoop,relOn,commWord,map_mul,map_inv,FreeGroup.lift_apply_of]
    exact (((A.join B).join A.reverse).join B.reverse).join ih

end ComplexFiberBundle.Topology.Surfaces.Clutching
end
