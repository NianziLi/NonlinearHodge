import ComplexFiberBundle.Topology.Surfaces.WordRun
import Mathlib.Tactic.Group
noncomputable section
open scoped unitInterval
open NzLean.HolomorphicConnections.PolygonEdgePresentation
open NzLean.HolomorphicConnections.FlatPrincipalDeckDescent
namespace ComplexFiberBundle.Topology.Surfaces.Clutching
set_option maxHeartbeats 2400000

variable {S E G U Γ : Type} [TopologicalSpace E]
  [Group G] [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [Group Γ]
  {p : E → S} {q : U →* G} {g : ℕ} {R : FrameRule p (Rose (Letter g)) G Γ}

section Lifts
variable [TopologicalSpace G] [PreconnectedSpace U]

lemma conjugate_same (hq : IsCoveringMap q) {a b : U} (h : q a = q b) (z : U) :
    a * z * a⁻¹ = b * z * b⁻¹ := by
  have e : q ∘ (fun t : U => a * t * a⁻¹) = q ∘ (fun t : U => b * t * b⁻¹) := by
    funext t
    simp only [Function.comp_apply,map_mul,map_inv,h]
  exact congrFun (hq.eq_of_comp_eq (by fun_prop) (by fun_prop) e 1 (by simp)) z

lemma commutator_same (hq : IsCoveringMap q) {a b x y : U}
    (h : q a = q b) (k : q x = q y) : commWord a x = commWord b y := by
  unfold commWord
  rw [conjugate_same hq h]
  calc
    b*x*b⁻¹*x⁻¹ = (x*b*x⁻¹*b⁻¹)⁻¹ := by group
    _ = _ := by rw [conjugate_same hq k]; group

theorem relator_same (hq : IsCoveringMap q) (u w : Letter g → U) (h : ∀ i, q (u i) = q (w i)) :
    FreeGroup.lift u (relator g) = FreeGroup.lift w (relator g) := by
  unfold relator
  generalize List.finRange g = l
  induction l with
  | nil => simp [relOn]
  | cons i l ih =>
    simp only [relOn,commWord,map_mul,map_inv,FreeGroup.lift_apply_of,ih]
    exact congrArg (fun z => z * FreeGroup.lift w (relOn l))
      (commutator_same hq (h (i,false)) (h (i,true)))

omit [PreconnectedSpace U] [IsTopologicalGroup U] in
theorem follow_edge (hq : IsCoveringMap q) (i : Letter g) (a : Γ)
    (he : R.read R.x₀ (vtx (Letter g)) = 1)
    (z : Path R.x₀ (deckEval R.D a R.x₀))
    (hz : ∀ t, p (z t) = R.W (edge i t))
    (hc : Continuous (fun t => R.read (z t) (edge i t))) :
    ∃ u, Follows R q (edge i) a u := by
  let k : C(I,G) := ⟨fun t => R.read (z t) (edge i t),hc⟩
  have k₀ : k 0 = q 1 := by
    change R.read (z 0) (edge i 0) = _
    rw [z.source,Path.source,he,map_one]
  have h : p R.x₀ = R.W (vtx (Letter g)) := by
    simpa only [z.source,Path.source] using hz 0
  have k₁ : k 1 = R.ρ a := by
    change R.read (z 1) (edge i 1) = _
    rw [z.target,Path.target,R.equiv _ _ _ h,he,mul_one]
  let r := hq.liftPath k 1 k₀
  have hl (t : I) : q (r t) = k t := congrFun (hq.liftPath_lifts k 1 k₀) t
  exact ⟨r 1,(hl _).trans k₁,z,⟨r,hq.liftPath_zero k 1 k₀,rfl⟩,fun t => ⟨hz t,hl t⟩⟩

theorem liftWord (hq : IsCoveringMap q) (a : Letter g → Γ)
    (hr : FreeGroup.lift a (relator g) = 1)
    (hW : p R.x₀ = R.W (vtx (Letter g)))
    (he : R.read R.x₀ (vtx (Letter g)) = 1)
    (h : ∀ i, ∃ z : Path R.x₀ (deckEval R.D (a i) R.x₀),
      (∀ t, p (z t) = R.W (edge i t)) ∧ Continuous (fun t => R.read (z t) (edge i t)))
    (w : Letter g → U) (hw : ∀ i, q (w i) = R.ρ (a i)) :
    Follows R q (boundary g) 1 (FreeGroup.lift w (relator g)) := by
  have H (i : Letter g) : ∃ u, Follows R q (edge i) (a i) u := by
    obtain ⟨z,hz,hc⟩ := h i
    exact follow_edge hq i (a i) he z hz hc
  choose u hu using H
  have k := positiveWord a u hW he hu
  rw [hr,relator_same hq u w (fun i => (hu i).1.trans (hw i).symm)] at k
  exact k

end Lifts
end ComplexFiberBundle.Topology.Surfaces.Clutching
end
