import ComplexFiberBundle.Topology.Surfaces.CommutatorFrameWord
import ComplexFiberBundle.Topology.Surfaces.RadialPolygonDisk

noncomputable section
open Set Metric Filter
open NzLean.HolomorphicConnections
open NzLean.HolomorphicConnections.PolygonFace
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
open scoped Manifold Topology unitInterval
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


variable {g : ℕ}

lemma Links.flat_segment {α β : Type*} (a : α → I → RoundDisk) (w : List β)
    (f : β → List α) (p : ℕ → RoundDisk) (h : ∀ k, ∀ hk : k < w.length,
      Links a (f w[k]) (p k) (p (k+1))) :
    Links a (w.flatMap f) (p 0) (p w.length) := by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih =>
    rw [List.flatMap_cons]
    exact (h 0 (by simp)).append (ih (fun k => p (k+1))
      (fun k hk => h (k+1) (by simpa using hk)))

lemma polygonWord_closes (a : Side g → I → RoundDisk)
    (hc : ∀ i, a i 1 = a (nextSide i) 0) : ∃ x, Links a (polygonWord g) x x := by
  let pos : ℕ → Block g := fun k => ⟨if k < max g 1 then k else 0,by split <;> omega⟩
  let start : ℕ → RoundDisk := fun k => a (pos k,0) 0
  have h := Links.flat_segment a (List.finRange (max g 1)) (blockSides (g:=g)) start (by
    intro k hk
    have hlt : k < max g 1 := by simpa using hk
    have he : (List.finRange (max g 1))[k] = pos k := by
      apply Fin.ext
      simp [pos,hlt]
    have he' : advance (pos k) = pos (k+1) := by
      apply Fin.ext
      simp [advance,pos,hlt]
    rw [he]
    let b := pos k
    have ht : a (b,3) 1 = start (k+1) := by
      rw [hc]
      change a (advance (pos k),0) 0 = _
      rw [he']
    exact ⟨rfl,hc (b,0),hc (b,1),hc (b,2),ht⟩)
  have he : start (List.finRange (max g 1)).length = start 0 := by simp [start,pos]
  rw [he] at h
  exact ⟨_,h⟩

/-- A closed-disk map to the original cellular model presents it by
exactly the side identifications, without adding any vertex equations. -/
theorem polygonMap (hg : 1 ≤ g) (e : PolygonFace.Disk g ≃ₜ RoundDisk)
    (a : Side g → I → RoundDisk) (he : ∀ i t, e (sidePoint i t).val = a i t) :
    WordMap pairedSide (polygonWord g) a (PolygonFace.chart .polygon ∘ e.symm) := by
  obtain ⟨F,_,hF⟩ := polygonFanRealization hg
  let P := e.symm.trans (diskFanHomeomorph g)
  have hs (i : Side g) (t : I) : P (a i t) = edge i t := by
    rw [← he]
    simp only [P, Homeomorph.trans_apply, e.symm_apply_apply,diskSide_edge]
  refine ⟨(chart_continuous g .polygon).comp e.symm.continuous,
    (chart_surjective g .polygon).comp e.symm.surjective,?_,?_⟩
  · intro i _ t
    apply F.injective
    simp only [Function.comp_apply,hF]
    change fanQ (P (a i t)) = fanQ (P (a (pairedSide i) (σ t)))
    rw [hs,hs]
    exact Quot.sound (show sideIdentification edge _ _ from ⟨i,t,σ t,rfl,rfl,rfl⟩)
  intro p hp x y h
  have hr : ∀ x y : Fan g, sideIdentification edge x y → p (P.symm x) = p (P.symm y) := by
    rintro _ _ ⟨i,t,u,hu,rfl,rfl⟩
    have hu' : u = σ t := Subtype.ext hu
    rw [hu',← hs,← hs,P.symm_apply_apply,P.symm_apply_apply]
    exact hp _ (mem_polygonWord i) t
  let k : FanSurface g → Prop := Quot.lift (fun z => p (P.symm z)) hr
  have hxy : fanQ (P x) = fanQ (P y) := by
    simpa only [Function.comp_apply,hF,P,Homeomorph.trans_apply] using congrArg F h
  have hh : p (P.symm (P x)) = p (P.symm (P y)) := congrArg k hxy
  simpa only [P.symm_apply_apply] using hh

theorem polygonModel (hg : 1 ≤ g) :
    Models (Space g .polygon) pairedSide (polygonWord g) := by
  obtain ⟨a,e,hc,hi,hb,hcov,hsep,hstart,hclose,_,he,_⟩ := existsPolygonRadialDisk g
  refine ⟨a,_,?_,polygonMap hg e a he⟩
  refine ⟨fun i _ => hc i,fun i _ => hi i,fun i _ => hb i,?_,
    fun i _ j _ => hsep i j,fun i _ j _ => hstart i j,polygonWord_closes a hclose⟩
  intro z hz
  obtain ⟨i,h⟩ := hcov z hz
  exact ⟨i,mem_polygonWord _,h⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
