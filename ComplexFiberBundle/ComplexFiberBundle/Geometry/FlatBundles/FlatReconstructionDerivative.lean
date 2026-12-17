import ComplexFiberBundle.Geometry.FlatBundles.FlatBiholomorphism

/-! # The reconstruction preserves the actual horizontal lift -/

noncomputable section
set_option quotPrecheck false

open Set Filter Topology
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.FlatCharts.HorizontalProducts

open Suspension

universe u
variable {X B Y : ComplexManifold.{u}} {f : X.carrier → B.carrier} {ι : Type u}
  {split : ∀ x, TangentSequence.HorizontalLift (E := X.model) (B := B.model) f x}
  (A : HorizontalProducts X B Y f split ι)
  {E Γ : Type u} [TopologicalSpace E] [Group Γ] [MulAction Γ E]
  [ContinuousConstSMul Γ E] {p : E → B.carrier} (cover : IsCoveringMap p)
  (invariant : ∀ g : Γ, ∀ z : E, p (g • z) = p z)
  (frame : (s : B.carrier) → CoverFiber p s)
  (free : ∀ s (g : Γ), g • (frame s).val = (frame s).val → g = 1)
  (transitive : ∀ s (b : CoverFiber p s), ∃ g : Γ, g • (frame s).val = b.val)
  [Nonempty B.carrier] [SimplyConnectedSpace E]
  [TopologicalSpace Γ] [DiscreteTopology Γ] [LocallyPathConnectedSpace B.carrier] [Nonempty Y.carrier]
  (D : DeckAtlas p invariant)

local notation "R" => atlasRepresentation Y A.core A.flat A.fiberHolomorphic cover invariant frame free transitive
local instance : MulAction Γ (R).V.carrier := actionOnPoints R
local instance : ContinuousConstSMul Γ (R).V.carrier :=
  ⟨fun g => ((R).ρ g).asHom.holomorphic.continuous⟩
local instance : Nonempty (R).V.carrier :=
  let s := Classical.arbitrary B.carrier
  let e := (biholomorphicReconstruction Y A.core A.flat A.fiberHolomorphic
    cover invariant frame free transitive).app (.mk s)
  ⟨e.inv.toFun (Classical.arbitrary Y.carrier)⟩
local notation "T" => Total Γ E (R).V.carrier
local notation "π" => project (Y := (R).V.carrier) p invariant
local notation "Φ" => A.originalReconstruction cover invariant frame free transitive
local notation "IB" => 𝓘(ℂ,B.model)
local notation "IX" => 𝓘(ℂ,X.model)
local notation "IP" => ModelWithCorners.prod 𝓘(ℂ,B.model) 𝓘(ℂ,(R).V.model)
local notation "t(" s ")" => trivialization (Y := (R).V.carrier) p invariant
  (D.chart s) cover.continuous (D.domain s).isOpen ⟨s,D.mem s⟩

/-- The comparison sends the derivative of the constant-fiber section in
the suspension chart to the prescribed original lift. -/
theorem reconstruction_pushes_horizontal (z : T) (v : B.model) :
    letI : ChartedSpace (ModelProd B.model (R).V.model) T :=
      D.complexChartedSpace p invariant cover.continuous
    let b := π z
    mfderiv IP IX Φ z (mfderiv IB IP
      (fun s => (t(b)).toOpenPartialHomeomorph.symm (s,((t(b)) z).2)) b v) =
      (split (Φ z)).val v := by
  letI : ChartedSpace (ModelProd B.model (R).V.model) T :=
    D.complexChartedSpace p invariant cover.continuous
  let b := π z
  let t := t(b)
  let γ := fun s => t.toOpenPartialHomeomorph.symm (s,(t z).2)
  change mfderiv IP IX Φ z (mfderiv IB IP γ b v) = (split (Φ z)).val v
  have hb : b ∈ t.baseSet := D.mem b
  have hin : z ∈ t.source := t.mem_source.mpr hb
  have γb : γ b = z := t.symm_apply_mk_proj hin
  have dγ : MDifferentiableAt IB IP γ b := by
    have ht := (D.contMDiffAt_productChart_symm (B := B.model) (V := (R).V.model)
      p invariant cover.continuous z).mdifferentiableAt (by simp)
    have hc : t z = (b,(t z).2) := Prod.ext (t.proj_toFun z hin) rfl
    change MDifferentiableAt IP IP t.toOpenPartialHomeomorph.symm (t z) at ht
    rw [hc] at ht
    exact ht.comp b (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have dΦ := (A.originalReconstruction_biholomorphic cover invariant frame free transitive D).1 z
  erw [← mfderiv_comp_apply_of_eq b dΦ dγ γb]
  obtain ⟨U,oU,mem,sub,H,eq⟩ :=
    A.originalReconstruction_in_deckChart cover invariant frame free transitive D b
  let i := A.indexAt b
  let d := A.chart i
  let σ := fun s => d.toOpenPartialHomeomorph.symm (s,H.hom.toFun (t z).2)
  have germ : Φ ∘ γ =ᶠ[𝓝 b] σ := by
    filter_upwards [oU.mem_nhds mem] with s hs
    have hst : s ∈ t.baseSet := (sub hs).1
    have hp : π (γ s) = s := t.proj_symm_apply' hst
    have hq : f (Φ (γ s)) = s :=
      (A.originalReconstruction_projects cover invariant frame free transitive _).trans hp
    have hd : Φ (γ s) ∈ d.source := d.mem_source.mpr (hq.symm ▸ (sub hs).2)
    have he := eq (γ s) (hp.symm ▸ hs)
    change d (Φ (γ s)) = Prod.map id H.hom.toFun (t (γ s)) at he
    rw [show t (γ s) = (s,(t z).2) from t.apply_symm_apply' hst] at he
    change Φ (γ s) = σ s
    unfold σ
    exact (d.toOpenPartialHomeomorph.left_inv hd).symm.trans
      (congrArg d.toOpenPartialHomeomorph.symm he)
  rw [germ.mfderiv_eq]
  have atPoint : Φ z = σ b := (congrArg Φ γb).symm.trans germ.eq_of_nhds
  rw [atPoint]
  exact A.horizontal i b (sub mem).2 _ v

end NonlinearHodge.PaperGeometry.FlatCharts.HorizontalProducts
