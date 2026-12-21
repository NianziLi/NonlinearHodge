import NonlinearBKNMorphism.Geometry.FlatBundles.FlatHolomorphicReconstruction
import Mathlib.Topology.Connected.LocallyPathConnected

/-! # Joint holomorphic product formulas for the suspension comparison -/

noncomputable section
open CategoryTheory Set
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.FlatCharts

open Suspension
universe u
variable {ι B : Type u} [TopologicalSpace B] (Y : ComplexManifold.{u})
  (Z : FiberBundleCore ι B Y.carrier) (flat : Flat Z) (hol : FiberHolomorphic Y Z)

local notation "P" => horizontalCore Z flat
local notation "cov" => horizontal_isCoveringMap Z flat

/-- A single flat chart reads the same fiber coordinate at the endpoints
of any continuation whose entire base path remains in the chart. -/
theorem chartLabel_endpoint {s t : B} (γ : Path s t) (i : ι)
    (h : ∀ u, γ u ∈ Z.baseSet i) (x : CoverFiber (P).proj s) :
    (Z.localTriv i (originalPoints Z flat x.val)).2 =
    (Z.localTriv i (originalPoints Z flat (coverEndpoint cov γ x).val)).2 := by
  obtain ⟨y,rfl⟩ := (pointFrame Y Z flat s).surjective x
  have hc := continued_chart_constant Y Z flat γ i (show (0 : unitInterval) ≤ 1 from bot_le)
    (fun u _ => h u) y
  rw [γ.source, γ.target, continuedValue_zero] at hc
  change Z.coordChange (Z.indexAt s) i s y =
    Z.coordChange (Z.indexAt (continued Y Z flat γ y 1).1) i
      (continued Y Z flat γ y 1).1 (continuedValue Y Z flat γ 1 y)
  rw [continued_base, γ.target]
  exact hc

variable {E Γ : Type u} [TopologicalSpace E] [Group Γ] [MulAction Γ E]
  [ContinuousConstSMul Γ E] {p : E → B} (cover : IsCoveringMap p)
  (invariant : ∀ g : Γ, ∀ z : E, p (g • z) = p z)
  (frame : (s : B) → CoverFiber p s)
  (free : ∀ s (g : Γ), g • (frame s).val = (frame s).val → g = 1)
  (transitive : ∀ s (b : CoverFiber p s), ∃ g : Γ, g • (frame s).val = b.val)
  [Nonempty B] [SimplyConnectedSpace E]

local notation "R" => atlasRepresentation Y Z flat hol cover invariant frame free transitive
local instance : MulAction Γ (R).V.carrier := actionOnPoints R
local notation "rec" => geometricReconstruction Y Z flat hol cover invariant frame free transitive
local notation "Φ" => geometricFiberIso Y Z flat hol cover invariant frame free transitive
local notation "Ψ" => biholomorphicReconstruction Y Z flat hol cover invariant frame free transitive

theorem comparison_chart_along {s t : B} (γ : Path s t) (i : ι)
    (h : ∀ u, γ u ∈ Z.baseSet i) (a : CoverFiber p s) (b : CoverFiber p t)
    (η : Path a.val b.val) (lifts : ∀ u, p (η u) = γ u) (y : (R).V.carrier) :
    (Z.localTriv i (rec (quotientMap (a.val,y)))).2 =
    (Z.localTriv i (rec (quotientMap (b.val,y)))).2 := by
  let z := fiberRep invariant a y
  have last : coverEndpoint cover γ a = b := Subtype.ext (coverEndpoint_of_lift cover γ a η lifts)
  have cmp := geometricReconstruction_transport Y Z flat hol cover invariant frame free transitive γ z
  rw [show pathTransport cover invariant γ z = fiberRep invariant b y by
    rw [show z = fiberRep invariant a y from rfl, pathTransport_onRep, last]] at cmp
  change (Z.localTriv i (rec z.val)).2 = (Z.localTriv i (rec (fiberRep invariant b y).val)).2
  rw [cmp, geometricReconstruction_onFiber]
  exact chartLabel_endpoint Y Z flat γ i h _

/-- Flat coordinate changes and their inverse at a single fiber are
biholomorphic. -/
def transitionIso (i j : ι) (s : B) (h : s ∈ Z.baseSet i ∩ Z.baseSet j) : Y ≅ Y where
  hom := ⟨Z.coordChange i j s, hol i j s h⟩
  inv := ⟨Z.coordChange j i s, hol j i s ⟨h.2,h.1⟩⟩
  hom_inv_id := by
    apply ComplexManifold.HolomorphicMap.ext
    intro y
    exact (Z.coordChange_comp i j i s ⟨h,h.1⟩ y).trans (Z.coordChange_self i s h.1 y)
  inv_hom_id := by
    apply ComplexManifold.HolomorphicMap.ext
    intro y
    exact (Z.coordChange_comp j i j s ⟨⟨h.2,h.1⟩,h.2⟩ y).trans (Z.coordChange_self j s h.2 y)

/-- On a path-connected flat coordinate domain with a local section of the
cover, the entire comparison takes the form (b,y) ↦ (b,H(y)) for a single
biholomorphism H independent of b. -/
theorem comparison_localProduct (i : ι) (U : Set B) (conn : IsPathConnected U)
    (sub : U ⊆ Z.baseSet i) (σ : C(U,E)) (sectionEq : ∀ b : U, p (σ b) = b.val) :
    ∃ H : (R).V ≅ Y, ∀ (b : U) (y : (R).V.carrier),
      Z.localTriv i (rec (quotientMap (σ b,y))) = (b.val, H.hom.toFun y) := by
  obtain ⟨x, hx, _⟩ := (show IsPathConnected U from conn)
  let x₀ : U := ⟨x,hx⟩
  obtain ⟨g, hg⟩ := transitive x (⟨σ x₀, sectionEq x₀⟩ : CoverFiber p x)
  let H := ((R).ρAut g⁻¹).asIso ≪≫ (Ψ).app (.mk x) ≪≫
    transitionIso Y Z hol (Z.indexAt x) i x ⟨Z.mem_baseSet_at _,sub hx⟩
  refine ⟨H, fun b y => Prod.ext ?_ ?_⟩
  · have hq : Z.proj (rec (quotientMap (σ b,y))) = b.val :=
      (geometricReconstruction_projects Y Z flat hol cover invariant frame free transitive _).trans (sectionEq b)
    exact ((Z.localTriv i).coe_fst' (hq ▸ sub b.property)).trans hq
  · obtain ⟨γ,hγ⟩ := conn.joinedIn x hx b.val b.property
    let η : Path (σ x₀) (σ b) := {
      toFun := fun u => σ ⟨γ u, hγ u⟩
      continuous_toFun := σ.continuous.comp (γ.continuous.subtype_mk hγ)
      source' := congrArg σ (Subtype.ext γ.source)
      target' := congrArg σ (Subtype.ext γ.target) }
    let a : CoverFiber p x := ⟨σ x₀, sectionEq x₀⟩
    let b' : CoverFiber p b.val := ⟨σ b, sectionEq b⟩
    have transport := comparison_chart_along Y Z flat hol cover invariant frame free transitive γ i
      (fun u => sub (hγ u)) a b' η (fun u => sectionEq ⟨γ u,hγ u⟩) y
    have deck : a = deckOnFiber invariant g (frame x) := Subtype.ext hg.symm
    have eqRep : quotientMap (a.val,y) = quotientMap ((frame x).val,g⁻¹ • y) :=
      congrArg Subtype.val (deck ▸ fiberRep_translate invariant (frame x) g y)
    rw [← transport, eqRep, geometricReconstruction_onRep]
    rfl

/-- There is such a product formula near every base point. The local
section of the regular cover is constructed from its covering map. -/
theorem comparison_localProduct_at [LocallyPathConnectedSpace B] (x : B) :
    ∃ (U : Set B) (_ : IsOpen U) (_ : x ∈ U) (i : ι), U ⊆ Z.baseSet i ∧
    ∃ (σ : C(U,E)) (_ : ∀ b : U, p (σ b) = b.val) (H : (R).V ≅ Y),
      ∀ (b : U) (y : (R).V.carrier),
        Z.localTriv i (rec (quotientMap (σ b,y))) = (b.val, H.hom.toFun y) := by
  let F := p ⁻¹' ({x} : Set B)
  let u : F := ⟨(frame x).val, (frame x).property⟩
  let : Nonempty F := ⟨u⟩
  let e := (cover x).toTrivialization
  let O := e.baseSet
  let b : {a : E // p a ∈ O} ≃ₜ O × F := e.preimageHomeomorph Subset.rfl
  let σ (v : O) := (b.symm (v,u)).val
  have hσ : Continuous σ := (b.symm.continuous_toFun.comp
    (continuous_id.prodMk continuous_const)).subtype_val
  have law (v : O) : p (σ v) = v.val := by
    have h := congrArg (fun z : O × F => z.1.val) (b.apply_symm_apply (v,u))
    exact (e.proj_toFun _ (e.mem_source.mpr (b.symm (v,u)).property)).symm.trans h
  let W := O ∩ Z.baseSet (Z.indexAt x)
  have hw : IsOpen W := e.open_baseSet.inter (Z.isOpen_baseSet _)
  have hx : x ∈ W := ⟨(cover x).mem_toTrivialization_baseSet, Z.mem_baseSet_at x⟩
  let U := pathComponentIn W x
  have sub : U ⊆ W := pathComponentIn_subset
  let j (z : U) : O := ⟨z.val, (sub z.property).1⟩
  let τ : C(U,E) := ⟨σ ∘ j, hσ.comp (continuous_subtype_val.subtype_mk _)⟩
  have hτ (v : U) : p (τ v) = v.val := law (j v)
  have hsub : U ⊆ Z.baseSet (Z.indexAt x) := fun z hz => (sub hz).2
  obtain ⟨H, hH⟩ := comparison_localProduct Y Z flat hol cover invariant frame free transitive
    (Z.indexAt x) U (isPathConnected_pathComponentIn hx) hsub τ hτ
  exact ⟨U,hw.pathComponentIn x,mem_pathComponentIn_self hx,Z.indexAt x,hsub,τ,hτ,H,hH⟩

end NonlinearHodge.PaperGeometry.FlatCharts
