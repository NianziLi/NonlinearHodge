import NonlinearBKNMorphism.Geometry.Suspension.SuspensionTopology

/-! # Descent of equivariant holomorphic maps to suspensions -/

open Set Filter Topology TopologicalSpace
open scoped Manifold
noncomputable section

namespace NonlinearHodge.PaperGeometry.Suspension

variable {S E Γ Y : Type*} [Group Γ] [MulAction Γ E] [MulAction Γ Y]
  [TopologicalSpace S] [TopologicalSpace E] [TopologicalSpace Y]
  [TopologicalSpace Γ] [DiscreteTopology Γ] [ContinuousConstSMul Γ Y] [Nonempty Y]
  (p : E → S) (preserve : ∀ g : Γ, ∀ e : E, p (g • e) = p e)
  (hp : Continuous p) (A : DeckAtlas p preserve)
  {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [ChartedSpace B S] [ChartedSpace V Y]

local notation "T" => Total Γ E Y
local notation "PModel" => ModelWithCorners.prod 𝓘(ℂ,B) 𝓘(ℂ,V)

theorem DeckAtlas.contMDiffAt_productChart_symm (z : T) :
    letI : ChartedSpace (ModelProd B V) T := A.complexChartedSpace (Y := Y) p preserve hp
    let e := A.productChart p preserve hp (project p preserve z)
    ContMDiffAt PModel PModel ⊤ e.symm (e z) := by
  letI := A.productChartedSpace (Y := Y) p preserve hp
  letI : ChartedSpace (ModelProd B V) T := ChartedSpace.comp (ModelProd B V) (S × Y) T
  let e := chartAt (S × Y) z
  have hz := mem_chart_source (S × Y) z
  apply contMDiffAt_iff.mpr
  refine ⟨e.symm.continuousAt (e.map_source hz), ?_⟩
  apply contDiffWithinAt_id.congr_of_eventuallyEq_of_mem
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := PModel) z] with y hy
    exact writtenInExtChartAt_chartAt_symm_comp (I := PModel) z hy
  · exact ⟨_,rfl⟩

variable {Z : Type*} [TopologicalSpace Z] [MulAction Γ Z] [ContinuousConstSMul Γ Z] [Nonempty Z]
  (g : Y → Z) (equivariance : ∀ a : Γ, ∀ y : Y, g (a • y) = a • g y)

omit [TopologicalSpace Γ] [DiscreteTopology Γ] [ContinuousConstSMul Γ Y]
    [TopologicalSpace E] [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace Z]
    [ContinuousConstSMul Γ Z] [Nonempty Y] [Nonempty Z] in
theorem project_mapFiber (z : T) :
    project p preserve (mapFiber g equivariance z) = project p preserve z :=
  Quotient.inductionOn z (fun _ => rfl)

theorem trivialization_mapFiber {O : Opens S} (C : DeckChart p preserve O) (s : O)
    (z : T) (hz : project p preserve z ∈ O) :
    (trivialization (Y := Z) p preserve C hp O.isOpen s) (mapFiber g equivariance z) =
      Prod.map id g ((trivialization (Y := Y) p preserve C hp O.isOpen s) z) := by
  induction z using Quotient.inductionOn with
  | h v =>
    let a : RestrictedSource p O Y := ⟨v,hz⟩
    let a' : RestrictedSource p O Z := ⟨(v.1,g v.2),hz⟩
    let q := restrictedQuotient p preserve a
    let q' := restrictedQuotient p preserve a'
    change (trivialization (Y := Z) p preserve C hp O.isOpen s) q'.val =
      Prod.map id g ((trivialization (Y := Y) p preserve C hp O.isOpen s) q.val)
    rw [trivialization_apply_product p preserve C hp s q', trivialization_apply_product p preserve C hp s q]
    change _ = Prod.map id g _
    dsimp only [q, q']
    rw [toProduct_onRep, toProduct_onRep]
    refine Prod.ext ?_ ?_
    · rfl
    exact (equivariance _ _).symm

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [ChartedSpace W Z]
local notation "QModel" => ModelWithCorners.prod 𝓘(ℂ,B) 𝓘(ℂ,W)

theorem DeckAtlas.mdifferentiable_mapFiber (hg : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,W) g) :
    letI : ChartedSpace (ModelProd B V) T := A.complexChartedSpace (Y := Y) p preserve hp
    letI : ChartedSpace (ModelProd B W) (Total Γ E Z) := A.complexChartedSpace (Y := Z) p preserve hp
    MDifferentiable PModel QModel (mapFiber (E := E) g equivariance) := by
  letI : ChartedSpace (ModelProd B V) T := A.complexChartedSpace (Y := Y) p preserve hp
  letI : ChartedSpace (ModelProd B W) (Total Γ E Z) := A.complexChartedSpace (Y := Z) p preserve hp
  intro x
  let s := project p preserve x
  let u := trivialization (Y := Y) p preserve (A.chart s) hp (A.domain s).isOpen ⟨s,A.mem s⟩
  let v := trivialization (Y := Z) p preserve (A.chart s) hp (A.domain s).isOpen ⟨s,A.mem s⟩
  let F := mapFiber (E := E) g equivariance
  have hπ := project_mapFiber p preserve g equivariance x
  have hs : x ∈ u.source := u.mem_source.mpr (A.mem s)
  have hu : MDifferentiableAt PModel PModel u x :=
    (A.contMDiffAt_productChart (B := B) (V := V) p preserve hp x).mdifferentiableAt (by simp)
  have hv := (A.contMDiffAt_productChart_symm (B := B) (V := W) p preserve hp (F x)).mdifferentiableAt (by simp)
  change project p preserve (F x) = s at hπ
  rw [hπ] at hv
  have hmap : MDifferentiable PModel QModel (Prod.map id g : S × Y → S × Z) :=
    mdifferentiable_fst.prodMk (hg.comp mdifferentiable_snd)
  have chartEq (z : T) (hz : z ∈ u.source) : v (F z) = Prod.map id g (u z) :=
    trivialization_mapFiber p preserve hp g equivariance (A.chart s) ⟨s,A.mem s⟩ z (u.mem_source.mp hz)
  change MDifferentiableAt QModel QModel v.toOpenPartialHomeomorph.symm (v (F x)) at hv
  rw [chartEq x hs] at hv
  apply (hv.comp x ((hmap (u x)).comp x hu)).congr_of_eventuallyEq
  filter_upwards [u.open_source.mem_nhds hs] with z hz
  change F z = v.toOpenPartialHomeomorph.symm (Prod.map id g (u z))
  rw [← chartEq z hz]
  apply (v.toOpenPartialHomeomorph.left_inv _).symm
  apply v.mem_source.mpr
  change project p preserve (mapFiber g equivariance z) ∈ A.domain s
  rw [project_mapFiber]
  exact u.mem_source.mp hz

section Functoriality

variable {L : Type*} [MulAction Γ L]

omit [TopologicalSpace Γ] [DiscreteTopology Γ] [TopologicalSpace E] [TopologicalSpace Y]
    [Nonempty Y] [ContinuousConstSMul Γ Y] in
theorem mapFiber_id (z : T) :
    mapFiber (E := E) (id : Y → Y) (fun _ _ => rfl) z = z :=
  Quotient.inductionOn z (fun _ => rfl)

omit [TopologicalSpace Γ] [DiscreteTopology Γ] [TopologicalSpace E] [TopologicalSpace Y]
    [TopologicalSpace Z] [ContinuousConstSMul Γ Y] [ContinuousConstSMul Γ Z]
    [Nonempty Y] [Nonempty Z] in
theorem mapFiber_comp (k : Z → L) (hk : ∀ a : Γ, ∀ z : Z, k (a • z) = a • k z) (z : T) :
    mapFiber k hk (mapFiber g equivariance z) =
      mapFiber (k ∘ g) (fun a y => by simp only [Function.comp_apply, equivariance, hk]) z :=
  Quotient.inductionOn z (fun _ => rfl)

end Functoriality

section Bundled
universe u
variable {M N P : ComplexManifold.{u}} {E₀ Γ₀ : Type u}
  [Group Γ₀] [TopologicalSpace Γ₀] [DiscreteTopology Γ₀] [TopologicalSpace E₀]
  [MulAction Γ₀ E₀] [MulAction Γ₀ N.carrier] [ContinuousConstSMul Γ₀ N.carrier] [Nonempty N.carrier]
  [MulAction Γ₀ P.carrier] [ContinuousConstSMul Γ₀ P.carrier] [Nonempty P.carrier]
  (q : E₀ → M.carrier) (inv : ∀ a : Γ₀, ∀ e : E₀, q (a • e) = q e)
  (hq : Continuous q) (atlas : DeckAtlas q inv)
  (holN : ∀ a : Γ₀, ContMDiff 𝓘(ℂ,N.model) 𝓘(ℂ,N.model) ⊤ (fun y : N.carrier => a • y))
  (holP : ∀ a : Γ₀, ContMDiff 𝓘(ℂ,P.model) 𝓘(ℂ,P.model) ⊤ (fun z : P.carrier => a • z))

/-- An equivariant holomorphic map of fibers gives a holomorphic morphism
of the quotient manifolds over the base. -/
def DeckAtlas.holomorphicMapFiber (f : ComplexManifold.HolomorphicMap N P)
    (equiv : ∀ a : Γ₀, ∀ y, f (a • y) = a • f y) :
    ComplexManifold.HolomorphicMap (atlas.complexManifold (M := M) (N := N) q inv hq holN)
      (atlas.complexManifold (M := M) (N := P) q inv hq holP) where
  toFun := mapFiber f equiv
  holomorphic := by
    letI : ChartedSpace (M.model × N.model) (Total Γ₀ E₀ N.carrier) :=
      atlas.complexChartedSpace (Y := N.carrier) q inv hq
    letI : ChartedSpace (M.model × P.model) (Total Γ₀ E₀ P.carrier) :=
      atlas.complexChartedSpace (Y := P.carrier) q inv hq
    change MDifferentiable 𝓘(ℂ,M.model × N.model) 𝓘(ℂ,M.model × P.model) (mapFiber (E := E₀) f equiv)
    rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod]
    exact atlas.mdifferentiable_mapFiber q inv hq f equiv f.holomorphic

end Bundled
end NonlinearHodge.PaperGeometry.Suspension
