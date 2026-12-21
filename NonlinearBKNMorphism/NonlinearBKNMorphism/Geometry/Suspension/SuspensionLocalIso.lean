import NonlinearBKNMorphism.Geometry.Suspension.SuspensionMaps

/-! # Biholomorphic maps from local product formulas on a suspension -/

noncomputable section
open Set CategoryTheory Filter Topology
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.Suspension
universe u
variable {X B Y N : ComplexManifold.{u}} {f : X.carrier → B.carrier}
  {E Γ : Type u} [TopologicalSpace E] [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
  [MulAction Γ E] [MulAction Γ N.carrier] [ContinuousConstSMul Γ N.carrier] [Nonempty N.carrier]
  {p : E → B.carrier} (invariant : ∀ g : Γ, ∀ z : E, p (g • z) = p z) (hp : Continuous p)
  (D : DeckAtlas p invariant)
local notation "T" => Total Γ E N.carrier
local notation "P" => ModelWithCorners.prod 𝓘(ℂ,B.model) 𝓘(ℂ,N.model)
local notation "Q" => ModelWithCorners.prod 𝓘(ℂ,B.model) 𝓘(ℂ,Y.model)
local notation "π" => project (Y := N.carrier) p invariant
variable (e : (Total Γ E N.carrier) ≃ X.carrier) (projects : ∀ z, f (e z) = project (Y := N.carrier) p invariant z)
  (localForm : ∀ s : B.carrier, ∃ d : Bundle.Trivialization Y.carrier f,
    (∀ x, x ∈ d.source → MDifferentiableAt 𝓘(ℂ,X.model) (ModelWithCorners.prod 𝓘(ℂ,B.model) 𝓘(ℂ,Y.model)) d x) ∧
    (∀ q, q ∈ d.target → MDifferentiableAt (ModelWithCorners.prod 𝓘(ℂ,B.model) 𝓘(ℂ,Y.model)) 𝓘(ℂ,X.model) d.toOpenPartialHomeomorph.symm q) ∧
    ∃ (U : Set B.carrier) (_ : IsOpen U) (_ : s ∈ U),
      U ⊆ (D.domain s : Set B.carrier) ∩ d.baseSet ∧
      ∃ H : N ≅ Y, ∀ z : Total Γ E N.carrier, project (Y := N.carrier) p invariant z ∈ U →
        d (e z) = Prod.map id H.hom.toFun ((D.productChart p invariant hp s) z))

include projects localForm in
/-- Both directions of the geometric suspension comparison are jointly
holomorphic on the actual total spaces. -/
theorem differentiable_comparison :
    letI : ChartedSpace (ModelProd B.model N.model) T := D.complexChartedSpace p invariant hp
    MDifferentiable P 𝓘(ℂ,X.model) e ∧ MDifferentiable 𝓘(ℂ,X.model) P (e).symm := by
  letI : ChartedSpace (ModelProd B.model N.model) T := D.complexChartedSpace p invariant hp
  constructor
  · intro a
    let s := π a
    let u := trivialization (Y := N.carrier) p invariant (D.chart s)
      hp (D.domain s).isOpen ⟨s,D.mem s⟩
    obtain ⟨d,forward,inverse,U,hU,hs,sub,H,eq⟩ := localForm s
    let K := Prod.map (id : B.carrier → B.carrier) H.hom.toFun
    have hK : MDifferentiable P Q K := mdifferentiable_fst.prodMk (H.hom.holomorphic.comp mdifferentiable_snd)
    have eq' (z : T) (hz : π z ∈ U) : d (e z) = K (u z) := eq z hz
    have mem (z : T) (hz : π z ∈ U) : e z ∈ d.source := d.mem_source.2
      (by rw [projects]; exact (sub hz).2)
    have du : MDifferentiableAt P P u a := (D.contMDiffAt_productChart
      (B := B.model) (V := N.model) p invariant hp a).mdifferentiableAt (by simp)
    have dv := inverse (d (e a)) (d.toOpenPartialHomeomorph.map_source (mem a hs))
    change MDifferentiableAt Q 𝓘(ℂ,X.model) d.toOpenPartialHomeomorph.symm (d (e a)) at dv
    rw [eq' a hs] at dv
    apply (dv.comp a ((hK (u a)).comp a du)).congr_of_eventuallyEq
    filter_upwards [(hU.preimage (continuous_project p invariant hp)).mem_nhds hs] with z hz
    change e z = d.toOpenPartialHomeomorph.symm (K (u z))
    rw [← eq' z hz]
    exact (d.toOpenPartialHomeomorph.left_inv (mem z hz)).symm
  · intro x
    let a := (e).symm x
    let s := π a
    let u := trivialization (Y := N.carrier) p invariant (D.chart s)
      hp (D.domain s).isOpen ⟨s,D.mem s⟩
    obtain ⟨d,forward,inverse,U,hU,hs,sub,H,eq⟩ := localForm s
    let K := Prod.map (id : B.carrier → B.carrier) H.inv.toFun
    have hK : MDifferentiable Q P K := mdifferentiable_fst.prodMk (H.inv.holomorphic.comp mdifferentiable_snd)
    have proj (z : X.carrier) : π ((e).symm z) = f z := by
      rw [← projects, (e).apply_symm_apply]
    have hx : f x ∈ U := proj x ▸ hs
    have mem (z : X.carrier) (hz : f z ∈ U) : (e).symm z ∈ u.source :=
      u.mem_source.2 (by rw [proj]; exact (sub hz).1)
    have eq' (z : X.carrier) (hz : f z ∈ U) : u ((e).symm z) = K (d z) := by
      have h := eq ((e).symm z) (by rw [proj]; exact hz)
      rw [(e).apply_symm_apply] at h
      change d z = Prod.map id H.hom.toFun (u ((e).symm z)) at h
      rw [h]
      apply Prod.ext
      · rfl
      · exact (congrArg (fun k : N ⟶ N => k.toFun (u ((e).symm z)).2) H.hom_inv_id).symm
    have hd : x ∈ d.source := d.mem_source.2 (sub hx).2
    have dv := forward x hd
    have du := (D.contMDiffAt_productChart_symm (B := B.model) (V := N.model)
      p invariant hp a).mdifferentiableAt (by simp)
    change MDifferentiableAt P P u.toOpenPartialHomeomorph.symm (u ((e).symm x)) at du
    rw [eq' x hx] at du
    apply (du.comp x ((hK (d x)).comp x dv)).congr_of_eventuallyEq
    filter_upwards [d.continuousAt_proj hd (hU.mem_nhds hx)] with z hz
    change (e).symm z = u.toOpenPartialHomeomorph.symm (K (d z))
    rw [← eq' z hz]
    exact (u.toOpenPartialHomeomorph.left_inv (mem z hz)).symm


/-- The local product comparison, as an isomorphism of complex manifolds. -/
def comparisonIso (hol : ∀ g : Γ, ContMDiff 𝓘(ℂ,N.model) 𝓘(ℂ,N.model) ⊤ (fun y : N.carrier => g • y)) :
    D.complexManifold (M := B) (N := N) p invariant hp hol ≅ X where
  hom := {
    toFun := e
    holomorphic := by
      letI : ChartedSpace (B.model × N.model) T := D.complexChartedSpace p invariant hp
      change MDifferentiable 𝓘(ℂ,B.model × N.model) 𝓘(ℂ,X.model) e
      rw [modelWithCornersSelf_prod]
      letI : ChartedSpace (ModelProd B.model N.model) T := D.complexChartedSpace p invariant hp
      exact (differentiable_comparison invariant hp D e projects localForm).1 }
  inv := {
    toFun := e.symm
    holomorphic := by
      letI : ChartedSpace (B.model × N.model) T := D.complexChartedSpace p invariant hp
      change MDifferentiable 𝓘(ℂ,X.model) 𝓘(ℂ,B.model × N.model) e.symm
      rw [modelWithCornersSelf_prod]
      letI : ChartedSpace (ModelProd B.model N.model) T := D.complexChartedSpace p invariant hp
      exact (differentiable_comparison invariant hp D e projects localForm).2 }
  hom_inv_id := ComplexManifold.HolomorphicMap.ext e.symm_apply_apply
  inv_hom_id := ComplexManifold.HolomorphicMap.ext e.apply_symm_apply

end NonlinearHodge.PaperGeometry.Suspension
